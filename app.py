import os
import re
import time
import threading
import xml.etree.ElementTree as ET
from urllib.parse import urljoin, quote_plus, urlparse, parse_qs

import requests
from bs4 import BeautifulSoup
from flask import Flask
import telebot
from telebot.types import InlineKeyboardMarkup, InlineKeyboardButton, InputMediaPhoto

BOT_TOKEN = os.environ["BOT_TOKEN"].strip()
SITE_BASE = os.environ["SITE_BASE"].strip().rstrip("/")
PORT = int(os.environ.get("PORT", "10000"))
MAX_PAGES = int(os.environ.get("MAX_PAGES", "15"))

bot = telebot.TeleBot(BOT_TOKEN, parse_mode="HTML")
HEADERS = {
    "User-Agent": (
        "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
        "AppleWebKit/537.36 (KHTML, like Gecko) Chrome/124.0.0.0 Safari/537.36"
    ),
    "Referer": SITE_BASE + "/",
}

TTL = 3600
INDEX_TTL = 1800
SEARCH_CACHE = {}
POST_CACHE = {}
FINAL_TG_CACHE = {}
FORM_CACHE = {"ts": 0.0, "forms": []}
ARCHIVE_INDEX = {"ts": 0.0, "items": []}


def _key(val: str) -> str:
    return str(abs(hash(val)) % 10**9)


def _cleanup():
    now = time.time()
    for store in (SEARCH_CACHE, POST_CACHE, FINAL_TG_CACHE):
        for k in [k for k, v in store.items() if now - v.get("ts", 0) > TTL]:
            store.pop(k, None)


def _is_http_url(u: str) -> bool:
    return bool(u) and u.startswith(("http://", "https://"))


def _same_site(url: str) -> bool:
    return urlparse(url).netloc.lower() == urlparse(SITE_BASE).netloc.lower()


def _clean_title(raw: str) -> str:
    t = " ".join((raw or "").split())
    t = re.sub(r"\s*\|\|\s*Go to HomePage.*$", "", t, flags=re.I)
    t = re.sub(r"\s*Official Website.*$", "", t, flags=re.I)
    return t.strip()[:120] or "Movie"


def to_tg_deep_link(url: str) -> str | None:
    if not url:
        return None
    if url.startswith("tg://"):
        return url
    parsed = urlparse(url)
    host = (parsed.netloc or "").lower()
    if host in ("t.me", "www.t.me", "telegram.me", "telegram.dog"):
        path = parsed.path.strip("/")
        if path and "/" not in path:
            qs = parse_qs(parsed.query)
            start = qs.get("start", [None])[0]
            return f"tg://resolve?domain={path}&start={start}" if start else f"tg://resolve?domain={path}"
    return None


def _fetch_resp(url: str, method: str = "GET", params=None, data=None, timeout: int = 12, allow_redirects: bool = True):
    try:
        sess = requests.Session()
        if method.upper() == "POST":
            r = sess.post(url, headers=HEADERS, params=params, data=data, timeout=timeout, allow_redirects=allow_redirects)
        else:
            r = sess.get(url, headers=HEADERS, params=params, timeout=timeout, allow_redirects=allow_redirects)
        # Agar popup/ad external domain par redirect kare toh usko cut karke ignore karo
        if r.status_code in (301, 302, 303, 307, 308):
            loc = r.headers.get("Location", "")
            if loc and not _same_site(urljoin(url, loc)):
                return None
        if r.status_code == 200 and r.text and _same_site(r.url):
            return r
    except Exception:
        pass
    return None


def _fetch_text(url: str, timeout: int = 12) -> str | None:
    r = _fetch_resp(url, "GET", timeout=timeout)
    return r.text if r else None


def _discover_search_forms():
    now = time.time()
    if FORM_CACHE["forms"] and (now - FORM_CACHE["ts"]) < INDEX_TTL:
        return FORM_CACHE["forms"]

    html = _fetch_text(SITE_BASE, timeout=12)
    forms = []
    if html:
        soup = BeautifulSoup(html, "html.parser")
        for form in soup.select("form"):
            inp = form.select_one(
                "input[type='search'], input[name*='search' i], input[name='s'], input[name='q'], "
                "input[placeholder*='search' i], input[type='text']"
            )
            if not inp:
                continue
            name = (inp.get("name") or "s").strip()
            raw_action = (form.get("action") or "").strip()
            action = urljoin(SITE_BASE + "/", raw_action)
            # External popup/ad action ko cut karo
            if not _same_site(action):
                action = SITE_BASE + "/"
            method = (form.get("method") or "GET").strip().upper()
            extra = {}
            for h in form.select("input[type='hidden'][name]"):
                extra[h["name"]] = h.get("value", "")
            forms.append({"action": action, "method": method, "name": name, "extra": extra})

    FORM_CACHE["ts"] = now
    FORM_CACHE["forms"] = forms
    return forms


def _score_match(query: str, title: str, url: str) -> int:
    q = re.sub(r"[^a-z0-9\s]", " ", query.lower()).split()
    if not q:
        return 0
    hay = re.sub(r"[^a-z0-9\s]", " ", f"{title} {url}".lower())
    hay_tokens = set(hay.split())
    score = 50 if " ".join(q) in hay else 0
    matched = sum(1 for tok in q if tok in hay_tokens or tok in hay)
    if matched == len(q):
        score += 30
    score += matched * 10
    return score if matched > 0 else 0


def _extract_links_from_html(html_text: str, base_url: str, query: str, results_map: dict):
    soup = BeautifulSoup(html_text, "html.parser")
    for a in soup.select("article a[href], h2 a[href], h3 a[href], .post a[href], .movie a[href], .result a[href], a[href]"):
        href = urljoin(base_url, (a.get("href") or "").strip())
        title = _clean_title(a.get_text(" ", strip=True))
        if not _is_http_url(href) or not _same_site(href):
            continue
        low_u = href.lower()
        if any(x in low_u for x in ("/tag/", "/category/", "/page/", "wp-login", "feed", ".jpg", ".png", ".webp")):
            continue
        sc = _score_match(query, title, href)
        if sc >= 10 and (href not in results_map or sc > results_map[href]["score"]):
            results_map[href] = {"title": title, "url": href, "score": sc}


def _parse_xml_urls(xml_text: str):
    locs, entries = [], []
    try:
        root = ET.fromstring(xml_text.encode("utf-8", errors="ignore"))
        for elem in root.iter():
            tag = elem.tag.split("}")[-1].lower()
            if tag == "loc" and elem.text:
                locs.append(elem.text.strip())
            elif tag in ("url", "entry", "item"):
                loc_el = next((e for e in elem.iter() if e.tag.split("}")[-1].lower() in ("loc", "link")), None)
                title_el = next((e for e in elem.iter() if e.tag.split("}")[-1].lower() in ("title", "name")), None)
                if loc_el and loc_el.text:
                    u = loc_el.text.strip()
                    title = _clean_title(title_el.text if title_el and title_el.text else u.split("/")[-1].replace("-", " "))
                    entries.append({"title": title, "url": u})
    except Exception:
        pass
    return locs, entries


def _find_next_page_url(soup: BeautifulSoup, current_url: str, seen_pages: set) -> str | None:
    for sel in ("a[rel='next']", ".pagination a.next", ".nav-links a.next", "a.next", "a.page-numbers.next", ".pagination a", ".pager a"):
        for a in soup.select(sel):
            txt = " ".join(a.get_text(" ", strip=True).lower().split())
            cls = " ".join(a.get("class") or []).lower()
            rel = " ".join(a.get("rel") or []).lower()
            if "next" in rel or "next" in cls or txt in ("next", "next »", "next page", "older posts", "»", ">"):
                href = urljoin(current_url, (a.get("href") or "").strip())
                if _is_http_url(href) and _same_site(href) and href not in seen_pages:
                    return href

    cur_match = re.search(r"(?:/page/|[\?&](?:paged|page)=)(\d+)", current_url)
    next_num = (int(cur_match.group(1)) if cur_match else 1) + 1
    candidates = [
        re.sub(r"(/page/)\d+", rf"\g<1>{next_num}", current_url) if "/page/" in current_url else None,
        f"{SITE_BASE}/page/{next_num}/",
        f"{SITE_BASE}/?paged={next_num}",
        f"{SITE_BASE}/?page={next_num}",
    ]
    for cand in candidates:
        if cand and cand not in seen_pages:
            html = _fetch_text(cand, timeout=10)
            if html and ("<article" in html.lower() or "next" in html.lower() or "/movie" in html.lower()):
                return cand
    return None


def build_archive_index(force: bool = False):
    now = time.time()
    if not force and ARCHIVE_INDEX["items"] and (now - ARCHIVE_INDEX["ts"]) < INDEX_TTL:
        return ARCHIVE_INDEX["items"]

    collected, seen_urls, seen_pages = [], set(), set()

    def add_item(title: str, href: str):
        if not _is_http_url(href) or href in seen_urls:
            return
        low_u = href.lower()
        if any(x in low_u for x in ("/tag/", "/category/", "/page/", "wp-login", "feed", ".jpg", ".png", ".webp")):
            return
        seen_urls.add(href)
        collected.append({"title": _clean_title(title), "url": href})

    seed_xmls = [
        f"{SITE_BASE}/feed/",
        f"{SITE_BASE}/feeds/posts/default?alt=rss",
        f"{SITE_BASE}/sitemap_index.xml",
        f"{SITE_BASE}/sitemap.xml",
    ]
    sub_sitemaps = []
    for sx in seed_xmls:
        txt = _fetch_text(sx, timeout=10)
        if not txt:
            continue
        locs, entries = _parse_xml_urls(txt)
        for ent in entries:
            add_item(ent["title"], ent["url"])
        for loc in locs:
            if loc.endswith(".xml") and len(sub_sitemaps) < 8:
                sub_sitemaps.append(loc)
            elif _is_http_url(loc):
                add_item(loc.rstrip("/").split("/")[-1].replace("-", " "), loc)

    for sub in sub_sitemaps:
        txt = _fetch_text(sub, timeout=10)
        if not txt:
            continue
        locs, entries = _parse_xml_urls(txt)
        for ent in entries:
            add_item(ent["title"], ent["url"])
        for loc in locs:
            if not loc.endswith(".xml") and _is_http_url(loc):
                add_item(loc.rstrip("/").split("/")[-1].replace("-", " "), loc)

    queue = [SITE_BASE]
    pages_crawled = 0
    while queue and pages_crawled < MAX_PAGES:
        page_url = queue.pop(0)
        if page_url in seen_pages:
            continue
        seen_pages.add(page_url)
        html = _fetch_text(page_url, timeout=12)
        if not html:
            continue
        pages_crawled += 1
        soup = BeautifulSoup(html, "html.parser")
        for a in soup.select("article a[href], h2 a[href], h3 a[href], .post a[href], .movie a[href], a[href]"):
            href = urljoin(page_url, (a.get("href") or "").strip())
            txt = " ".join(a.get_text(" ", strip=True).split())
            if _same_site(href) and len(txt) >= 3:
                add_item(txt, href)
        nxt = _find_next_page_url(soup, page_url, seen_pages)
        if nxt:
            queue.append(nxt)

    if collected:
        ARCHIVE_INDEX["ts"] = now
        ARCHIVE_INDEX["items"] = collected[:5000]
    return ARCHIVE_INDEX["items"]


def scrape_search(query: str):
    _cleanup()
    q_norm = " ".join(query.lower().split())
    cache_id = f"q:{q_norm}"
    if cache_id in SEARCH_CACHE:
        return SEARCH_CACHE[cache_id]["items"]

    results_map = {}

    # 1. Popup-safe searchbar submit (agar popup/redirect aaye toh cut karke clean retry)
    for f in _discover_search_forms():
        payload = dict(f["extra"])
        payload[f["name"]] = query
        resp = _fetch_resp(
            f["action"],
            method=f["method"],
            params=payload if f["method"] == "GET" else None,
            data=payload if f["method"] == "POST" else None,
            timeout=12,
            allow_redirects=False,
        )
        if resp and resp.status_code in (301, 302, 303, 307, 308):
            loc = urljoin(f["action"], resp.headers.get("Location", ""))
            if _same_site(loc):
                resp = _fetch_resp(loc, "GET", timeout=12)
            else:
                resp = None
        if not resp:
            # Popup cut -> direct clean search retry
            resp = _fetch_resp(f"{SITE_BASE}/", "GET", params={f["name"]: query}, timeout=12)
        if resp:
            _extract_links_from_html(resp.text, resp.url, query, results_map)

    # 2. Common search endpoints
    for ep in (
        f"{SITE_BASE}/?s={quote_plus(query)}",
        f"{SITE_BASE}/search?q={quote_plus(query)}",
        f"{SITE_BASE}/?s={quote_plus(query)}&post_type=post",
    ):
        html = _fetch_text(ep, timeout=12)
        if html:
            _extract_links_from_html(html, ep, query, results_map)

    # 3. WP REST / Blogger JSON search APIs
    for api_url in (
        f"{SITE_BASE}/wp-json/wp/v2/search?search={quote_plus(query)}&per_page=10",
        f"{SITE_BASE}/feeds/posts/summary?alt=json&q={quote_plus(query)}",
    ):
        resp = _fetch_resp(api_url, "GET", timeout=10)
        if not resp:
            continue
        try:
            js = resp.json()
            if isinstance(js, list):
                for row in js:
                    title = _clean_title(row.get("title") or "")
                    href = row.get("url") or ""
                    sc = _score_match(query, title, href)
                    if _is_http_url(href) and sc >= 10 and (href not in results_map or sc > results_map[href]["score"]):
                        results_map[href] = {"title": title, "url": href, "score": sc}
            elif isinstance(js, dict):
                entries = js.get("feed", {}).get("entry", [])
                for ent in entries:
                    title = _clean_title((ent.get("title") or {}).get("$t") or "")
                    href = next((lk.get("href") for lk in ent.get("link", []) if lk.get("rel") == "alternate"), "")
                    sc = _score_match(query, title, href)
                    if _is_http_url(href) and sc >= 10 and (href not in results_map or sc > results_map[href]["score"]):
                        results_map[href] = {"title": title, "url": href, "score": sc}
        except Exception:
            pass

    # 4. Deep archive / pagination / sitemap fallback
    for item in build_archive_index():
        sc = _score_match(query, item["title"], item["url"])
        if sc >= 10:
            href = item["url"]
            if href not in results_map or sc > results_map[href]["score"]:
                results_map[href] = {"title": item["title"], "url": href, "score": sc}

    ranked = sorted(results_map.values(), key=lambda x: x["score"], reverse=True)[:10]
    items = [{"title": r["title"], "url": r["url"]} for r in ranked]
    SEARCH_CACHE[cache_id] = {"ts": time.time(), "items": items}
    return items


def _is_suggestion_movie_link(label: str, href: str, post_url: str) -> bool:
    low = label.lower()
    has_dl_word = any(w in low for w in ("download", "480p", "720p", "1080p", "2160p", "4k", "hd", "telegram", "get link"))
    looks_like_movie_card = bool(re.search(r"\(\d{4}\)", low)) or any(
        w in low for w in ("dual audio", "uncut", "hindi +", "tamil", "telugu", "malayalam", "web series")
    )
    if looks_like_movie_card and not has_dl_word:
        return True
    if _same_site(href) and href != post_url and looks_like_movie_card and not has_dl_word:
        return True
    return False


def scrape_post(post_url: str):
    _cleanup()
    pkey = _key(post_url)
    if pkey in POST_CACHE:
        return pkey, POST_CACHE[pkey]

    html = _fetch_text(post_url, timeout=15)
    if not html:
        raise RuntimeError("Fetch failed")
    soup = BeautifulSoup(html, "html.parser")

    h = soup.select_one("h1") or soup.title
    title = _clean_title(h.get_text(" ", strip=True) if h else "Movie")

    og = soup.select_one("meta[property='og:image']")
    img = soup.select_one("article img[src], .post-body img[src], .entry-content img[src], main img[src]")
    thumb = None
    if og and og.get("content"):
        thumb = urljoin(post_url, og["content"].strip())
    elif img and img.get("src"):
        thumb = urljoin(post_url, img["src"].strip())

    skip_words = ("home", "privacy", "dmca", "contact", "about", "menu", "login", "join", "channel", "request")
    downloads = []
    seen = set()

    containers = soup.select("article, .entry-content, .post-body, .download-box, main") or [soup]
    for box in containers:
        for a in box.select("a[href]"):
            label = " ".join(a.get_text(" ", strip=True).split())
            href = urljoin(post_url, (a.get("href") or "").strip())
            if not label or not _is_http_url(href) or href in seen:
                continue
            low = label.lower()
            if any(sw in low for sw in skip_words) or _is_suggestion_movie_link(label, href, post_url):
                continue
            if any(k in low for k in ("download", "480p", "720p", "1080p", "2160p", "4k", "hevc", "hd", "episode", "season", "telegram")):
                seen.add(href)
                downloads.append((label[:60], href))
            if len(downloads) >= 10:
                break
        if len(downloads) >= 10:
            break

    data = {
        "ts": time.time(),
        "url": post_url,
        "title": title,
        "thumb": thumb if _is_http_url(thumb or "") else None,
        "downloads": downloads,
    }
    POST_CACHE[pkey] = data
    return pkey, data


def _extract_redirect_fallback(html_text: str, base_url: str):
    meta = re.search(r'url=["\']?([^"\'>\s]+)', html_text, re.I)
    if meta:
        return urljoin(base_url, meta.group(1))
    js_loc = re.search(r'(?:window\.location(?:\.href)?|location\.replace)\s*=\s*["\']([^"\']+)["\']', html_text, re.I)
    if js_loc:
        return urljoin(base_url, js_loc.group(1))
    return None


def resolve_telegram_final_link(qual_url: str) -> str | None:
    _cleanup()
    ckey = _key(qual_url)
    if ckey in FINAL_TG_CACHE:
        return FINAL_TG_CACHE[ckey]["tg_url"]

    tg_url = to_tg_deep_link(qual_url)

    def scan_html(html_text: str, base_url: str):
        soup = BeautifulSoup(html_text, "html.parser")
        for a in soup.select("a[href]"):
            href = urljoin(base_url, (a.get("href") or "").strip())
            deep = to_tg_deep_link(href)
            if deep:
                return deep
        m = re.search(r'https?://(?:www\.)?(?:t\.me|telegram\.me|telegram\.dog)/[A-Za-z0-9_]+\?start=[A-Za-z0-9_-]+', html_text)
        return to_tg_deep_link(m.group(0)) if m else None

    if not tg_url:
        html = _fetch_text(qual_url, timeout=15)
        if html:
            tg_url = scan_html(html, qual_url)
            if not tg_url:
                nxt = _extract_redirect_fallback(html, qual_url)
                if _is_http_url(nxt):
                    tg_url = to_tg_deep_link(nxt)
                    if not tg_url:
                        html2 = _fetch_text(nxt, timeout=15)
                        if html2:
                            tg_url = scan_html(html2, nxt)

    FINAL_TG_CACHE[ckey] = {"ts": time.time(), "tg_url": tg_url}
    return tg_url


def kb_step1(pkey: str, skey: str):
    kb = InlineKeyboardMarkup()
    kb.add(InlineKeyboardButton("🔥 ⬇️ DOWNLOAD NOW ⬇️ 🔥", callback_data=f"s2|{pkey}|{skey}"))
    kb.add(InlineKeyboardButton("⬅️ Back", callback_data=f"back|{skey}"))
    return kb


def kb_step2(pkey: str, skey: str, downloads: list):
    kb = InlineKeyboardMarkup(row_width=1)
    for idx, (label, _) in enumerate(downloads):
        text = f"🔥 ⭐ {label} ⭐ 🔥" if idx == 0 else f"⬇️ {label}"
        kb.add(InlineKeyboardButton(text, callback_data=f"s3|{pkey}|{skey}|{idx}"))
    kb.add(InlineKeyboardButton("⬅️ Back", callback_data=f"s1|{pkey}|{skey}"))
    return kb


def kb_step3(pkey: str, skey: str, tg_url: str | None):
    kb = InlineKeyboardMarkup(row_width=1)
    if tg_url:
        kb.add(InlineKeyboardButton("🔥 ⚡ FINAL DOWNLOAD (TELEGRAM) ⚡ 🔥", url=tg_url))
    kb.add(InlineKeyboardButton("⬅️ Back", callback_data=f"s2|{pkey}|{skey}"))
    return kb


@bot.message_handler(commands=["start"])
def cmd_start(m):
    bot.reply_to(m, "Movie ya Web Series ka naam bhejo.")


@bot.message_handler(commands=["reindex"])
def cmd_reindex(m):
    wait = bot.reply_to(m, "Updating...")
    FORM_CACHE["ts"] = 0.0
    items = build_archive_index(force=True)
    bot.edit_message_text(f"Ready: {len(items)}", wait.chat.id, wait.message_id)


@bot.message_handler(func=lambda m: bool(m.text) and not m.text.startswith("/"))
def on_search(m):
    query = m.text.strip()
    wait = bot.reply_to(m, f"Searching <b>{query}</b>...")
    items = scrape_search(query)
    if not items:
        bot.edit_message_text("Koi result nahi mila.", wait.chat.id, wait.message_id)
        return

    skey = _key(f"list|{query.lower()}|{time.time()}")
    SEARCH_CACHE[skey] = {"ts": time.time(), "query": query, "items": items}

    kb = InlineKeyboardMarkup(row_width=1)
    for i, it in enumerate(items):
        kb.add(InlineKeyboardButton(f"🎬 {it['title'][:55]}", callback_data=f"pick|{skey}|{i}"))
    bot.edit_message_text(f"<b>{query}</b>", wait.chat.id, wait.message_id, reply_markup=kb)


@bot.callback_query_handler(func=lambda c: True)
def on_cb(c):
    parts = c.data.split("|")
    cmd = parts[0]

    if cmd == "pick":
        _, skey, idx = parts
        items = SEARCH_CACHE.get(skey, {}).get("items", [])
        idx = int(idx)
        if idx >= len(items):
            bot.answer_callback_query(c.id, "Dobara search karo.")
            return
        try:
            pkey, post = scrape_post(items[idx]["url"])
        except Exception:
            bot.answer_callback_query(c.id, "Load nahi ho paya.")
            return
        cap = f"<b>{post['title']}</b>"
        try:
            bot.delete_message(c.message.chat.id, c.message.message_id)
        except Exception:
            pass
        if post["thumb"]:
            try:
                bot.send_photo(c.message.chat.id, post["thumb"], caption=cap, reply_markup=kb_step1(pkey, skey))
                return
            except Exception:
                pass
        bot.send_message(c.message.chat.id, cap, reply_markup=kb_step1(pkey, skey))

    elif cmd == "s1":
        _, pkey, skey = parts
        post = POST_CACHE.get(pkey)
        if not post:
            bot.answer_callback_query(c.id, "Dobara search karo.")
            return
        cap = f"<b>{post['title']}</b>"
        if c.message.photo and post["thumb"]:
            bot.edit_message_media(InputMediaPhoto(post["thumb"], caption=cap), c.message.chat.id, c.message.message_id, reply_markup=kb_step1(pkey, skey))
        else:
            bot.edit_message_text(cap, c.message.chat.id, c.message.message_id, reply_markup=kb_step1(pkey, skey))

    elif cmd == "s2":
        _, pkey, skey = parts
        post = POST_CACHE.get(pkey)
        if not post:
            bot.answer_callback_query(c.id, "Dobara search karo.")
            return
        downloads = post["downloads"]
        txt = f"<b>{post['title']}</b>" if downloads else f"<b>{post['title']}</b>\nAvailable nahi hai."
        if c.message.photo:
            bot.edit_message_caption(txt, c.message.chat.id, c.message.message_id, reply_markup=kb_step2(pkey, skey, downloads))
        else:
            bot.edit_message_text(txt, c.message.chat.id, c.message.message_id, reply_markup=kb_step2(pkey, skey, downloads))

    elif cmd == "s3":
        _, pkey, skey, idx = parts
        post = POST_CACHE.get(pkey)
        if not post:
            bot.answer_callback_query(c.id, "Dobara search karo.")
            return
        idx = int(idx)
        if idx >= len(post["downloads"]):
            bot.answer_callback_query(c.id, "Dobara search karo.")
            return
        label, qual_url = post["downloads"][idx]
        tg_url = resolve_telegram_final_link(qual_url)
        txt = f"<b>{post['title']}</b>\n{label}" if tg_url else f"<b>{post['title']}</b>\n{label}\nTelegram link nahi mila."
        if c.message.photo:
            bot.edit_message_caption(txt, c.message.chat.id, c.message.message_id, reply_markup=kb_step3(pkey, skey, tg_url))
        else:
            bot.edit_message_text(txt, c.message.chat.id, c.message.message_id, reply_markup=kb_step3(pkey, skey, tg_url))

    elif cmd == "back":
        _, skey = parts
        sdata = SEARCH_CACHE.get(skey)
        if not sdata:
            bot.answer_callback_query(c.id, "Dobara search karo.")
            return
        kb = InlineKeyboardMarkup(row_width=1)
        for i, it in enumerate(sdata["items"]):
            kb.add(InlineKeyboardButton(f"🎬 {it['title'][:55]}", callback_data=f"pick|{skey}|{i}"))
        try:
            bot.delete_message(c.message.chat.id, c.message.message_id)
        except Exception:
            pass
        bot.send_message(c.message.chat.id, f"<b>{sdata['query']}</b>", reply_markup=kb)


app = Flask(__name__)


@app.get("/")
def health():
    return "ok", 200


def run_bot():
    bot.infinity_polling(skip_pending=True, timeout=20, long_polling_timeout=20)


if __name__ == "__main__":
    threading.Thread(target=run_bot, daemon=True).start()
    app.run(host="0.0.0.0", port=PORT)
