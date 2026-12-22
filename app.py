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
PLATFORM_CACHE = {}
ARCHIVE_INDEX = {"ts": 0.0, "items": []}  # [{"title": ..., "url": ...}]


def _key(val: str) -> str:
    return str(abs(hash(val)) % 10**9)


def _cleanup():
    now = time.time()
    for store in (SEARCH_CACHE, POST_CACHE, PLATFORM_CACHE):
        for k in [k for k, v in store.items() if now - v.get("ts", 0) > TTL]:
            store.pop(k, None)


def _is_http_url(u: str) -> bool:
    return bool(u) and u.startswith(("http://", "https://"))


def _clean_title(raw: str) -> str:
    t = " ".join((raw or "").split())
    t = re.sub(r"\s*\|\|\s*Go to HomePage.*$", "", t, flags=re.I)
    t = re.sub(r"\s*Official Website.*$", "", t, flags=re.I)
    return t.strip()[:120] or "Movie"


def to_tg_deep_link(url: str) -> str:
    if not url:
        return url
    parsed = urlparse(url)
    host = (parsed.netloc or "").lower()
    if host in ("t.me", "www.t.me", "telegram.me", "telegram.dog"):
        path = parsed.path.strip("/")
        if path and "/" not in path:
            qs = parse_qs(parsed.query)
            start = qs.get("start", [None])[0]
            return f"tg://resolve?domain={path}&start={start}" if start else f"tg://resolve?domain={path}"
    return url


def _fetch_text(url: str, timeout: int = 12) -> str | None:
    try:
        r = requests.get(url, headers=HEADERS, timeout=timeout, allow_redirects=True)
        if r.status_code == 200 and r.text:
            return r.text
    except Exception:
        pass
    return None


def _parse_xml_urls(xml_text: str):
    locs, entries = [], []
    try:
        root = ET.fromstring(xml_text.encode("utf-8", errors="ignore"))
        for elem in root.iter():
            tag = elem.tag.split("}")[-1].lower()
            if tag == "loc" and elem.text:
                locs.append(elem.text.strip())
            elif tag in ("url", "entry"):
                loc_el = next((e for e in elem.iter() if e.tag.split("}")[-1].lower() == "loc"), None)
                title_el = next((e for e in elem.iter() if e.tag.split("}")[-1].lower() in ("title", "name")), None)
                if loc_el and loc_el.text:
                    u = loc_el.text.strip()
                    title = _clean_title(title_el.text if title_el and title_el.text else u.split("/")[-1].replace("-", " "))
                    entries.append({"title": title, "url": u})
            elif tag == "item":
                link_el = next((e for e in elem.iter() if e.tag.split("}")[-1].lower() == "link"), None)
                title_el = next((e for e in elem.iter() if e.tag.split("}")[-1].lower() == "title"), None)
                if link_el and link_el.text:
                    u = link_el.text.strip()
                    title = _clean_title(title_el.text if title_el and title_el.text else "")
                    entries.append({"title": title, "url": u})
    except Exception:
        pass
    return locs, entries


def build_archive_index(force: bool = False):
    now = time.time()
    if not force and ARCHIVE_INDEX["items"] and (now - ARCHIVE_INDEX["ts"]) < INDEX_TTL:
        return ARCHIVE_INDEX["items"]

    collected = []
    seen = set()

    def add_item(title: str, href: str):
        if not _is_http_url(href) or href in seen:
            return
        low_u = href.lower()
        if any(x in low_u for x in ("/tag/", "/category/", "/page/", "wp-login", "feed", ".jpg", ".png", ".webp")):
            return
        seen.add(href)
        collected.append({"title": _clean_title(title), "url": href})

    # 1. Feeds + Sitemaps
    seed_xmls = [
        f"{SITE_BASE}/feed/",
        f"{SITE_BASE}/feeds/posts/default?alt=rss",
        f"{SITE_BASE}/sitemap_index.xml",
        f"{SITE_BASE}/sitemap.xml",
    ]
    sub_sitemaps = []
    for sx in seed_xmls:
        txt = _fetch_text(sx, timeout=12)
        if not txt:
            continue
        locs, entries = _parse_xml_urls(txt)
        for ent in entries:
            add_item(ent["title"], ent["url"])
        for loc in locs:
            if loc.endswith(".xml") and len(sub_sitemaps) < 8:
                sub_sitemaps.append(loc)
            elif _is_http_url(loc):
                slug_title = loc.rstrip("/").split("/")[-1].replace("-", " ")
                add_item(slug_title, loc)

    for sub in sub_sitemaps:
        txt = _fetch_text(sub, timeout=12)
        if not txt:
            continue
        locs, entries = _parse_xml_urls(txt)
        for ent in entries:
            add_item(ent["title"], ent["url"])
        for loc in locs:
            if not loc.endswith(".xml") and _is_http_url(loc):
                add_item(loc.rstrip("/").split("/")[-1].replace("-", " "), loc)

    # 2. Homepage + common archive paths fallback
    for page_url in (SITE_BASE, f"{SITE_BASE}/movies/", f"{SITE_BASE}/web-series/"):
        html = _fetch_text(page_url, timeout=12)
        if not html:
            continue
        soup = BeautifulSoup(html, "html.parser")
        for a in soup.select("article a[href], h2 a[href], h3 a[href], .post a[href], .movie a[href], a[href]"):
            href = urljoin(page_url, (a.get("href") or "").strip())
            txt = " ".join(a.get_text(" ", strip=True).split())
            if urlparse(href).netloc == urlparse(SITE_BASE).netloc and len(txt) >= 3:
                add_item(txt, href)

    if collected:
        ARCHIVE_INDEX["ts"] = now
        ARCHIVE_INDEX["items"] = collected[:4000]
    return ARCHIVE_INDEX["items"]


def _score_match(query: str, title: str, url: str) -> int:
    q = re.sub(r"[^a-z0-9\s]", " ", query.lower()).split()
    if not q:
        return 0
    hay = re.sub(r"[^a-z0-9\s]", " ", f"{title} {url}".lower())
    hay_tokens = set(hay.split())
    score = 0
    full_q = " ".join(q)
    if full_q in hay:
        score += 50
    matched = sum(1 for tok in q if tok in hay_tokens or tok in hay)
    if matched == len(q):
        score += 30
    score += matched * 10
    return score if matched > 0 else 0


def scrape_search(query: str):
    _cleanup()
    q_norm = " ".join(query.lower().split())
    cache_id = f"q:{q_norm}"
    if cache_id in SEARCH_CACHE:
        return SEARCH_CACHE[cache_id]["items"]

    results_map = {}

    # Direct search endpoints
    for ep in (
        f"{SITE_BASE}/?s={quote_plus(query)}",
        f"{SITE_BASE}/search?q={quote_plus(query)}",
        f"{SITE_BASE}/?s={quote_plus(query)}&post_type=post",
    ):
        html = _fetch_text(ep, timeout=12)
        if not html:
            continue
        soup = BeautifulSoup(html, "html.parser")
        for a in soup.select("article a[href], h2 a[href], h3 a[href], .post a[href], .result-item a[href], a[href]"):
            href = urljoin(ep, (a.get("href") or "").strip())
            title = _clean_title(a.get_text(" ", strip=True))
            if not _is_http_url(href) or urlparse(href).netloc != urlparse(SITE_BASE).netloc:
                continue
            sc = _score_match(query, title, href)
            if sc >= 10:
                prev = results_map.get(href)
                if not prev or sc > prev["score"]:
                    results_map[href] = {"title": title, "url": href, "score": sc}

    # Deep archive / sitemap / feed index search (har kone se)
    index = build_archive_index()
    for item in index:
        sc = _score_match(query, item["title"], item["url"])
        if sc >= 10:
            href = item["url"]
            prev = results_map.get(href)
            if not prev or sc > prev["score"]:
                results_map[href] = {"title": item["title"], "url": href, "score": sc}

    ranked = sorted(results_map.values(), key=lambda x: x["score"], reverse=True)[:10]
    items = [{"title": r["title"], "url": r["url"]} for r in ranked]
    SEARCH_CACHE[cache_id] = {"ts": time.time(), "items": items}
    return items


def _is_suggestion_movie_link(label: str, href: str, post_title: str) -> bool:
    low = label.lower()
    # Agar link mein kisi aur movie jaisa pattern hai (Year + Audio/UnCut) aur download/quality word nahi hai
    has_dl_word = any(w in low for w in ("download", "480p", "720p", "1080p", "2160p", "4k", "hd", "watch", "server", "cloud", "telegram", "get link"))
    looks_like_movie_card = bool(re.search(r"\(\d{4}\)", low)) or any(
        w in low for w in ("dual audio", "uncut", "hindi +", "tamil", "telugu", "malayalam", "web series")
    )
    if looks_like_movie_card and not has_dl_word:
        return True
    if urlparse(href).netloc == urlparse(SITE_BASE).netloc and href != post_title and looks_like_movie_card and not has_dl_word:
        return True
    return False


def scrape_post(post_url: str):
    _cleanup()
    pkey = _key(post_url)
    if pkey in POST_CACHE:
        return pkey, POST_CACHE[pkey]

    html = _fetch_text(post_url, timeout=15)
    if not html:
        raise RuntimeError("Page fetch failed")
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

    skip_words = ("home", "privacy", "dmca", "contact", "about", "menu", "login", "join", "telegram channel", "request")
    download_btns = []
    seen = set()

    # Main content ke andar ke real download / quality buttons
    containers = soup.select("article, .entry-content, .post-body, .download-box, main") or [soup]
    for box in containers:
        for a in box.select("a[href]"):
            label = " ".join(a.get_text(" ", strip=True).split())
            href = urljoin(post_url, (a.get("href") or "").strip())
            if not label or not _is_http_url(href) or href in seen:
                continue
            low = label.lower()
            if any(sw in low for sw in skip_words):
                continue
            if _is_suggestion_movie_link(label, href, post_url):
                continue
            if any(k in low for k in ("download", "480p", "720p", "1080p", "2160p", "4k", "hevc", "hd", "episode", "season", "watch")):
                seen.add(href)
                download_btns.append((label[:60], href))

    # Agar page par sirf 1 main download button hai (jaise "Download 480p 720p 1080p [HD]"), toh wahi top par highlight hoga
    data = {
        "ts": time.time(),
        "url": post_url,
        "title": title,
        "thumb": thumb if _is_http_url(thumb or "") else None,
        "downloads": download_btns[:10],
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


def scrape_platforms(qual_url: str):
    _cleanup()
    ckey = _key(qual_url)
    if ckey in PLATFORM_CACHE:
        return PLATFORM_CACHE[ckey]["links"]

    tg_links, mirror_links, seen = [], [], set()

    def collect(html_text: str, base_url: str):
        soup = BeautifulSoup(html_text, "html.parser")
        for a in soup.select("a[href]"):
            label = " ".join(a.get_text(" ", strip=True).split())
            href = urljoin(base_url, (a.get("href") or "").strip())
            if not _is_http_url(href) or href in seen:
                continue
            low = (label + " " + href).lower()
            if "t.me/" in low or "telegram.me/" in low or "telegram.dog/" in low:
                seen.add(href)
                tg_links.append((f"⚡ {label[:35] or 'Telegram File'}", to_tg_deep_link(href)))
            elif any(k in low for k in ("cloud", "hubcloud", "gdflix", "pixeldrain", "gofile", "drivenext", "mediafire", "buzz", "download")):
                seen.add(href)
                mirror_links.append((label[:35] or "Download", href))

    html = _fetch_text(qual_url, timeout=15)
    if html:
        collect(html, qual_url)
        if not tg_links:
            nxt = _extract_redirect_fallback(html, qual_url)
            if _is_http_url(nxt):
                html2 = _fetch_text(nxt, timeout=15)
                if html2:
                    collect(html2, nxt)

    links = (tg_links + mirror_links)[:10]
    if not links and _is_http_url(qual_url):
        links = [("⚡ Open File", to_tg_deep_link(qual_url))]

    PLATFORM_CACHE[ckey] = {"ts": time.time(), "links": links}
    return links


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


def kb_step3(pkey: str, skey: str, links: list):
    kb = InlineKeyboardMarkup(row_width=1)
    for idx, (label, href) in enumerate(links):
        if href.startswith(("http://", "https://", "tg://")):
            btn_txt = f"🔥 {label} 🔥" if idx == 0 else label
            kb.add(InlineKeyboardButton(btn_txt, url=href))
    kb.add(InlineKeyboardButton("⬅️ Back", callback_data=f"s2|{pkey}|{skey}"))
    return kb


@bot.message_handler(commands=["start"])
def cmd_start(m):
    bot.reply_to(m, "Movie ya Web Series ka naam bhejo.")


@bot.message_handler(commands=["reindex"])
def cmd_reindex(m):
    wait = bot.reply_to(m, "Updating...")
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
        links = scrape_platforms(qual_url)
        txt = f"<b>{post['title']}</b>\n{label}"
        if c.message.photo:
            bot.edit_message_caption(txt, c.message.chat.id, c.message.message_id, reply_markup=kb_step3(pkey, skey, links))
        else:
            bot.edit_message_text(txt, c.message.chat.id, c.message.message_id, reply_markup=kb_step3(pkey, skey, links))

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
