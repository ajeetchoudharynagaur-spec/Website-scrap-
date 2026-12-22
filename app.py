import os
import re
import sys
import json
import time
import threading
import xml.etree.ElementTree as ET
from concurrent.futures import ThreadPoolExecutor, as_completed
from difflib import SequenceMatcher
from urllib.parse import urljoin, quote_plus, urlparse, parse_qs

import requests
from bs4 import BeautifulSoup
from flask import Flask
import telebot
from telebot.types import InlineKeyboardMarkup, InlineKeyboardButton

BOT_TOKEN = os.getenv("BOT_TOKEN", "").strip()
SITE_BASE = os.getenv("SITE_BASE", "").strip().rstrip("/")
PORT = int(os.getenv("PORT", "10000"))
MAX_PAGES = int(os.getenv("MAX_PAGES", "25"))

if not BOT_TOKEN or not SITE_BASE:
    print("ERROR: BOT_TOKEN and SITE_BASE are required.", file=sys.stderr, flush=True)
    sys.exit(1)

bot = telebot.TeleBot(BOT_TOKEN, parse_mode="HTML")

HEADERS = {
    "User-Agent": (
        "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
        "AppleWebKit/537.36 (KHTML, like Gecko) Chrome/126.0.0.0 Safari/537.36"
    ),
    "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
    "Accept-Language": "en-US,en;q=0.9,hi;q=0.8",
    "Referer": SITE_BASE + "/",
}

TTL = 1800
INDEX_TTL = 1800
SEARCH_CACHE = {}
POST_CACHE = {}
ARCHIVE_INDEX = {"ts": 0.0, "items": [], "building": False}
INDEX_LOCK = threading.Lock()

SESSION = requests.Session()
SESSION.headers.update(HEADERS)

ASSET_EXTS = (
    ".jpg", ".jpeg", ".png", ".webp", ".gif", ".svg",
    ".css", ".js", ".ico", ".woff", ".woff2", ".mp4", ".mkv", ".zip",
)

STOP_MARKERS = (
    "search results for",
    "how to download",
    "how-to-download",
    "disclaimer",
    "privacy policy",
    "dmca",
    "contact",
    "about us",
    "terms",
    "copyright",
    "movie request",
    "join our telegram",
    "telegram channel",
    "sitemap",
    "login",
    "register",
)

MEDIA_RE = re.compile(
    r"\b(20\d\d|19\d\d|480p|720p|1080p|2160p|4k|hdrip|bluray|web-?dl|dual audio|dubbed|esub|hevc|season|episode)\b",
    re.I,
)


def _key(val: str) -> str:
    return str(abs(hash(val)) % 10**9)


def _cleanup():
    now = time.time()
    for store in (SEARCH_CACHE, POST_CACHE):
        for k in [k for k, v in store.items() if now - v.get("ts", 0) > TTL]:
            store.pop(k, None)


def _is_http(u: str) -> bool:
    return bool(u) and u.startswith(("http://", "https://"))


def _same_host(u: str) -> bool:
    try:
        return urlparse(u).netloc.lower() == urlparse(SITE_BASE).netloc.lower()
    except Exception:
        return False


def _is_asset(u: str) -> bool:
    return urlparse(u).path.lower().endswith(ASSET_EXTS)


def _norm(s: str) -> str:
    return re.sub(r"[^a-z0-9\s]", " ", (s or "").lower())


def _clean_title(raw: str) -> str:
    t = " ".join((raw or "").split())
    t = re.sub(r"\s*\|\|\s*Go to HomePage.*$", "", t, flags=re.I)
    t = re.sub(r"\s*Official Website.*$", "", t, flags=re.I)
    return t.strip()[:120] or "Title"


def _is_junk(title: str, url: str) -> bool:
    low_t = " ".join(_norm(title).split())
    low_u = urlparse(url).path.lower()
    if len(low_t) < 3:
        return True
    if any(m in low_t or m in low_u for m in STOP_MARKERS):
        return True
    if any(p in low_u for p in ("/tag/", "/category/", "/page/", "/privacy", "/dmca", "/contact", "/about", "/terms", "wp-login")):
        return True
    return False


def to_tg_deep_link(url: str) -> str:
    if not url or url.startswith("tg://"):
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


def _fetch(url: str, method: str = "GET", params=None, data=None, timeout: int = 8) -> str | None:
    try:
        if method.upper() == "POST":
            r = SESSION.post(url, params=params, data=data, timeout=timeout, allow_redirects=False)
        else:
            r = SESSION.get(url, params=params, timeout=timeout, allow_redirects=False)

        if r.status_code in (301, 302, 303, 307, 308):
            loc = urljoin(url, r.headers.get("Location", ""))
            if not _same_host(loc):
                return None
            r = SESSION.get(loc, timeout=timeout, allow_redirects=True)

        if r.status_code == 200 and r.text and _same_host(r.url):
            return r.text
    except Exception:
        pass
    return None


def _variants(query: str) -> list[str]:
    base = " ".join(_norm(query).split())
    if not base:
        return [query.strip()]
    out = [query.strip(), base]
    cleaned = re.sub(
        r"\b(movie|movies|series|web|season|s0\d|hindi|dubbed|480p|720p|1080p|hd)\b",
        "",
        base,
    )
    cleaned = " ".join(cleaned.split())
    if cleaned and cleaned not in out:
        out.append(cleaned)
    compact = base.replace(" ", "")
    if len(compact) >= 3 and compact not in out:
        out.append(compact)
    return out[:4]


def _score(query: str, title: str, url: str) -> float:
    if _is_junk(title, url):
        return -1.0
    q = " ".join(_norm(query).split())
    t = " ".join(_norm(title).split())
    slug = " ".join(_norm(url.rstrip("/").split("/")[-1].replace("-", " ")).split())
    if not q:
        return -1.0

    hay = f"{t} {slug}"
    words = hay.split()
    tokens = [x for x in q.split() if len(x) >= 2]
    if not tokens:
        return -1.0

    score = 0.0
    hits = 0

    if re.search(rf"\b{re.escape(q)}\b", hay):
        score += 140.0
        hits = len(tokens)
    elif q in hay:
        score += 95.0
        hits = len(tokens)

    for tok in tokens:
        if re.search(rf"\b{re.escape(tok)}\b", hay):
            score += 50.0
            hits += 1
        elif tok in hay:
            score += 30.0
            hits += 1
        else:
            best = max((SequenceMatcher(None, tok, w).ratio() for w in words), default=0.0)
            if best >= 0.78:
                score += best * 40.0
                hits += 1

    if hits == 0:
        return -1.0
    if MEDIA_RE.search(title):
        score += 20.0
    return score


def _extract_forms(html: str, base_url: str, query: str) -> list[tuple[str, str, dict]]:
    soup = BeautifulSoup(html, "html.parser")
    calls = []
    for form in soup.select("form"):
        inp = form.select_one("input[type='search'], input[type='text'], input[name]")
        if not inp:
            continue
        name = (inp.get("name") or "q").strip()
        action = urljoin(base_url, (form.get("action") or "").strip() or base_url)
        if not _same_host(action):
            continue
        method = (form.get("method") or "GET").strip().upper()
        params = {h["name"]: h.get("value", "") for h in form.select("input[type='hidden'][name]")}
        params[name] = query
        calls.append((action, method, params))
    return calls


def _extract_results(html: str, base_url: str, variants: list[str], out: dict):
    soup = BeautifulSoup(html, "html.parser")
    for bad in soup.select("header, nav, footer, script, style, noscript, iframe"):
        bad.decompose()

    for a in soup.select("a[href]"):
        href = urljoin(base_url, (a.get("href") or "").strip())
        if not _is_http(href) or not _same_host(href) or _is_asset(href):
            continue
        title = _clean_title(a.get_text(" ", strip=True) or href.rstrip("/").split("/")[-1].replace("-", " "))
        if _is_junk(title, href):
            continue
        sc = max(_score(v, title, href) for v in variants)
        if sc >= 40.0 and (href not in out or sc > out[href]["score"]):
            out[href] = {"title": title, "url": href, "score": sc}


def _parse_xml(xml_text: str):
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
                    title = _clean_title(title_el.text if title_el and title_el.text else u.rstrip("/").split("/")[-1].replace("-", " "))
                    entries.append({"title": title, "url": u})
    except Exception:
        pass
    return locs, entries


def build_archive_index(force: bool = False):
    now = time.time()
    if not force and ARCHIVE_INDEX["items"] and (now - ARCHIVE_INDEX["ts"]) < INDEX_TTL:
        return ARCHIVE_INDEX["items"]

    with INDEX_LOCK:
        now = time.time()
        if not force and ARCHIVE_INDEX["items"] and (now - ARCHIVE_INDEX["ts"]) < INDEX_TTL:
            return ARCHIVE_INDEX["items"]
        ARCHIVE_INDEX["building"] = True

    items, seen_urls, seen_pages = [], set(), set()

    def add(title: str, href: str):
        if not _is_http(href) or _is_asset(href) or href in seen_urls:
            return
        clean = _clean_title(title)
        if _is_junk(clean, href):
            return
        seen_urls.add(href)
        items.append({"title": clean, "url": href})

    sub_maps = []
    for sx in (
        f"{SITE_BASE}/feed/",
        f"{SITE_BASE}/feeds/posts/default?alt=rss",
        f"{SITE_BASE}/sitemap_index.xml",
        f"{SITE_BASE}/sitemap.xml",
        f"{SITE_BASE}/post-sitemap.xml",
    ):
        txt = _fetch(sx, "GET", timeout=7)
        if not txt:
            continue
        locs, entries = _parse_xml(txt)
        for ent in entries:
            add(ent["title"], ent["url"])
        for loc in locs:
            if loc.endswith(".xml") and len(sub_maps) < 8:
                sub_maps.append(loc)
            elif _is_http(loc):
                add(loc.rstrip("/").split("/")[-1].replace("-", " "), loc)

    for sub in sub_maps:
        txt = _fetch(sub, "GET", timeout=7)
        if not txt:
            continue
        locs, entries = _parse_xml(txt)
        for ent in entries:
            add(ent["title"], ent["url"])
        for loc in locs:
            if not loc.endswith(".xml") and _is_http(loc):
                add(loc.rstrip("/").split("/")[-1].replace("-", " "), loc)

    queue = [SITE_BASE + "/"]
    crawled = 0
    while queue and crawled < MAX_PAGES:
        page_url = queue.pop(0)
        if page_url in seen_pages:
            continue
        seen_pages.add(page_url)
        html = _fetch(page_url, "GET", timeout=7)
        if not html:
            continue
        crawled += 1
        soup = BeautifulSoup(html, "html.parser")
        for a in soup.select("article a[href], h2 a[href], h3 a[href], .post a[href], .movie a[href], a[href]"):
            href = urljoin(page_url, (a.get("href") or "").strip())
            txt = " ".join(a.get_text(" ", strip=True).split())
            if _same_host(href) and len(txt) >= 3:
                add(txt, href)
        for a in soup.select("a[rel='next'], a.next, .pagination a, .nav-links a, .page-numbers"):
            t = " ".join(a.get_text(" ", strip=True).lower().split())
            c = " ".join(a.get("class") or []).lower()
            r = " ".join(a.get("rel") or []).lower()
            if "next" in r or "next" in c or t in ("next", "next »", "next page", "older posts", "»", ">"):
                h = urljoin(page_url, (a.get("href") or "").strip())
                if _is_http(h) and _same_host(h) and h not in seen_pages:
                    queue.append(h)
                    break

    with INDEX_LOCK:
        if items:
            ARCHIVE_INDEX["ts"] = time.time()
            ARCHIVE_INDEX["items"] = items[:5000]
        ARCHIVE_INDEX["building"] = False
    return ARCHIVE_INDEX["items"]


def _start_background_index():
    if ARCHIVE_INDEX["building"]:
        return
    threading.Thread(target=build_archive_index, kwargs={"force": False}, daemon=True).start()


def live_search(query: str) -> list[dict]:
    _cleanup()
    q_key = " ".join(_norm(query).split()) or query.strip().lower()
    if q_key in SEARCH_CACHE:
        return SEARCH_CACHE[q_key]["items"]

    variants = _variants(query)
    found = {}
    tasks = []

    home_html = _fetch(SITE_BASE + "/", "GET", timeout=8) or ""
    if home_html:
        _extract_results(home_html, SITE_BASE + "/", variants, found)
        for v in variants[:2]:
            for action, method, params in _extract_forms(home_html, SITE_BASE + "/", v)[:3]:
                tasks.append((
                    action,
                    method,
                    params if method == "GET" else None,
                    params if method == "POST" else None,
                    action,
                ))

    for v in variants[:3]:
        q = quote_plus(v)
        for ep in (
            f"{SITE_BASE}/search.php?q={q}",
            f"{SITE_BASE}/?s={q}",
            f"{SITE_BASE}/search?q={q}",
            f"{SITE_BASE}/wp-json/wp/v2/search?search={q}&per_page=10",
            f"{SITE_BASE}/feeds/posts/summary?alt=json&q={q}",
        ):
            tasks.append((ep, "GET", None, None, ep))

    with ThreadPoolExecutor(max_workers=8) as pool:
        fmap = {pool.submit(_fetch, u, m, p, d, 8): base for (u, m, p, d, base) in tasks}
        for fut in as_completed(fmap, timeout=10):
            base = fmap[fut]
            try:
                txt = fut.result()
            except Exception:
                continue
            if not txt:
                continue

            stripped = txt.lstrip()
            if stripped.startswith(("{", "[")):
                try:
                    js = json.loads(stripped)
                    if isinstance(js, list):
                        for row in js:
                            href = row.get("url") or ""
                            title = _clean_title(row.get("title") or "")
                            if _is_http(href) and not _is_asset(href):
                                sc = max(_score(v, title, href) for v in variants)
                                if sc >= 40.0 and (href not in found or sc > found[href]["score"]):
                                    found[href] = {"title": title, "url": href, "score": sc}
                    elif isinstance(js, dict):
                        for ent in js.get("feed", {}).get("entry", []):
                            href = next((lk.get("href") for lk in ent.get("link", []) if lk.get("rel") == "alternate"), "")
                            title = _clean_title((ent.get("title") or {}).get("$t") or "")
                            if _is_http(href) and not _is_asset(href):
                                sc = max(_score(v, title, href) for v in variants)
                                if sc >= 40.0 and (href not in found or sc > found[href]["score"]):
                                    found[href] = {"title": title, "url": href, "score": sc}
                    continue
                except Exception:
                    pass

            _extract_results(txt, base, variants, found)

    # Always merge archive/sitemap/pagination index so off-homepage uploads are still found
    archive = ARCHIVE_INDEX["items"]
    if not archive and not ARCHIVE_INDEX["building"]:
        archive = build_archive_index(force=False)

    for it in archive:
        sc = max(_score(v, it["title"], it["url"]) for v in variants)
        if sc >= 35.0 and (it["url"] not in found or sc > found[it["url"]]["score"]):
            found[it["url"]] = {"title": it["title"], "url": it["url"], "score": sc}

    ranked = sorted(found.values(), key=lambda x: x["score"], reverse=True)[:10]
    items = [{"title": r["title"], "url": r["url"]} for r in ranked]
    if items:
        SEARCH_CACHE[q_key] = {"ts": time.time(), "items": items}
    return items


def scrape_card(post_url: str) -> dict:
    pkey = _key(post_url)
    if pkey in POST_CACHE:
        return POST_CACHE[pkey]

    html = _fetch(post_url, "GET", timeout=8) or ""
    soup = BeautifulSoup(html, "html.parser")

    h = soup.select_one("h1") or soup.title
    title = _clean_title(h.get_text(" ", strip=True) if h else post_url.rstrip("/").split("/")[-1].replace("-", " "))

    og = soup.select_one("meta[property='og:image']")
    img = soup.select_one("article img[src], .post-body img[src], .entry-content img[src], main img[src]")
    thumb = None
    if og and og.get("content"):
        thumb = urljoin(post_url, og["content"].strip())
    elif img and img.get("src"):
        thumb = urljoin(post_url, img["src"].strip())

    actions = []
    seen = set()
    for a in soup.select("article a[href], .entry-content a[href], .post-body a[href], main a[href]"):
        href = to_tg_deep_link(urljoin(post_url, (a.get("href") or "").strip()))
        if not href or not href.startswith(("http://", "https://", "tg://")) or href in seen:
            continue
        if href.startswith(("http://", "https://")) and _is_asset(href):
            continue
        label = " ".join(a.get_text(" ", strip=True).split())
        if not label or _is_junk(label, href):
            continue
        if any(k in label.lower() for k in ("download", "get link", "watch", "server", "cloud", "file", "telegram", "480p", "720p", "1080p", "t.me")):
            seen.add(href)
            actions.append((label[:55], href))
        if len(actions) >= 8:
            break

    data = {
        "key": pkey,
        "url": post_url,
        "title": title,
        "thumb": thumb if _is_http(thumb or "") else None,
        "actions": actions,
    }
    POST_CACHE[pkey] = data
    return data


@bot.message_handler(commands=["start"])
def cmd_start(m):
    bot.reply_to(m, "Naam bhejo.")


@bot.message_handler(commands=["reindex"])
def cmd_reindex(m):
    wait = bot.reply_to(m, "Syncing...")
    items = build_archive_index(force=True)
    bot.edit_message_text(f"Done: {len(items)}", wait.chat.id, wait.message_id)


@bot.message_handler(commands=["debug"])
def cmd_debug(m):
    parts = m.text.split(maxsplit=1)
    q = parts[1].strip() if len(parts) > 1 else "toxic"
    lines = [f"Index: {len(ARCHIVE_INDEX['items'])}"]
    for ep in (SITE_BASE + "/", f"{SITE_BASE}/search.php?q={quote_plus(q)}", f"{SITE_BASE}/?s={quote_plus(q)}"):
        try:
            r = SESSION.get(ep, timeout=7, allow_redirects=True)
            lines.append(f"{ep} -> {r.status_code} | len={len(r.text)} | hit={q.lower() in r.text.lower()}")
        except Exception as e:
            lines.append(f"{ep} -> ERR: {e}")
    bot.reply_to(m, "\n".join(lines))


@bot.message_handler(func=lambda m: bool(m.text) and not m.text.startswith("/"))
def on_search(m):
    query = m.text.strip()
    wait = bot.reply_to(m, f"Searching <b>{query}</b>...")
    items = live_search(query)
    if not items:
        bot.edit_message_text("Kuch nahi mila.", wait.chat.id, wait.message_id)
        return

    skey = _key(f"s|{query.lower()}|{time.time()}")
    SEARCH_CACHE[skey] = {"ts": time.time(), "query": query, "items": items}

    kb = InlineKeyboardMarkup(row_width=1)
    for i, it in enumerate(items):
        kb.add(InlineKeyboardButton(f"🎬 {it['title'][:55]}", callback_data=f"open|{skey}|{i}"))
    bot.edit_message_text(f"<b>{query}</b>", wait.chat.id, wait.message_id, reply_markup=kb)


@bot.callback_query_handler(func=lambda c: True)
def on_cb(c):
    parts = c.data.split("|")
    cmd = parts[0]

    if cmd == "open":
        _, skey, idx = parts
        items = SEARCH_CACHE.get(skey, {}).get("items", [])
        idx = int(idx)
        if idx >= len(items):
            bot.answer_callback_query(c.id, "Dobara search karo.")
            return
        post = scrape_card(items[idx]["url"])
        kb = InlineKeyboardMarkup(row_width=1)
        kb.add(InlineKeyboardButton("⬇️ Download", callback_data=f"dl|{post['key']}"))
        kb.add(InlineKeyboardButton("⬅️ Back", callback_data=f"back|{skey}"))
        try:
            bot.delete_message(c.message.chat.id, c.message.message_id)
        except Exception:
            pass
        if post["thumb"]:
            try:
                bot.send_photo(c.message.chat.id, post["thumb"], caption=f"<b>{post['title']}</b>", reply_markup=kb)
                return
            except Exception:
                pass
        bot.send_message(c.message.chat.id, f"<b>{post['title']}</b>", reply_markup=kb)

    elif cmd == "dl":
        _, pkey = parts
        post = POST_CACHE.get(pkey)
        if not post:
            bot.answer_callback_query(c.id, "Dobara search karo.")
            return
        kb = InlineKeyboardMarkup(row_width=1)
        for label, href in post["actions"]:
            kb.add(InlineKeyboardButton(label, url=href))
        if not post["actions"]:
            kb.add(InlineKeyboardButton("⬇️ Download", url=post["url"]))
        if c.message.photo:
            bot.edit_message_caption(f"<b>{post['title']}</b>", c.message.chat.id, c.message.message_id, reply_markup=kb)
        else:
            bot.edit_message_text(f"<b>{post['title']}</b>", c.message.chat.id, c.message.message_id, reply_markup=kb)

    elif cmd == "back":
        _, skey = parts
        sdata = SEARCH_CACHE.get(skey)
        if not sdata:
            bot.answer_callback_query(c.id, "Dobara search karo.")
            return
        kb = InlineKeyboardMarkup(row_width=1)
        for i, it in enumerate(sdata["items"]):
            kb.add(InlineKeyboardButton(f"🎬 {it['title'][:55]}", callback_data=f"open|{skey}|{i}"))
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
    _start_background_index()
    threading.Thread(target=run_bot, daemon=True).start()
    app.run(host="0.0.0.0", port=PORT)
