import os
import re
import time
import threading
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
SEARCH_CACHE = {}
POST_CACHE = {}
PLATFORM_CACHE = {}


def _key(val: str) -> str:
    return str(abs(hash(val)) % 10**9)


def _cleanup():
    now = time.time()
    for store in (SEARCH_CACHE, POST_CACHE, PLATFORM_CACHE):
        for k in [k for k, v in store.items() if now - v.get("ts", 0) > TTL]:
            store.pop(k, None)


def _is_http_url(u: str) -> bool:
    return bool(u) and u.startswith(("http://", "https://"))


def to_tg_deep_link(url: str) -> str:
    """
    https://t.me/botname?start=PAYLOAD -> tg://resolve?domain=botname&start=PAYLOAD
    Browser load hi nahi hoga, seedha Telegram app open hoga.
    """
    if not url:
        return url
    parsed = urlparse(url)
    host = (parsed.netloc or "").lower()
    if host in ("t.me", "www.t.me", "telegram.me", "telegram.dog"):
        path = parsed.path.strip("/")
        if path and "/" not in path:
            qs = parse_qs(parsed.query)
            start = qs.get("start", [None])[0]
            if start:
                return f"tg://resolve?domain={path}&start={start}"
            return f"tg://resolve?domain={path}"
    return url


def scrape_search(query: str):
    _cleanup()
    q_norm = " ".join(query.lower().split())
    cache_id = f"q:{q_norm}"
    if cache_id in SEARCH_CACHE:
        return SEARCH_CACHE[cache_id]["items"]

    endpoints = [
        f"{SITE_BASE}/?s={quote_plus(query)}",
        f"{SITE_BASE}/search?q={quote_plus(query)}",
    ]
    items, seen = [], set()
    tokens = [t for t in q_norm.split() if len(t) > 1] or [q_norm]

    for url in endpoints:
        try:
            r = requests.get(url, headers=HEADERS, timeout=15)
            if r.status_code != 200:
                continue
            soup = BeautifulSoup(r.text, "html.parser")
            for a in soup.select("article a[href], h2 a[href], h3 a[href], .post-title a[href], a[href]"):
                title = " ".join(a.get_text(" ", strip=True).split())
                href = urljoin(url, (a.get("href") or "").strip())
                if len(title) < 3 or href in seen or not _is_http_url(href):
                    continue
                if any(t in title.lower() for t in tokens):
                    seen.add(href)
                    items.append({"title": title[:120], "url": href})
                if len(items) >= 8:
                    break
            if items:
                break
        except Exception:
            continue

    SEARCH_CACHE[cache_id] = {"ts": time.time(), "query": query, "items": items}
    return items


def scrape_post(post_url: str):
    _cleanup()
    pkey = _key(post_url)
    if pkey in POST_CACHE:
        return pkey, POST_CACHE[pkey]

    r = requests.get(post_url, headers=HEADERS, timeout=15)
    r.raise_for_status()
    soup = BeautifulSoup(r.text, "html.parser")

    h = soup.select_one("h1") or soup.title
    title = " ".join(h.get_text(" ", strip=True).split())[:120] if h else "Movie"

    og = soup.select_one("meta[property='og:image']")
    img = soup.select_one("article img[src], .post-body img[src], .entry-content img[src]")
    thumb = None
    if og and og.get("content"):
        thumb = urljoin(post_url, og["content"].strip())
    elif img and img.get("src"):
        thumb = urljoin(post_url, img["src"].strip())

    # Exact quality/download buttons jaise site par hain (custom 480/720/1080 template nahi)
    qualities = []  # list of (label, href)
    seen = set()
    skip_words = ("home", "privacy", "dmca", "contact", "about", "menu", "login", "telegram channel", "join")
    for a in soup.select("article a[href], .entry-content a[href], .post-body a[href], main a[href], a[href]"):
        label = " ".join(a.get_text(" ", strip=True).split())
        href = urljoin(post_url, (a.get("href") or "").strip())
        if not label or not _is_http_url(href) or href in seen:
            continue
        low = label.lower()
        if any(sw in low for sw in skip_words):
            continue
        if any(k in low for k in ("480p", "720p", "1080p", "2160p", "4k", "hevc", "hd", "web-dl", "mb", "gb", "episode", "download", "season", "ep ")):
            seen.add(href)
            qualities.append((label[:55], href))
        if len(qualities) >= 12:
            break

    data = {
        "ts": time.time(),
        "url": post_url,
        "title": title,
        "thumb": thumb if _is_http_url(thumb or "") else None,
        "qualities": qualities,
    }
    POST_CACHE[pkey] = data
    return pkey, data


def _extract_redirect_fallback(html_text: str, base_url: str):
    meta = re.search(r'url=["\']?([^"\'>\s]+)', html_text, re.I)
    if meta:
        return urljoin(base_url, meta.group(1))
    js_loc = re.search(
        r'(?:window\.location(?:\.href)?|location\.replace)\s*=\s*["\']([^"\']+)["\']',
        html_text, re.I
    )
    if js_loc:
        return urljoin(base_url, js_loc.group(1))
    return None


def scrape_platforms(qual_url: str):
    _cleanup()
    ckey = _key(qual_url)
    if ckey in PLATFORM_CACHE:
        return PLATFORM_CACHE[ckey]["links"]

    tg_links = []
    mirror_links = []
    seen = set()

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
                # Direct tg://resolve taaki browser mein ERR_CONNECTION_ABORTED na aaye
                tg_links.append((label[:35] or "Telegram File", to_tg_deep_link(href)))
            elif any(k in low for k in (
                "cloud", "hubcloud", "gdflix", "pixeldrain",
                "gofile", "drivenext", "mediafire", "buzz", "download"
            )):
                seen.add(href)
                mirror_links.append((label[:35] or "Download", href))

    try:
        r = requests.get(qual_url, headers=HEADERS, timeout=15, allow_redirects=True)
        collect(r.text, r.url)
        if not tg_links:
            nxt = _extract_redirect_fallback(r.text, r.url)
            if _is_http_url(nxt):
                r2 = requests.get(nxt, headers=HEADERS, timeout=15, allow_redirects=True)
                collect(r2.text, r2.url)
    except Exception:
        pass

    links = (tg_links + mirror_links)[:10]
    if not links and _is_http_url(qual_url):
        links = [("Open Download", to_tg_deep_link(qual_url))]

    PLATFORM_CACHE[ckey] = {"ts": time.time(), "links": links}
    return links


def kb_step1(pkey: str, skey: str):
    kb = InlineKeyboardMarkup()
    kb.add(InlineKeyboardButton("⬇️ Download", callback_data=f"s2|{pkey}|{skey}"))
    kb.add(InlineKeyboardButton("⬅️ Back", callback_data=f"back|{skey}"))
    return kb


def kb_step2(pkey: str, skey: str, qualities: list):
    kb = InlineKeyboardMarkup(row_width=1)
    for idx, (label, _) in enumerate(qualities):
        kb.add(InlineKeyboardButton(label, callback_data=f"s3|{pkey}|{skey}|{idx}"))
    kb.add(InlineKeyboardButton("⬅️ Back", callback_data=f"s1|{pkey}|{skey}"))
    return kb


def kb_step3(pkey: str, skey: str, links: list):
    kb = InlineKeyboardMarkup(row_width=1)
    for label, href in links:
        if href.startswith(("http://", "https://", "tg://")):
            kb.add(InlineKeyboardButton(label, url=href))
    kb.add(InlineKeyboardButton("⬅️ Back", callback_data=f"s2|{pkey}|{skey}"))
    return kb


@bot.message_handler(commands=["start"])
def cmd_start(m):
    bot.reply_to(m, "Movie ya Web Series ka naam bhejo.")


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
    bot.edit_message_text(f"<b>{query}</b> ke results:", wait.chat.id, wait.message_id, reply_markup=kb)


@bot.callback_query_handler(func=lambda c: True)
def on_cb(c):
    parts = c.data.split("|")
    cmd = parts[0]

    if cmd == "pick":
        _, skey, idx = parts
        items = SEARCH_CACHE.get(skey, {}).get("items", [])
        idx = int(idx)
        if idx >= len(items):
            bot.answer_callback_query(c.id, "Expired, dobara search karo.")
            return
        pkey, post = scrape_post(items[idx]["url"])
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
            bot.answer_callback_query(c.id, "Expired, dobara search karo.")
            return
        cap = f"<b>{post['title']}</b>"
        if c.message.photo and post["thumb"]:
            bot.edit_message_media(
                InputMediaPhoto(post["thumb"], caption=cap),
                c.message.chat.id, c.message.message_id,
                reply_markup=kb_step1(pkey, skey),
            )
        else:
            bot.edit_message_text(cap, c.message.chat.id, c.message.message_id, reply_markup=kb_step1(pkey, skey))

    elif cmd == "s2":
        _, pkey, skey = parts
        post = POST_CACHE.get(pkey)
        if not post:
            bot.answer_callback_query(c.id, "Expired, dobara search karo.")
            return
        quals = post["qualities"]
        txt = f"<b>{post['title']}</b>\nSelect option:" if quals else f"<b>{post['title']}</b>\nOptions nahi mile."
        if c.message.photo:
            bot.edit_message_caption(txt, c.message.chat.id, c.message.message_id, reply_markup=kb_step2(pkey, skey, quals))
        else:
            bot.edit_message_text(txt, c.message.chat.id, c.message.message_id, reply_markup=kb_step2(pkey, skey, quals))

    elif cmd == "s3":
        _, pkey, skey, idx = parts
        post = POST_CACHE.get(pkey)
        if not post:
            bot.answer_callback_query(c.id, "Expired, dobara search karo.")
            return
        idx = int(idx)
        if idx >= len(post["qualities"]):
            bot.answer_callback_query(c.id, "Expired, dobara search karo.")
            return
        label, qual_url = post["qualities"][idx]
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
            bot.answer_callback_query(c.id, "Expired, dobara search karo.")
            return
        kb = InlineKeyboardMarkup(row_width=1)
        for i, it in enumerate(sdata["items"]):
            kb.add(InlineKeyboardButton(f"🎬 {it['title'][:55]}", callback_data=f"pick|{skey}|{i}"))
        try:
            bot.delete_message(c.message.chat.id, c.message.message_id)
        except Exception:
            pass
        bot.send_message(c.message.chat.id, f"<b>{sdata['query']}</b> ke results:", reply_markup=kb)


app = Flask(__name__)


@app.get("/")
def health():
    return "ok", 200


def run_bot():
    bot.infinity_polling(skip_pending=True, timeout=20, long_polling_timeout=20)


if __name__ == "__main__":
    threading.Thread(target=run_bot, daemon=True).start()
    app.run(host="0.0.0.0", port=PORT)
