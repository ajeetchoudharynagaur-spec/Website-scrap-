import os
import re
import time
import threading
from urllib.parse import urljoin, quote_plus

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
SEARCH_CACHE = {}   # key -> {"ts": float, "query": str, "items": list}
POST_CACHE = {}     # pkey -> {"ts": float, "url": str, "title": str, "thumb": str|None, "details": str, "qualities": dict}
PLATFORM_CACHE = {} # ckey -> {"ts": float, "links": list}


def _key(val: str) -> str:
    return str(abs(hash(val)) % 10**9)


def _cleanup():
    now = time.time()
    for store in (SEARCH_CACHE, POST_CACHE, PLATFORM_CACHE):
        expired = [k for k, v in store.items() if now - v.get("ts", 0) > TTL]
        for k in expired:
            store.pop(k, None)


def _is_http_url(u: str) -> bool:
    return bool(u) and u.startswith(("http://", "https://"))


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
                if len(items) >= 6:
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

    p = soup.select_one("article p, .entry-content p, .post-body p, p")
    details = " ".join(p.get_text(" ", strip=True).split())[:220] if p else ""

    qualities = {}
    for a in soup.select("a[href]"):
        txt = " ".join(a.get_text(" ", strip=True).split())
        href = urljoin(post_url, (a.get("href") or "").strip())
        if not _is_http_url(href):
            continue
        for q in ("480p", "720p", "1080p", "2160p"):
            if re.search(rf"\b{q}\b", txt, re.I) and q not in qualities:
                qualities[q] = href

    data = {
        "ts": time.time(),
        "url": post_url,
        "title": title,
        "thumb": thumb if _is_http_url(thumb or "") else None,
        "details": details,
        "qualities": qualities,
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

    tg_links = []
    mirror_links = []
    seen = set()

    def collect_from_html(html_text: str, base_url: str):
        soup = BeautifulSoup(html_text, "html.parser")
        for a in soup.select("a[href]"):
            label = " ".join(a.get_text(" ", strip=True).split())
            href = urljoin(base_url, (a.get("href") or "").strip())
            if not _is_http_url(href) or href in seen:
                continue

            low = (label + " " + href).lower()
            if "t.me/" in low or "telegram.me/" in low or "telegram.dog/" in low:
                seen.add(href)
                tg_links.append((label[:35] or "Telegram File", href))
            elif any(k in low for k in (
                "cloud", "hubcloud", "gdflix", "pixeldrain",
                "gofile", "drivenext", "mediafire", "buzz", "download"
            )):
                seen.add(href)
                mirror_links.append((label[:35] or "Download", href))

    try:
        r = requests.get(qual_url, headers=HEADERS, timeout=15, allow_redirects=True)
        collect_from_html(r.text, r.url)

        if not tg_links:
            nxt = _extract_redirect_fallback(r.text, r.url)
            if _is_http_url(nxt):
                r2 = requests.get(nxt, headers=HEADERS, timeout=15, allow_redirects=True)
                collect_from_html(r2.text, r2.url)
    except Exception:
        pass

    links = (tg_links + mirror_links)[:10]
    if not links and _is_http_url(qual_url):
        links = [("Open Link", qual_url)]

    PLATFORM_CACHE[ckey] = {"ts": time.time(), "links": links}
    return links


def kb_step1(pkey: str, skey: str):
    kb = InlineKeyboardMarkup()
    kb.add(InlineKeyboardButton("⬇️ Download", callback_data=f"s2|{pkey}|{skey}"))
    kb.add(InlineKeyboardButton("⬅️ Results", callback_data=f"back|{skey}"))
    return kb


def kb_step2(pkey: str, skey: str, quals: list):
    kb = InlineKeyboardMarkup(row_width=3)
    if quals:
        kb.add(*[InlineKeyboardButton(q, callback_data=f"s3|{pkey}|{skey}|{q}") for q in quals])
    kb.add(InlineKeyboardButton("⬅️ Back", callback_data=f"s1|{pkey}|{skey}"))
    return kb


def kb_step3(pkey: str, skey: str, q: str, links: list):
    kb = InlineKeyboardMarkup(row_width=1)
    for label, href in links:
        if _is_http_url(href):
            kb.add(InlineKeyboardButton(label, url=href))
    kb.add(InlineKeyboardButton("⬅️ Qualities", callback_data=f"s2|{pkey}|{skey}"))
    return kb


@bot.message_handler(commands=["start"])
def cmd_start(m):
    bot.reply_to(m, "Movie का नाम लिखो, मैं वेबसाइट के आर्काइव से सर्च करके स्टेप्स दिखा दूंगा।")


@bot.message_handler(func=lambda m: bool(m.text) and not m.text.startswith("/"))
def on_search(m):
    query = m.text.strip()
    wait = bot.reply_to(m, f"Searching <b>{query}</b>...")
    items = scrape_search(query)
    if not items:
        bot.edit_message_text("कोई रिजल्ट नहीं मिला।", wait.chat.id, wait.message_id)
        return

    skey = _key(f"list|{query.lower()}|{time.time()}")
    SEARCH_CACHE[skey] = {"ts": time.time(), "query": query, "items": items}

    kb = InlineKeyboardMarkup(row_width=1)
    for i, it in enumerate(items):
        kb.add(InlineKeyboardButton(f"🎬 {it['title'][:55]}", callback_data=f"pick|{skey}|{i}"))
    bot.edit_message_text(f"<b>Results:</b> {query}", wait.chat.id, wait.message_id, reply_markup=kb)


@bot.callback_query_handler(func=lambda c: True)
def on_cb(c):
    parts = c.data.split("|")
    cmd = parts[0]

    if cmd == "pick":
        _, skey, idx = parts
        items = SEARCH_CACHE.get(skey, {}).get("items", [])
        idx = int(idx)
        if idx >= len(items):
            bot.answer_callback_query(c.id, "Expired")
            return
        pkey, post = scrape_post(items[idx]["url"])
        cap = f"<b>{post['title']}</b>\n{post['details']}\n\n<b>Step 1/3</b>"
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
            bot.answer_callback_query(c.id, "Cache expire")
            return
        cap = f"<b>{post['title']}</b>\n{post['details']}\n\n<b>Step 1/3</b>"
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
            bot.answer_callback_query(c.id, "Cache expire")
            return
        quals = list(post["qualities"].keys())
        txt = f"<b>{post['title']}</b>\n<b>Step 2/3:</b> Quality चुनो" if quals else f"<b>{post['title']}</b>\nQuality नहीं मिली।"
        if c.message.photo:
            bot.edit_message_caption(txt, c.message.chat.id, c.message.message_id, reply_markup=kb_step2(pkey, skey, quals))
        else:
            bot.edit_message_text(txt, c.message.chat.id, c.message.message_id, reply_markup=kb_step2(pkey, skey, quals))

    elif cmd == "s3":
        _, pkey, skey, q = parts
        post = POST_CACHE.get(pkey)
        qual_url = post["qualities"].get(q) if post else None
        if not qual_url:
            bot.answer_callback_query(c.id, "Link expire")
            return
        links = scrape_platforms(qual_url)
        txt = f"<b>{post['title']}</b> ({q})\n<b>Step 3/3:</b> Platform चुनो"
        if c.message.photo:
            bot.edit_message_caption(txt, c.message.chat.id, c.message.message_id, reply_markup=kb_step3(pkey, skey, q, links))
        else:
            bot.edit_message_text(txt, c.message.chat.id, c.message.message_id, reply_markup=kb_step3(pkey, skey, q, links))

    elif cmd == "back":
        _, skey = parts
        sdata = SEARCH_CACHE.get(skey)
        if not sdata:
            bot.answer_callback_query(c.id, "Cache expire")
            return
        kb = InlineKeyboardMarkup(row_width=1)
        for i, it in enumerate(sdata["items"]):
            kb.add(InlineKeyboardButton(f"🎬 {it['title'][:55]}", callback_data=f"pick|{skey}|{i}"))
        try:
            bot.delete_message(c.message.chat.id, c.message.message_id)
        except Exception:
            pass
        bot.send_message(c.message.chat.id, f"<b>Results:</b> {sdata['query']}", reply_markup=kb)


app = Flask(__name__)


@app.get("/")
def health():
    return "ok", 200


def run_bot():
    bot.infinity_polling(skip_pending=True, timeout=20, long_polling_timeout=20)


if __name__ == "__main__":
    threading.Thread(target=run_bot, daemon=True).start()
    app.run(host="0.0.0.0", port=PORT)
