import io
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
from PIL import Image
import telebot
from telebot.types import InlineKeyboardMarkup, InlineKeyboardButton

BOT_TOKEN = os.getenv("BOT_TOKEN", "").strip()
SITE_BASE = os.getenv("SITE_BASE", "").strip().rstrip("/")
PORT = int(os.getenv("PORT", "10000"))
MAX_PAGES = int(os.getenv("MAX_PAGES", "20"))

FORCE_CH_1 = os.getenv("FORCE_CH_1", "@NewHindiMovies_WebSeries26").strip()
FORCE_CH_2 = os.getenv("FORCE_CH_2", "@backup_channel26").strip()
FORCE_CHANNELS = [c for c in (FORCE_CH_1, FORCE_CH_2) if c]

TG_FILE_BOT = os.getenv("TG_FILE_BOT", "filesdlb_bot").strip().lstrip("@")
MASK_BASE_HOST = urlparse(os.getenv("MASK_BASE_URL", "").strip()).netloc.lower()

ADMIN_ID = int(os.getenv("ADMIN_ID", "0").strip() or "0")
WATCH_INTERVAL = int(os.getenv("WATCH_INTERVAL", "60"))
MONGO_URI = os.getenv("MONGO_URI", "").strip()

CROP_TOP_PCT = float(os.getenv("CROP_TOP_PCT", "0.10"))
CROP_BOT_PCT = float(os.getenv("CROP_BOT_PCT", "0.10"))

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

TTL = 3600
INDEX_TTL = 1800
SEARCH_CACHE = {}
POST_CACHE = {}
QUAL_CACHE = {}
FINAL_CACHE = {}
URL_STORE = {}
PENDING_ACTION = {}
ARCHIVE_INDEX = {"ts": 0.0, "items": [], "building": False}
INDEX_LOCK = threading.Lock()

SEEN_URLS = set()
WATCH_LOCK = threading.Lock()
WATCH_STATS = {"last_check": 0.0, "last_new": 0, "runs": 0}
_MONGO_COL = None

if MONGO_URI:
    try:
        from pymongo import MongoClient
        _mclient = MongoClient(MONGO_URI, serverSelectionTimeoutMS=4000)
        _MONGO_COL = _mclient["website_scrap_watcher"]["seen_urls"]
    except Exception:
        _MONGO_COL = None

SESSION = requests.Session()
SESSION.headers.update(HEADERS)

ASSET_EXTS = (
    ".jpg", ".jpeg", ".png", ".webp", ".gif", ".svg",
    ".css", ".js", ".ico", ".woff", ".woff2", ".mp4", ".mkv", ".zip",
)

STOP_MARKERS = (
    "search results for", "how to download", "how-to-download", "disclaimer",
    "privacy policy", "dmca", "contact", "about us", "terms", "copyright",
    "movie request", "join our telegram", "telegram channel", "sitemap",
    "login", "register",
)

MEDIA_RE = re.compile(
    r"\b(20\d\d|19\d\d|480p|720p|1080p|2160p|4k|hdrip|bluray|web-?dl|dual audio|dubbed|esub|hevc|season|episode)\b",
    re.I,
)

TG_EXTRACT_RE = re.compile(
    r"(?:https?://(?:t\.me|telegram\.me|telegram\.dog)/([A-Za-z0-9_]+)(?:\?[^\s'\"<>]*start=([A-Za-z0-9_\-]+))?|"
    r"tg://resolve\?[^\s'\"<>]*domain=([A-Za-z0-9_]+)(?:&amp;|&)?(?:start=([A-Za-z0-9_\-]+))?)",
    re.I,
)

HOST_ID_PATH_RE = re.compile(
    r"/(?:cloud|drive|file|f|dl|v|view|share|watch|get|d|s|m|link|open|stream|fetch|id|token|code)/([A-Za-z0-9_\-]{4,})",
    re.I,
)

TG_SIGNAL_RE = re.compile(
    r"(?:t\.me/|telegram\.me/|telegram\.dog/|tg://resolve|telegram\s*file|filesdl)",
    re.I,
)


def _key(val: str) -> str:
    return str(abs(hash(val)) % 10**9)


def _remember_url(url: str) -> str:
    k = _key("u|" + url)
    URL_STORE[k] = url
    return k


def _cleanup():
    now = time.time()
    for store in (SEARCH_CACHE, POST_CACHE, QUAL_CACHE, FINAL_CACHE):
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
    t = re.sub(r"\b(filmyfly|filmy4wap|filmy4web|moviesmod|vegamovies)(\.[a-z]+)?\b", "", t, flags=re.I)
    t = re.sub(r"\s{2,}", " ", t).strip(" -|:")
    return t[:120] or "Movie"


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


def _channel_url(ch: str) -> str:
    ch = ch.strip()
    if ch.startswith(("http://", "https://")):
        return ch
    if ch.startswith("@"):
        return f"https://t.me/{ch[1:]}"
    return f"https://t.me/{ch}"


def _check_force_sub(user_id: int) -> list[str]:
    missing = []
    for ch in FORCE_CHANNELS:
        chat_ref = int(ch) if ch.lstrip("-").isdigit() else ch
        try:
            member = bot.get_chat_member(chat_ref, user_id)
            if member.status in ("left", "kicked"):
                missing.append(ch)
        except Exception:
            missing.append(ch)
    return missing


def _force_sub_markup(missing: list[str], retry_data: str = "retry_fsub") -> InlineKeyboardMarkup:
    kb = InlineKeyboardMarkup(row_width=1)
    for idx, ch in enumerate(missing, start=1):
        kb.add(InlineKeyboardButton(f"📢 Join Channel {idx}", url=_channel_url(ch)))
    kb.add(InlineKeyboardButton("✅ Joined — Try Again", callback_data=retry_data))
    return kb


def _guard_force_sub(user_id: int, chat_id: int, action_data: str, reply_to_id: int | None = None) -> bool:
    if not FORCE_CHANNELS:
        return True
    missing = _check_force_sub(user_id)
    if not missing:
        return True
    PENDING_ACTION[user_id] = action_data
    msg = "🔒 <b>Access Locked</b>\nPlease join both required channels below to continue."
    kb = _force_sub_markup(missing, retry_data="retry_fsub")
    if reply_to_id:
        bot.send_message(chat_id, msg, reply_to_message_id=reply_to_id, reply_markup=kb)
    else:
        bot.send_message(chat_id, msg, reply_markup=kb)
    return False


def _download_now_button(url: str, pulse: bool = False) -> InlineKeyboardButton:
    label = "⚡⬇️ Download Now" if pulse else "⬇️ Download Now"
    return InlineKeyboardButton(label, url=url)


def to_tg_deep_link(url: str) -> str:
    if not url:
        return url
    if url.startswith("tg://"):
        return url
    m = TG_EXTRACT_RE.search(url)
    if m:
        dom = m.group(1) or m.group(3)
        start = m.group(2) or m.group(4)
        if dom and dom.lower() not in ("share", "joinchat", "s"):
            return f"tg://resolve?domain={dom}&start={start}" if start else f"tg://resolve?domain={dom}"
    parsed = urlparse(url)
    host = (parsed.netloc or "").lower()
    if host in ("t.me", "www.t.me", "telegram.me", "telegram.dog"):
        parts = [p for p in parsed.path.split("/") if p]
        if parts and parts[0].lower() not in ("s", "share", "joinchat"):
            domain = parts[0]
            qs = parse_qs(parsed.query)
            start = qs.get("start", [None])[0]
            return f"tg://resolve?domain={domain}&start={start}" if start else f"tg://resolve?domain={domain}"
    return url


def _fetch(
    url: str,
    method: str = "GET",
    params=None,
    data=None,
    timeout: int = 10,
    client: requests.Session | None = None,
    referer: str | None = None,
) -> tuple[str | None, str]:
    sess = client or SESSION
    headers = {"Referer": referer} if referer else None
    try:
        if method.upper() == "POST":
            r = sess.post(url, params=params, data=data, headers=headers, timeout=timeout, allow_redirects=True)
        else:
            r = sess.get(url, params=params, headers=headers, timeout=timeout, allow_redirects=True)
        if r.status_code == 200 and r.text:
            return r.text, r.url
    except Exception:
        pass
    return None, url


def _resolve_double_redirect(start_url: str, max_hops: int = 7) -> tuple[str, str]:
    fresh = requests.Session()
    fresh.headers.update(HEADERS)

    cur_url = start_url
    html = ""
    visited = set()
    prev_referer = SITE_BASE + "/"

    for _ in range(max_hops):
        if not _is_http(cur_url) or cur_url in visited:
            break
        visited.add(cur_url)
        txt, landed = _fetch(cur_url, "GET", timeout=10, client=fresh, referer=prev_referer)
        if not txt:
            break
        html = txt
        prev_referer = cur_url
        cur_url = landed

        soup = BeautifulSoup(html, "html.parser")
        next_target = None

        meta = soup.select_one("meta[http-equiv='refresh' i]")
        if meta and meta.get("content"):
            m = re.search(r"url\s*=\s*['\"]?([^'\";>\s]+)", meta["content"], re.I)
            if m:
                next_target = urljoin(cur_url, m.group(1))

        if not next_target:
            m = re.search(
                r"(?:window\.location(?:\.href)?|location\.replace|location\.assign)\s*=?\s*\(?['\"](https?://[^'\"]+)['\"]",
                html,
                re.I,
            )
            if m:
                next_target = m.group(1)

        if not next_target:
            for a in soup.select("a[href]"):
                href = urljoin(cur_url, (a.get("href") or "").strip())
                low = (a.get_text(" ", strip=True) + " " + href).lower()
                if "filesdl.top" in low or ("t.me/" in low and "start=" in low):
                    next_target = href
                    break

        if next_target and next_target not in visited:
            cur_url = next_target
            continue
        break

    return html, cur_url


def _crop_poster_bytes(img_url: str) -> bytes | None:
    try:
        r = SESSION.get(img_url, timeout=10, allow_redirects=True)
        if r.status_code != 200 or not r.content:
            return None
        im = Image.open(io.BytesIO(r.content)).convert("RGB")
        w, h = im.size
        top = int(h * max(0.0, min(CROP_TOP_PCT, 0.35)))
        bot_cut = int(h * max(0.0, min(CROP_BOT_PCT, 0.35)))
        if h - top - bot_cut > 80:
            im = im.crop((0, top, w, h - bot_cut))
        out = io.BytesIO()
        im.save(out, format="JPEG", quality=88)
        out.seek(0)
        return out.getvalue()
    except Exception:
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
        if sc >= 35.0 and (href not in out or sc > out[href]["score"]):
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
                if loc_el is not None and loc_el.text:
                    u = loc_el.text.strip()
                    title = _clean_title(
                        title_el.text if (title_el is not None and title_el.text) else u.rstrip("/").split("/")[-1].replace("-", " ")
                    )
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
        txt, _ = _fetch(sx, "GET", timeout=7)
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
        txt, _ = _fetch(sub, "GET", timeout=7)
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
        html, _ = _fetch(page_url, "GET", timeout=7)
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

    home_html, _ = _fetch(SITE_BASE + "/", "GET", timeout=8)
    home_html = home_html or ""
    if home_html:
        _extract_results(home_html, SITE_BASE + "/", variants, found)
        for v in variants[:2]:
            for action, method, params in _extract_forms(home_html, SITE_BASE + "/", v)[:3]:
                tasks.append((action, method, params if method == "GET" else None, params if method == "POST" else None, action))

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
                txt, _ = fut.result()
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
                                if sc >= 35.0 and (href not in found or sc > found[href]["score"]):
                                    found[href] = {"title": title, "url": href, "score": sc}
                    elif isinstance(js, dict):
                        for ent in js.get("feed", {}).get("entry", []):
                            href = next((lk.get("href") for lk in ent.get("link", []) if lk.get("rel") == "alternate"), "")
                            title = _clean_title((ent.get("title") or {}).get("$t") or "")
                            if _is_http(href) and not _is_asset(href):
                                sc = max(_score(v, title, href) for v in variants)
                                if sc >= 35.0 and (href not in found or sc > found[href]["score"]):
                                    found[href] = {"title": title, "url": href, "score": sc}
                    continue
                except Exception:
                    pass
            _extract_results(txt, base, variants, found)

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


def _is_allowed_1080_quality(label: str) -> bool:
    low = label.lower()
    if any(x in low for x in ("2160p", "4k", "uhd", "8k")):
        return False
    m = re.search(r"(\d+(?:\.\d+)?)\s*(gb|mb)", low)
    if m:
        val = float(m.group(1))
        unit = m.group(2)
        if unit == "gb" and val > 4.0:
            return False
    return any(x in low for x in ("480p", "720p", "1080p", "hd", "hevc", "mb", "gb", "download"))


def _quality_sort_key(item: tuple[str, str]):
    label = (item[0] or "").lower()
    res_rank = 99
    if "480p" in label:
        res_rank = 1
    elif "720p" in label:
        res_rank = 2 if ("hevc" in label or "x265" in label) else 3
    elif "1080p" in label:
        res_rank = 4 if ("hevc" in label or "x265" in label) else 5

    size_mb = 999999.0
    m = re.search(r"(\d+(?:\.\d+)?)\s*(gb|mb)", label)
    if m:
        val = float(m.group(1))
        size_mb = val * 1024.0 if m.group(2) == "gb" else val
    return (res_rank, size_mb, label)


def scrape_card(post_url: str, fallback_title: str = "") -> dict:
    _cleanup()
    pkey = _key(post_url)
    URL_STORE[pkey] = post_url
    if pkey in POST_CACHE:
        return POST_CACHE[pkey]

    html, final_url = _fetch(post_url, "GET", timeout=10)
    html = html or ""
    soup = BeautifulSoup(html, "html.parser")

    h = soup.select_one("h1") or soup.title
    scraped_title = _clean_title(h.get_text(" ", strip=True) if h else "")
    title = _clean_title(fallback_title) if (fallback_title and scraped_title in ("Movie", "Title")) else (scraped_title or _clean_title(fallback_title))

    og = soup.select_one("meta[property='og:image']")
    img = soup.select_one("article img[src], .post-body img[src], .entry-content img[src], main img[src]")
    thumb_url = None
    if og and og.get("content"):
        thumb_url = urljoin(final_url, og["content"].strip())
    elif img and img.get("src"):
        thumb_url = urljoin(final_url, img["src"].strip())

    cropped = _crop_poster_bytes(thumb_url) if _is_http(thumb_url or "") else None

    protector_url = None
    for a in soup.select("a[href]"):
        label = " ".join(a.get_text(" ", strip=True).split())
        href = urljoin(final_url, (a.get("href") or "").strip())
        if not _is_http(href):
            continue
        low = (label + " " + href).lower()
        if any(k in low for k in ("linkmake", "download", "get link", "480p", "720p", "1080p")):
            if not _same_host(href) or "linkmake" in low or "download" in low:
                protector_url = href
                break

    data = {
        "ts": time.time(),
        "key": pkey,
        "url": final_url,
        "title": title,
        "cropped_thumb": cropped,
        "protector_url": protector_url or final_url,
    }
    POST_CACHE[pkey] = data
    return data


def scrape_qualities(protector_url: str) -> list[tuple[str, str]]:
    _cleanup()
    qkey = _key(protector_url)
    if qkey in QUAL_CACHE and QUAL_CACHE[qkey].get("items"):
        return QUAL_CACHE[qkey]["items"]

    html, final_url = _resolve_double_redirect(protector_url, max_hops=5)
    options = []
    seen = set()
    if html:
        soup = BeautifulSoup(html, "html.parser")
        for a in soup.select("a[href], button[data-href], button[onclick]"):
            label = " ".join(a.get_text(" ", strip=True).split())
            href = (a.get("href") or a.get("data-href") or "").strip()
            if not href and a.get("onclick"):
                m = re.search(r"https?://[^\s'\"]+", a.get("onclick"))
                href = m.group(0) if m else ""
            href = urljoin(final_url, href)
            if not _is_http(href) or href in seen or not label:
                continue
            low = label.lower()
            if any(k in low for k in ("login", "signup", "register", "home")):
                continue
            if _is_allowed_1080_quality(label):
                seen.add(href)
                options.append((label[:50], href))

    options.sort(key=_quality_sort_key)
    QUAL_CACHE[qkey] = {"ts": time.time(), "items": options[:10]}
    return QUAL_CACHE[qkey]["items"]


def _extract_tg_only(html: str, base_url: str) -> list[str]:
    found = []
    seen = set()
    soup = BeautifulSoup(html or "", "html.parser")
    blobs = [html or ""]

    for el in soup.select("a[href], button[data-href], button[data-url], [onclick], iframe[src]"):
        for attr in ("href", "data-href", "data-url", "onclick", "src"):
            val = el.get(attr)
            if val:
                blobs.append(urljoin(base_url, val))

    for blob in blobs:
        for m in TG_EXTRACT_RE.findall(blob):
            dom = m[0] or m[2]
            start = m[1] or m[3]
            if not dom or dom.lower() in ("share", "joinchat", "s"):
                continue
            deep = f"tg://resolve?domain={dom}&start={start}" if start else f"tg://resolve?domain={dom}"
            if deep not in seen:
                seen.add(deep)
                found.append(deep)
    return found


def _extract_cloud_code(url: str) -> str | None:
    if not url:
        return None
    parsed = urlparse(url)
    host = (parsed.netloc or "").lower()
    if MASK_BASE_HOST and host == MASK_BASE_HOST and parsed.path.startswith("/d/"):
        return None
    m = HOST_ID_PATH_RE.search(url)
    if m:
        return m.group(1)
    qs = parse_qs(parsed.query)
    for k in ("id", "file", "code", "token", "start"):
        vals = qs.get(k)
        if vals and re.fullmatch(r"[A-Za-z0-9_\-]{4,}", vals[0]):
            return vals[0]
    return None


def _quick_has_telegram_file(qual_url: str) -> bool:
    if not _is_http(qual_url):
        return False
    if _extract_tg_only(qual_url, qual_url):
        return True
    parsed = urlparse(qual_url)
    candidates = [qual_url]
    if "filesdl" in parsed.netloc.lower() and parsed.path:
        candidates.extend([
            f"https://new8.filesdl.top{parsed.path}",
            f"https://new6.filesdl.top{parsed.path}",
        ])
    for cand in candidates[:2]:
        html, landed = _resolve_double_redirect(cand, max_hops=3)
        if html and TG_SIGNAL_RE.search(html):
            return True
        if _extract_tg_only(html or "", landed) or _extract_cloud_code(landed):
            return True
    return False


def filter_telegram_ready_qualities(options: list[tuple[str, str]], max_check: int = 5) -> list[tuple[str, str]]:
    if not options:
        return []
    head = options[:max_check]
    tail = options[max_check:]

    verified = []
    with ThreadPoolExecutor(max_workers=4) as pool:
        fmap = {pool.submit(_quick_has_telegram_file, u): (lbl, u) for (lbl, u) in head}
        for fut in as_completed(fmap, timeout=5.0):
            lbl, u = fmap[fut]
            try:
                if fut.result():
                    verified.append((lbl, u))
            except Exception:
                pass

    if not verified:
        return options[:6]

    verified.sort(key=_quality_sort_key)
    seen_urls = {u for _, u in verified}
    for lbl, u in tail:
        if u not in seen_urls and len(verified) < 8:
            verified.append((lbl, u))
    return verified


def silent_cut_to_telegram(qual_url: str) -> list[str]:
    _cleanup()
    fkey = _key("tg|" + qual_url)
    if fkey in FINAL_CACHE and FINAL_CACHE[fkey].get("items"):
        return FINAL_CACHE[fkey]["items"]

    links = []
    seen = set()
    parsed = urlparse(qual_url)
    candidates = [qual_url]
    if "filesdl" in parsed.netloc.lower() and parsed.path:
        candidates.extend([
            f"https://new8.filesdl.top{parsed.path}",
            f"https://new6.filesdl.top{parsed.path}",
            f"https://new1.filesdl.in{parsed.path}",
        ])

    for attempt in range(2):
        for cand in candidates:
            html, landed = _resolve_double_redirect(cand, max_hops=6)
            if html:
                for u in _extract_tg_only(html, landed):
                    deep = to_tg_deep_link(u)
                    if deep not in seen:
                        seen.add(deep)
                        links.append(deep)
            if links:
                break
        if links:
            break
        time.sleep(0.2 * (attempt + 1))

    with_start = [u for u in links if "start=" in u]
    final_links = (with_start or links)[:1]

    if not final_links:
        code = _extract_cloud_code(qual_url) or _extract_cloud_code(parsed.path)
        if code and TG_FILE_BOT:
            final_links = [f"tg://resolve?domain={TG_FILE_BOT}&start={code}"]
        elif _is_http(qual_url):
            final_links = [qual_url]

    FINAL_CACHE[fkey] = {"ts": time.time(), "items": final_links}
    return final_links


# ================= LIVE WEBSITE WATCHER (ADMIN DM ONLY) =================
def _load_seen_urls() -> set[str]:
    loaded = set()
    if _MONGO_COL is not None:
        try:
            for doc in _MONGO_COL.find({}, {"_id": 1}):
                loaded.add(doc["_id"])
        except Exception:
            pass
    return loaded


def _save_seen_url(url: str):
    if _MONGO_COL is not None:
        try:
            _MONGO_COL.update_one({"_id": url}, {"$set": {"ts": time.time()}}, upsert=True)
        except Exception:
            pass


def _fetch_latest_uploads() -> list[dict]:
    found = []
    seen_local = set()

    def push(title: str, href: str):
        if not _is_http(href) or not _same_host(href) or _is_asset(href) or href in seen_local:
            return
        clean = _clean_title(title)
        if _is_junk(clean, href):
            return
        if not MEDIA_RE.search(clean) and not MEDIA_RE.search(href):
            return
        seen_local.add(href)
        found.append({"title": clean, "url": href})

    for feed_url in (
        f"{SITE_BASE}/feed/",
        f"{SITE_BASE}/feeds/posts/default?alt=rss",
        f"{SITE_BASE}/sitemap.xml",
        f"{SITE_BASE}/post-sitemap.xml",
    ):
        txt, _ = _fetch(feed_url, "GET", timeout=8)
        if not txt:
            continue
        _, entries = _parse_xml(txt)
        for ent in entries[:25]:
            push(ent["title"], ent["url"])
        if found:
            break

    home_html, _ = _fetch(SITE_BASE + "/", "GET", timeout=8)
    if home_html:
        soup = BeautifulSoup(home_html, "html.parser")
        for bad in soup.select("header, nav, footer, script, style, noscript, iframe"):
            bad.decompose()
        for a in soup.select("article a[href], h2 a[href], h3 a[href], .post a[href], .movie a[href]")[:30]:
            href = urljoin(SITE_BASE + "/", (a.get("href") or "").strip())
            push(a.get_text(" ", strip=True), href)

    return found[:25]


def _notify_admin_new_upload(item: dict):
    if not ADMIN_ID:
        return
    post = scrape_card(item["url"], fallback_title=item.get("title", ""))
    kb = InlineKeyboardMarkup(row_width=1)
    kb.add(InlineKeyboardButton("⬇️ Download", callback_data=f"qual|{post['key']}|0"))
    kb.add(InlineKeyboardButton("🔗 Open Post", url=post["url"]))
    caption = f"🆕 <b>New Upload Detected</b>\n🎬 <b>{post['title']}</b>"
    if post["cropped_thumb"]:
        try:
            bot.send_photo(ADMIN_ID, io.BytesIO(post["cropped_thumb"]), caption=caption, reply_markup=kb)
            return
        except Exception:
            pass
    try:
        bot.send_message(ADMIN_ID, caption, reply_markup=kb)
    except Exception:
        pass


def _run_watch_check(seed_only: bool = False) -> int:
    latest = _fetch_latest_uploads()
    new_items = []
    with WATCH_LOCK:
        if seed_only and not SEEN_URLS:
            for it in latest:
                SEEN_URLS.add(it["url"])
                _save_seen_url(it["url"])
            WATCH_STATS["last_check"] = time.time()
            WATCH_STATS["last_new"] = 0
            WATCH_STATS["runs"] += 1
            return 0
        for it in latest:
            if it["url"] not in SEEN_URLS:
                SEEN_URLS.add(it["url"])
                new_items.append(it)
        WATCH_STATS["last_check"] = time.time()
        WATCH_STATS["last_new"] = len(new_items)
        WATCH_STATS["runs"] += 1

    for it in reversed(new_items[:8]):
        _notify_admin_new_upload(it)
        _save_seen_url(it["url"])
        time.sleep(1.0)
    return len(new_items)


def _watch_loop():
    if not ADMIN_ID:
        return
    with WATCH_LOCK:
        SEEN_URLS.update(_load_seen_urls())
        first_run = len(SEEN_URLS) == 0
    try:
        _run_watch_check(seed_only=first_run)
    except Exception:
        pass

    while True:
        time.sleep(max(30, WATCH_INTERVAL))
        try:
            _run_watch_check(seed_only=False)
        except Exception:
            pass


def _start_upload_watcher():
    if not ADMIN_ID:
        return
    threading.Thread(target=_watch_loop, daemon=True).start()


def _send_search_with_timer(chat_id: int, query: str, edit_msg_id: int):
    done = threading.Event()
    result_box = {"items": []}

    def worker():
        result_box["items"] = live_search(query)
        done.set()

    threading.Thread(target=worker, daemon=True).start()

    sec = 1
    while not done.wait(timeout=1.0):
        try:
            bot.edit_message_text(f"🔎 Searching <b>{query}</b>... ({sec}s)", chat_id, edit_msg_id)
        except Exception:
            pass
        sec += 1
        if sec > 18:
            break

    items = result_box["items"]
    if not items:
        bot.edit_message_text(
            f"❌ No results found for <b>{query}</b>.\nTry checking the spelling or search another title.",
            chat_id,
            edit_msg_id,
        )
        return

    skey = _key(f"s|{query.lower()}|{time.time()}")
    SEARCH_CACHE[skey] = {"ts": time.time(), "query": query, "items": items}

    kb = InlineKeyboardMarkup(row_width=1)
    for i, it in enumerate(items):
        kb.add(InlineKeyboardButton(f"🎬 {it['title'][:55]}", callback_data=f"open|{skey}|{i}"))
    bot.edit_message_text(f"🎬 <b>Results for:</b> {query}", chat_id, edit_msg_id, reply_markup=kb)


def _send_card_for_item(chat_id: int, message_id: int, skey: str, idx: int):
    items = SEARCH_CACHE.get(skey, {}).get("items", [])
    if idx >= len(items):
        bot.send_message(chat_id, "⚠️ Session expired. Please search the title again.")
        return
    entry = items[idx]
    post = scrape_card(entry["url"], fallback_title=entry.get("title", ""))
    kb = InlineKeyboardMarkup(row_width=1)
    kb.add(InlineKeyboardButton("⬇️ Download", callback_data=f"qual|{post['key']}|{skey}"))
    kb.add(InlineKeyboardButton("⬅️ Back", callback_data=f"back|{skey}"))
    try:
        bot.delete_message(chat_id, message_id)
    except Exception:
        pass
    if post["cropped_thumb"]:
        try:
            bot.send_photo(chat_id, io.BytesIO(post["cropped_thumb"]), caption=f"🎬 <b>{post['title']}</b>", reply_markup=kb)
            return
        except Exception:
            pass
    bot.send_message(chat_id, f"🎬 <b>{post['title']}</b>", reply_markup=kb)


@bot.message_handler(commands=["start"])
def cmd_start(m):
    welcome = (
        "🎬 <b>Welcome to Movies Hub</b>\n"
        "━━━━━━━━━━━━━━━━━━━━━━\n"
        "Search any <b>Movie</b> or <b>Web Series</b> by sending its name.\n"
        "• Fast quality selection (up to 1080p)\n"
        "• Direct Telegram handoff\n\n"
        "👇 <i>Send a movie or web series title to get started.</i>"
    )
    bot.reply_to(m, welcome)


@bot.message_handler(commands=["reindex"])
def cmd_reindex(m):
    wait = bot.reply_to(m, "🔄 Syncing catalog...")
    items = build_archive_index(force=True)
    bot.edit_message_text(f"✅ Synced: <b>{len(items)}</b> titles.", wait.chat.id, wait.message_id)


@bot.message_handler(commands=["checkwatch"])
def cmd_checkwatch(m):
    if ADMIN_ID and m.from_user.id != ADMIN_ID:
        return
    bot.reply_to(
        m,
        f"Watcher: {'ON' if ADMIN_ID else 'OFF (ADMIN_ID missing)'}\n"
        f"Interval: {max(30, WATCH_INTERVAL)}s\n"
        f"Seen URLs: {len(SEEN_URLS)}\n"
        f"Runs: {WATCH_STATS['runs']} | Last new: {WATCH_STATS['last_new']}",
    )


@bot.message_handler(commands=["watchnow"])
def cmd_watchnow(m):
    if ADMIN_ID and m.from_user.id != ADMIN_ID:
        return
    wait = bot.reply_to(m, "Checking for new uploads...")
    cnt = _run_watch_check(seed_only=False)
    bot.edit_message_text(f"✅ New alerts sent to Admin: <b>{cnt}</b>", wait.chat.id, wait.message_id)


@bot.message_handler(func=lambda m: bool(m.text) and not m.text.startswith("/"))
def on_search(m):
    query = m.text.strip()
    if not _guard_force_sub(m.from_user.id, m.chat.id, f"q:{query}", reply_to_id=m.message_id):
        return
    wait = bot.reply_to(m, f"🔎 Searching <b>{query}</b>... (0s)")
    _send_search_with_timer(m.chat.id, query, wait.message_id)


@bot.callback_query_handler(func=lambda c: True)
def on_cb(c):
    data = c.data or ""
    if data == "retry_fsub":
        missing = _check_force_sub(c.from_user.id)
        if missing:
            bot.answer_callback_query(c.id, "Please join both channels first.", show_alert=True)
            return
        bot.answer_callback_query(c.id, "Verified!")
        try:
            bot.delete_message(c.message.chat.id, c.message.message_id)
        except Exception:
            pass
        pending = PENDING_ACTION.pop(c.from_user.id, None)
        if pending and pending.startswith("q:"):
            q = pending[2:]
            wait = bot.send_message(c.message.chat.id, f"🔎 Searching <b>{q}</b>... (0s)")
            _send_search_with_timer(c.message.chat.id, q, wait.message_id)
        elif pending and pending.startswith("open|"):
            _, skey, idx = pending.split("|")
            _send_card_for_item(c.message.chat.id, c.message.message_id, skey, int(idx))
        return

    parts = data.split("|")
    cmd = parts[0]

    if cmd == "open":
        _, skey, idx = parts
        if not _guard_force_sub(c.from_user.id, c.message.chat.id, f"open|{skey}|{idx}"):
            return
        _send_card_for_item(c.message.chat.id, c.message.message_id, skey, int(idx))

    elif cmd == "qual":
        _, pkey, skey = parts
        post = POST_CACHE.get(pkey) or (scrape_card(URL_STORE[pkey]) if pkey in URL_STORE else None)
        if not post:
            bot.answer_callback_query(c.id, "Please search again.")
            return
        options = scrape_qualities(post["protector_url"])
        options = filter_telegram_ready_qualities(options, max_check=5)
        qcache_id = _key(f"qlist|{pkey}")
        QUAL_CACHE[qcache_id] = {"ts": time.time(), "items": options, "title": post["title"]}

        kb = InlineKeyboardMarkup(row_width=1)
        for idx, (label, q_url) in enumerate(options):
            ukey = _remember_url(q_url)
            kb.add(InlineKeyboardButton(f"📦 {label}", callback_data=f"srv|{pkey}|{ukey}|{idx}"))
        if not options:
            kb.add(_download_now_button(post["protector_url"], pulse=True))
        kb.add(InlineKeyboardButton("⬅️ Back", callback_data=f"card|{pkey}|{skey}"))

        text = f"🎬 <b>{post['title']}</b>\nSelect Quality / Size:"
        if c.message.photo:
            bot.edit_message_caption(text, c.message.chat.id, c.message.message_id, reply_markup=kb)
        else:
            bot.edit_message_text(text, c.message.chat.id, c.message.message_id, reply_markup=kb)

    elif cmd == "srv":
        _, pkey, ukey, idx = parts
        post = POST_CACHE.get(pkey) or (scrape_card(URL_STORE[pkey]) if pkey in URL_STORE else None)
        q_url = URL_STORE.get(ukey)
        if not q_url and post:
            opts = scrape_qualities(post["protector_url"])
            i = int(idx)
            if i < len(opts):
                q_url = opts[i][1]
        if not q_url:
            bot.answer_callback_query(c.id, "Please refresh the link.")
            return

        title = post["title"] if post else "Movie"
        tg_links = silent_cut_to_telegram(q_url)

        kb = InlineKeyboardMarkup(row_width=1)
        for target in tg_links:
            kb.add(_download_now_button(target, pulse=True))
        kb.add(InlineKeyboardButton("⬅️ Back", callback_data=f"qual|{pkey}|0"))

        caption = f"🎬 <b>{title}</b>"
        if c.message.photo:
            bot.edit_message_caption(caption, c.message.chat.id, c.message.message_id, reply_markup=kb)
        else:
            bot.edit_message_text(caption, c.message.chat.id, c.message.message_id, reply_markup=kb)

    elif cmd == "card":
        _, pkey, _ = parts
        post = POST_CACHE.get(pkey) or (scrape_card(URL_STORE[pkey]) if pkey in URL_STORE else None)
        if not post:
            bot.answer_callback_query(c.id, "Please search again.")
            return
        kb = InlineKeyboardMarkup(row_width=1)
        kb.add(InlineKeyboardButton("⬇️ Download", callback_data=f"qual|{pkey}|0"))
        if c.message.photo:
            bot.edit_message_caption(f"🎬 <b>{post['title']}</b>", c.message.chat.id, c.message.message_id, reply_markup=kb)
        else:
            bot.edit_message_text(f"🎬 <b>{post['title']}</b>", c.message.chat.id, c.message.message_id, reply_markup=kb)

    elif cmd == "back":
        _, skey = parts
        sdata = SEARCH_CACHE.get(skey)
        if not sdata:
            bot.answer_callback_query(c.id, "Please search again.")
            return
        kb = InlineKeyboardMarkup(row_width=1)
        for i, it in enumerate(sdata["items"]):
            kb.add(InlineKeyboardButton(f"🎬 {it['title'][:55]}", callback_data=f"open|{skey}|{i}"))
        try:
            bot.delete_message(c.message.chat.id, c.message.message_id)
        except Exception:
            pass
        bot.send_message(c.message.chat.id, f"🎬 <b>Results for:</b> {sdata['query']}", reply_markup=kb)


app = Flask(__name__)


@app.get("/")
def health():
    return "ok", 200


def run_bot():
    bot.infinity_polling(skip_pending=True, timeout=20, long_polling_timeout=20)


if __name__ == "__main__":
    _start_background_index()
    _start_upload_watcher()
    threading.Thread(target=run_bot, daemon=True).start()
    app.run(host="0.0.0.0", port=PORT)
