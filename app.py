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

CLOUD_TG_RE = re.compile(
    r"(?:https?://(?:t\.me|telegram\.me|telegram\.dog)/([A-Za-z0-9_]+)(?:\?[^\s'\"<>]*start=([A-Za-z0-9_\-]+))?|"
    r"tg://resolve\?[^\s'\"<>]*domain=([A-Za-z0-9_]+)(?:&amp;|&)?(?:start=([A-Za-z0-9_\-]+))?)",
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
    msg = "Aage badhne se pehle dono channels join karo."
    kb = _force_sub_markup(missing, retry_data="retry_fsub")
    if reply_to_id:
        bot.send_message(chat_id, msg, reply_to_message_id=reply_to_id, reply_markup=kb)
    else:
        bot.send_message(chat_id, msg, reply_markup=kb)
    return False


def to_tg_deep_link(url: str) -> str:
    if not url:
        return url
    if url.startswith("tg://"):
        return url

    m = CLOUD_TG_RE.search(url)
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
            # filesdl cloud/redirector pages often keep an explicit continue/get-link anchor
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
        if unit == "gb" and val > 4.5:
            return False
    return any(x in low for x in ("480p", "720p", "1080p", "hd", "hevc", "mb", "gb", "download"))


def scrape_card(post_url: str) -> dict:
    _cleanup()
    pkey = _key(post_url)
    URL_STORE[pkey] = post_url
    if pkey in POST_CACHE:
        return POST_CACHE[pkey]

    html, final_url = _fetch(post_url, "GET", timeout=10)
    html = html or ""
    soup = BeautifulSoup(html, "html.parser")

    h = soup.select_one("h1") or soup.title
    title = _clean_title(h.get_text(" ", strip=True) if h else post_url.rstrip("/").split("/")[-1].replace("-", " "))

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

    html, final_url = _resolve_double_redirect(protector_url, max_hops=4)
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

    QUAL_CACHE[qkey] = {"ts": time.time(), "items": options[:10]}
    return QUAL_CACHE[qkey]["items"]


def _extract_tg_resolve_from_html(html: str, base_url: str) -> list[str]:
    out = []
    seen = set()
    soup = BeautifulSoup(html or "", "html.parser")

    raw_blobs = [html or ""]
    for el in soup.select("a[href], button[data-href], button[data-url], [onclick], iframe[src]"):
        for attr in ("href", "data-href", "data-url", "onclick", "src"):
            val = el.get(attr)
            if val:
                raw_blobs.append(urljoin(base_url, val))

    for blob in raw_blobs:
        for m in CLOUD_TG_RE.findall(blob):
            dom = m[0] or m[2]
            start = m[1] or m[3]
            if not dom or dom.lower() in ("share", "joinchat", "s"):
                continue
            deep = f"tg://resolve?domain={dom}&start={start}" if start else f"tg://resolve?domain={dom}"
            if deep not in seen:
                seen.add(deep)
                out.append(deep)
    return out


def _resolve_cloud_to_telegram(qual_url: str, force_fresh: bool = False) -> tuple[list[str], str]:
    collected = []
    seen = set()
    best_url = qual_url
    tries = 4 if force_fresh else 2

    for _ in range(tries):
        html, landed = _resolve_double_redirect(qual_url, max_hops=7)
        if landed:
            best_url = landed
        if html:
            for link in _extract_tg_resolve_from_html(html, landed):
                if link not in seen:
                    seen.add(link)
                    collected.append(link)
            if collected:
                break

        parsed = urlparse(landed or qual_url)
        if "filesdl" in parsed.netloc.lower() and parsed.path:
            for host in ("new6.filesdl.top", "new1.filesdl.in"):
                alt_url = f"https://{host}{parsed.path}"
                h2, l2 = _resolve_double_redirect(alt_url, max_hops=5)
                if h2:
                    best_url = l2
                    for link in _extract_tg_resolve_from_html(h2, l2):
                        if link not in seen:
                            seen.add(link)
                            collected.append(link)
                    if collected:
                        break
            if collected:
                break

    with_start = [u for u in collected if "start=" in u]
    if with_start:
        return with_start[:2], best_url
    return collected[:2], best_url


def scrape_final_telegram_links(qual_url: str, force_fresh: bool = False) -> tuple[list[str], str]:
    _cleanup()
    fkey = _key("tg|" + qual_url)
    if not force_fresh and fkey in FINAL_CACHE and FINAL_CACHE[fkey].get("items"):
        return FINAL_CACHE[fkey]["items"], FINAL_CACHE[fkey].get("resolved_url", qual_url)

    targets, resolved_url = _resolve_cloud_to_telegram(qual_url, force_fresh=force_fresh)
    if targets:
        FINAL_CACHE[fkey] = {"ts": time.time(), "items": targets, "resolved_url": resolved_url}
    return targets, resolved_url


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
            bot.edit_message_text(f"Searching <b>{query}</b>... ({sec}s)", chat_id, edit_msg_id)
        except Exception:
            pass
        sec += 1
        if sec > 18:
            break

    items = result_box["items"]
    if not items:
        bot.edit_message_text("Kuch nahi mila.", chat_id, edit_msg_id)
        return

    skey = _key(f"s|{query.lower()}|{time.time()}")
    SEARCH_CACHE[skey] = {"ts": time.time(), "query": query, "items": items}

    kb = InlineKeyboardMarkup(row_width=1)
    for i, it in enumerate(items):
        kb.add(InlineKeyboardButton(f"🎬 {it['title'][:55]}", callback_data=f"open|{skey}|{i}"))
    bot.edit_message_text(f"<b>{query}</b>", chat_id, edit_msg_id, reply_markup=kb)


def _send_card_for_item(chat_id: int, message_id: int, skey: str, idx: int):
    items = SEARCH_CACHE.get(skey, {}).get("items", [])
    if idx >= len(items):
        bot.send_message(chat_id, "Dobara search karo.")
        return
    post = scrape_card(items[idx]["url"])
    kb = InlineKeyboardMarkup(row_width=1)
    kb.add(InlineKeyboardButton("⬇️ Download", callback_data=f"qual|{post['key']}|{skey}"))
    kb.add(InlineKeyboardButton("⬅️ Back", callback_data=f"back|{skey}"))
    try:
        bot.delete_message(chat_id, message_id)
    except Exception:
        pass
    if post["cropped_thumb"]:
        try:
            bot.send_photo(chat_id, io.BytesIO(post["cropped_thumb"]), caption=f"<b>{post['title']}</b>", reply_markup=kb)
            return
        except Exception:
            pass
    bot.send_message(chat_id, f"<b>{post['title']}</b>", reply_markup=kb)


def _render_srv_view(c, pkey: str, ukey: str, idx: int, force_fresh: bool = False):
    post = POST_CACHE.get(pkey) or (scrape_card(URL_STORE[pkey]) if pkey in URL_STORE else None)
    q_url = URL_STORE.get(ukey)
    if not q_url and post:
        opts = scrape_qualities(post["protector_url"])
        i = int(idx)
        if i < len(opts):
            q_url = opts[i][1]
    if not q_url:
        bot.answer_callback_query(c.id, "Link refresh karo.")
        return

    title = post["title"] if post else "Movie"
    tg_links, _ = scrape_final_telegram_links(q_url, force_fresh=force_fresh)

    kb = InlineKeyboardMarkup(row_width=1)
    if tg_links:
        for target in tg_links:
            kb.add(InlineKeyboardButton("⬇️ Download Now", url=target))
    else:
        kb.add(InlineKeyboardButton("🔄 Resolve Telegram Link", callback_data=f"srvr|{pkey}|{ukey}|{idx}"))
    kb.add(InlineKeyboardButton("⬅️ Back", callback_data=f"qual|{pkey}|0"))

    caption = f"<b>{title}</b>\nTelegram File:" if tg_links else f"<b>{title}</b>\nRedirect cut karo, retry dabao."
    if c.message.photo:
        bot.edit_message_caption(caption, c.message.chat.id, c.message.message_id, reply_markup=kb)
    else:
        bot.edit_message_text(caption, c.message.chat.id, c.message.message_id, reply_markup=kb)


@bot.message_handler(commands=["start"])
def cmd_start(m):
    bot.reply_to(m, "Naam bhejo.")


@bot.message_handler(commands=["reindex"])
def cmd_reindex(m):
    wait = bot.reply_to(m, "Syncing...")
    items = build_archive_index(force=True)
    bot.edit_message_text(f"Done: {len(items)}", wait.chat.id, wait.message_id)


@bot.message_handler(func=lambda m: bool(m.text) and not m.text.startswith("/"))
def on_search(m):
    query = m.text.strip()
    if not _guard_force_sub(m.from_user.id, m.chat.id, f"q:{query}", reply_to_id=m.message_id):
        return
    wait = bot.reply_to(m, f"Searching <b>{query}</b>... (0s)")
    _send_search_with_timer(m.chat.id, query, wait.message_id)


@bot.callback_query_handler(func=lambda c: True)
def on_cb(c):
    data = c.data or ""
    if data == "retry_fsub":
        missing = _check_force_sub(c.from_user.id)
        if missing:
            bot.answer_callback_query(c.id, "Pehle dono channels join karo.", show_alert=True)
            return
        bot.answer_callback_query(c.id, "Verified!")
        try:
            bot.delete_message(c.message.chat.id, c.message.message_id)
        except Exception:
            pass
        pending = PENDING_ACTION.pop(c.from_user.id, None)
        if pending and pending.startswith("q:"):
            q = pending[2:]
            wait = bot.send_message(c.message.chat.id, f"Searching <b>{q}</b>... (0s)")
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
            bot.answer_callback_query(c.id, "Dobara search karo.")
            return
        options = scrape_qualities(post["protector_url"])
        qcache_id = _key(f"qlist|{pkey}")
        QUAL_CACHE[qcache_id] = {"ts": time.time(), "items": options, "title": post["title"]}

        kb = InlineKeyboardMarkup(row_width=1)
        for idx, (label, q_url) in enumerate(options):
            ukey = _remember_url(q_url)
            kb.add(InlineKeyboardButton(f"📦 {label}", callback_data=f"srv|{pkey}|{ukey}|{idx}"))
        if not options:
            kb.add(InlineKeyboardButton("⬇️ Download Now", url=post["protector_url"]))
        kb.add(InlineKeyboardButton("⬅️ Back", callback_data=f"card|{pkey}|{skey}"))

        if c.message.photo:
            bot.edit_message_caption(f"<b>{post['title']}</b>\nQuality / Size:", c.message.chat.id, c.message.message_id, reply_markup=kb)
        else:
            bot.edit_message_text(f"<b>{post['title']}</b>\nQuality / Size:", c.message.chat.id, c.message.message_id, reply_markup=kb)

    elif cmd == "srv":
        _, pkey, ukey, idx = parts
        _render_srv_view(c, pkey, ukey, int(idx), force_fresh=False)

    elif cmd == "srvr":
        _, pkey, ukey, idx = parts
        bot.answer_callback_query(c.id, "Redirect cut ho raha hai...")
        _render_srv_view(c, pkey, ukey, int(idx), force_fresh=True)

    elif cmd == "card":
        _, pkey, _ = parts
        post = POST_CACHE.get(pkey) or (scrape_card(URL_STORE[pkey]) if pkey in URL_STORE else None)
        if not post:
            bot.answer_callback_query(c.id, "Dobara search karo.")
            return
        kb = InlineKeyboardMarkup(row_width=1)
        kb.add(InlineKeyboardButton("⬇️ Download", callback_data=f"qual|{pkey}|0"))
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
