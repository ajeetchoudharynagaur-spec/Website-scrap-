import os
import re
import sys
import json
import sqlite3
import time
import threading
import tempfile
import shutil
import secrets
import hashlib
import xml.etree.ElementTree as ET
from concurrent.futures import ThreadPoolExecutor, as_completed
from difflib import SequenceMatcher
from urllib.parse import urljoin, quote_plus, urlparse, parse_qs

import requests
from bs4 import BeautifulSoup
from flask import Flask, jsonify, request
import telebot
from telebot.types import InlineKeyboardMarkup, InlineKeyboardButton

BOT_TOKEN = os.getenv("BOT_TOKEN", "").strip()
SITE_BASE = os.getenv("SITE_BASE", "https://filmyfly.ml").strip().rstrip("/")
PORT = int(os.getenv("PORT", "10000"))
# Catalog limits: set MAX_PAGES=0 and INDEX_LIMIT=0 for no artificial cap.
# Crawling still ends when the site's discoverable, unique page queue is exhausted.
def _read_nonnegative_limit(name: str, default: int = 0) -> int:
    try:
        value = int(os.getenv(name, str(default)))
        return max(0, value)
    except (TypeError, ValueError):
        return default

MAX_PAGES = _read_nonnegative_limit("MAX_PAGES", 0)
INDEX_LIMIT = _read_nonnegative_limit("INDEX_LIMIT", 0)

def _limit_items(items):
    return items if INDEX_LIMIT == 0 else items[:INDEX_LIMIT]
INDEX_FILE = os.getenv("INDEX_FILE", "./data/filmyfly_catalog_index.json").strip()
INDEX_DB = os.getenv("INDEX_DB", "./data/filmyfly_catalog.sqlite3").strip()
SYNC_INTERVAL = max(60, int(os.getenv("SYNC_INTERVAL", "600")))
DETAIL_WORKERS = max(1, min(int(os.getenv("DETAIL_WORKERS", "6")), 16))
ADMIN_ID_RAW = os.getenv("ADMIN_ID", "").strip()
ADMIN_ID = int(ADMIN_ID_RAW) if ADMIN_ID_RAW.isdigit() else None
ADMIN_API_KEY = os.getenv("ADMIN_API_KEY", "").strip()

# Search-bot verification destinations. Add any number of URLs in Render's
# TARGET_WEBSITE variable, separated by commas, semicolons or new lines.
# One destination is selected randomly for each new verification attempt.
TARGET_WEBSITE_RAW = os.getenv("TARGET_WEBSITE", "").strip()
TARGET_WEBSITES = [u.strip().rstrip("/") for u in re.split(r"[\s,;]+", TARGET_WEBSITE_RAW) if u.strip()]
# Backward compatibility with earlier deployments.
if not TARGET_WEBSITES:
    legacy = os.getenv("VERIFY_DESTINATIONS", "").strip() or os.getenv("VERIFY_PAGE_URL", "").strip()
    TARGET_WEBSITES = [u.strip().rstrip("/") for u in re.split(r"[\s,;]+", legacy) if u.strip()]
SEARCH_BOT_USERNAME = os.getenv("SEARCH_BOT_USERNAME", "moviesfind2_bot").strip().lstrip("@")
VERIFY_TTL = 2 * 60 * 60
VERIFY_TOKEN_TTL = 30 * 60

# Google Drive backup uses the OAuth refresh token. The short-lived access token
# is generated automatically and is never stored in source code.
GDRIVE_CLIENT_ID = os.getenv("GDRIVE_CLIENT_ID", "").strip()
GDRIVE_CLIENT_SECRET = os.getenv("GDRIVE_CLIENT_SECRET", "").strip()
GDRIVE_REFRESH_TOKEN = os.getenv("GDRIVE_REFRESH_TOKEN", "").strip()
GDRIVE_BACKUP_FILE_ID = os.getenv("GDRIVE_BACKUP_FILE_ID", "").strip()
GDRIVE_BACKUP_NAME = os.getenv("GDRIVE_BACKUP_NAME", "FilmyFly_Catalog_Backup.sqlite3").strip()
DRIVE_LOCK = threading.Lock()
DRIVE_STATE = {"enabled": bool(GDRIVE_CLIENT_ID and GDRIVE_CLIENT_SECRET and GDRIVE_REFRESH_TOKEN), "last_backup": 0.0, "last_restore": 0.0, "last_error": "", "file_id": GDRIVE_BACKUP_FILE_ID}

FORCE_CH_1 = os.getenv("FORCE_CH_1", "@NewHindiMovies_WebSeries26").strip()
FORCE_CH_2 = os.getenv("FORCE_CH_2", "@backup_channel26").strip()
FORCE_CHANNELS = [c for c in (FORCE_CH_1, FORCE_CH_2) if c]

TG_FILE_BOT = os.getenv("TG_FILE_BOT", "filesdlb_bot").strip().lstrip("@")
MASK_BASE_HOST = urlparse(os.getenv("MASK_BASE_URL", "").strip()).netloc.lower()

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
INDEX_TTL = SYNC_INTERVAL
SEARCH_CACHE = {}
POST_CACHE = {}
QUAL_CACHE = {}
FINAL_CACHE = {}
URL_STORE = {}
PENDING_ACTION = {}
ARCHIVE_INDEX = {"ts": 0.0, "items": [], "building": False, "pages": 0, "last_error": "", "last_sync": 0.0, "new_items": 0, "details_scanned": 0}
INDEX_LOCK = threading.Lock()
BOT_THREAD_LOCK = threading.Lock()
BOT_THREAD_STARTED = False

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


def _is_tutorial_or_help_link(label: str, url: str) -> bool:
    """Reject help/tutorial pages accidentally exposed beside real download links."""
    text = (str(label or "") + " " + str(url or "")).lower()
    text = re.sub(r"[\s_]+", "-", text)
    markers = (
        "how-to-download", "how-to", "download-guide", "download-tutorial",
        "tutorial", "instruction", "guide", "help-page", "how-to-watch",
        "how-to-open", "download-process", "download-method",
    )
    return any(marker in text for marker in markers)


def _is_junk(title: str, url: str) -> bool:
    low_t = " ".join(_norm(title).split())
    low_u = urlparse(url).path.lower()
    if len(low_t) < 3:
        return True
    if _is_tutorial_or_help_link(title, url):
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


def _canonical_site_url(url: str) -> str:
    """Normalize same-site URLs so tracking params/fragments do not duplicate entries."""
    try:
        p = urlparse(url)
        if p.scheme not in ("http", "https") or not p.netloc:
            return ""
        # Preserve functional pagination/search parameters; discard common trackers.
        query_parts = []
        for part in p.query.split("&"):
            if not part:
                continue
            key = part.split("=", 1)[0].lower()
            if key.startswith("utm_") or key in ("utm", "fbclid", "gclid", "ref"):
                continue
            query_parts.append(part)
        query = "&".join(query_parts)
        path = re.sub(r"/{2,}", "/", p.path or "/")
        return p._replace(scheme="https", netloc=p.netloc.lower(), path=path,
                          query=query, fragment="").geturl().rstrip("/") or (SITE_BASE + "/")
    except Exception:
        return ""


def _is_catalog_post_url(url: str) -> bool:
    """FilmyFly public post permalink pattern; exclude category/archive/navigation URLs."""
    try:
        p = urlparse(url)
        path = p.path.lower()
        if not _same_host(url) or _is_asset(url):
            return False
        if any(x in path for x in (
            "/category/", "/tag/", "/page/", "/privacy", "/dmca", "/contact",
            "/about", "/terms", "/movie-request", "/search"
        )):
            return False
        return ("/movie/" in path and path.endswith(".html")) or path.endswith(".html")
    except Exception:
        return False


def _drive_credentials_ready() -> bool:
    return bool(GDRIVE_CLIENT_ID and GDRIVE_CLIENT_SECRET and GDRIVE_REFRESH_TOKEN)


def _drive_access_token() -> str:
    """Exchange the long-lived refresh token for a short-lived access token."""
    if not _drive_credentials_ready():
        raise RuntimeError("Google Drive OAuth credentials are not configured")
    response = requests.post(
        "https://oauth2.googleapis.com/token",
        data={
            "client_id": GDRIVE_CLIENT_ID,
            "client_secret": GDRIVE_CLIENT_SECRET,
            "refresh_token": GDRIVE_REFRESH_TOKEN,
            "grant_type": "refresh_token",
        },
        timeout=25,
    )
    if response.status_code != 200:
        raise RuntimeError(f"Google OAuth refresh failed ({response.status_code}): {response.text[:250]}")
    payload = response.json()
    token = payload.get("access_token")
    if not token:
        raise RuntimeError("Google OAuth response did not contain access_token")
    return token


def _drive_find_or_create_backup_file(token: str) -> str:
    """Find the app-owned backup file, or create it in the Drive root."""
    if DRIVE_STATE.get("file_id"):
        return DRIVE_STATE["file_id"]
    headers = {"Authorization": f"Bearer {token}"}
    query = "name = '%s' and mimeType = 'application/x-sqlite3' and trashed = false" % GDRIVE_BACKUP_NAME.replace("'", "\\'")
    response = requests.get(
        "https://www.googleapis.com/drive/v3/files",
        headers=headers,
        params={"q": query, "spaces": "drive", "pageSize": 10, "fields": "files(id,name,modifiedTime)"},
        timeout=25,
    )
    if response.status_code == 200:
        files = response.json().get("files", [])
        if files:
            DRIVE_STATE["file_id"] = files[0]["id"]
            return DRIVE_STATE["file_id"]
    elif response.status_code not in (403, 404):
        raise RuntimeError(f"Google Drive file lookup failed ({response.status_code}): {response.text[:250]}")

    response = requests.post(
        "https://www.googleapis.com/drive/v3/files",
        headers={**headers, "Content-Type": "application/json"},
        json={"name": GDRIVE_BACKUP_NAME, "mimeType": "application/x-sqlite3"},
        params={"fields": "id,name"},
        timeout=25,
    )
    if response.status_code not in (200, 201):
        raise RuntimeError(f"Google Drive backup file creation failed ({response.status_code}): {response.text[:250]}")
    file_id = response.json().get("id")
    if not file_id:
        raise RuntimeError("Google Drive did not return a backup file ID")
    DRIVE_STATE["file_id"] = file_id
    print(f"Google Drive backup target created: {GDRIVE_BACKUP_NAME}", flush=True)
    return file_id


def _sqlite_snapshot(source_path: str) -> str:
    """Create a transaction-safe SQLite snapshot without copying a live WAL file."""
    if not os.path.isfile(source_path):
        raise RuntimeError("SQLite catalog file does not exist yet")
    fd, snapshot_path = tempfile.mkstemp(prefix="filmyfly-backup-", suffix=".sqlite3")
    os.close(fd)
    src = sqlite3.connect(source_path, timeout=30)
    dst = sqlite3.connect(snapshot_path, timeout=30)
    try:
        src.backup(dst)
        result = dst.execute("PRAGMA integrity_check").fetchone()
        if not result or result[0] != "ok":
            raise RuntimeError("SQLite snapshot integrity check failed")
    finally:
        dst.close()
        src.close()
    return snapshot_path


def google_drive_backup() -> bool:
    """Upload a consistent SQLite snapshot to the app's Google Drive file."""
    if not _drive_credentials_ready():
        return False
    with DRIVE_LOCK:
        snapshot_path = None
        try:
            # Never overwrite a potentially valuable Drive backup with an empty
            # local catalog (for example after a failed restore/redeploy).
            if os.path.isfile(INDEX_DB):
                guard = sqlite3.connect(INDEX_DB, timeout=10)
                try:
                    row = guard.execute("SELECT COUNT(*) FROM catalog").fetchone()
                    if not row or int(row[0]) <= 0:
                        raise RuntimeError("Refusing to upload an empty local catalog over the Drive backup")
                finally:
                    guard.close()
            snapshot_path = _sqlite_snapshot(INDEX_DB)
            token = _drive_access_token()
            file_id = _drive_find_or_create_backup_file(token)
            with open(snapshot_path, "rb") as fh:
                response = requests.patch(
                    f"https://www.googleapis.com/upload/drive/v3/files/{file_id}",
                    headers={"Authorization": f"Bearer {token}", "Content-Type": "application/x-sqlite3"},
                    params={"uploadType": "media", "fields": "id,name,size,modifiedTime"},
                    data=fh,
                    timeout=180,
                )
            if response.status_code not in (200, 201):
                raise RuntimeError(f"Google Drive upload failed ({response.status_code}): {response.text[:300]}")
            DRIVE_STATE["last_backup"] = time.time()
            DRIVE_STATE["last_error"] = ""
            print(f"Google Drive backup complete: {os.path.getsize(snapshot_path)} bytes", flush=True)
            return True
        except Exception as exc:
            DRIVE_STATE["last_error"] = str(exc)[:300]
            print(f"Google Drive backup error: {exc}", flush=True)
            return False
        finally:
            if snapshot_path:
                try:
                    os.remove(snapshot_path)
                except OSError:
                    pass


def google_drive_restore(force: bool = False) -> bool:
    """Restore the Drive catalog only when local storage is absent/invalid, unless forced."""
    if not _drive_credentials_ready():
        return False
    with DRIVE_LOCK:
        temp_path = None
        try:
            if not force and os.path.isfile(INDEX_DB) and os.path.getsize(INDEX_DB) > 0:
                try:
                    check = sqlite3.connect(INDEX_DB, timeout=10)
                    ok = check.execute("PRAGMA integrity_check").fetchone()[0] == "ok"
                    has_catalog = check.execute("SELECT 1 FROM sqlite_master WHERE type='table' AND name='catalog'").fetchone()
                    catalog_count = check.execute("SELECT COUNT(*) FROM catalog").fetchone()[0] if has_catalog else 0
                    check.close()
                    # A structurally valid but empty DB is not considered a good
                    # local restore when Drive may contain the older full catalog.
                    if ok and has_catalog and int(catalog_count) > 0:
                        return False
                except Exception:
                    pass
            token = _drive_access_token()
            file_id = _drive_find_or_create_backup_file(token)
            response = requests.get(
                f"https://www.googleapis.com/drive/v3/files/{file_id}",
                headers={"Authorization": f"Bearer {token}"},
                params={"alt": "media"},
                timeout=180,
            )
            if response.status_code == 404:
                DRIVE_STATE["last_error"] = "No Drive backup file exists yet; first successful scan will create it."
                return False
            if response.status_code != 200:
                raise RuntimeError(f"Google Drive download failed ({response.status_code}): {response.text[:250]}")
            if not response.content:
                DRIVE_STATE["last_error"] = "Google Drive backup file is currently empty; first scan will upload the catalog."
                return False
            fd, temp_path = tempfile.mkstemp(prefix="filmyfly-restore-", suffix=".sqlite3")
            with os.fdopen(fd, "wb") as fh:
                fh.write(response.content)
            check = sqlite3.connect(temp_path, timeout=10)
            integrity = check.execute("PRAGMA integrity_check").fetchone()
            has_table = check.execute("SELECT 1 FROM sqlite_master WHERE type='table' AND name='catalog'").fetchone()
            check.close()
            if not integrity or integrity[0] != "ok" or not has_table:
                raise RuntimeError("Downloaded Drive backup is not a valid FilmyFly catalog database")
            # /tmp and ./data may be different filesystems on Render. Copy the
            # validated download into the database directory first, then perform
            # the final atomic replace on the same filesystem.
            db_dir = os.path.abspath(os.path.dirname(INDEX_DB) or ".")
            os.makedirs(db_dir, exist_ok=True)
            staged_fd, staged_path = tempfile.mkstemp(prefix=".filmyfly-restore-", suffix=".sqlite3", dir=db_dir)
            os.close(staged_fd)
            try:
                shutil.copy2(temp_path, staged_path)
                with open(staged_path, "rb") as staged_file:
                    os.fsync(staged_file.fileno())
                if os.path.exists(INDEX_DB):
                    backup_path = INDEX_DB + ".before_restore"
                    try:
                        shutil.copy2(INDEX_DB, backup_path)
                    except OSError as backup_exc:
                        print(f"Could not preserve pre-restore DB copy: {backup_exc}", flush=True)
                os.replace(staged_path, INDEX_DB)
                staged_path = None
            finally:
                if staged_path and os.path.exists(staged_path):
                    try:
                        os.remove(staged_path)
                    except OSError:
                        pass
            temp_path = None
            DRIVE_STATE["last_restore"] = time.time()
            DRIVE_STATE["last_error"] = ""
            print("Google Drive catalog restore completed and integrity-checked", flush=True)
            return True
        except Exception as exc:
            DRIVE_STATE["last_error"] = str(exc)[:300]
            print(f"Google Drive restore error: {exc}", flush=True)
            return False
        finally:
            if temp_path and os.path.exists(temp_path):
                try:
                    os.remove(temp_path)
                except OSError:
                    pass


def _start_drive_backup():
    if _drive_credentials_ready():
        threading.Thread(target=google_drive_backup, name="google-drive-backup", daemon=True).start()


def _db_connect():
    """Open the local SQLite catalog. Put INDEX_DB on a persistent Render disk."""
    if not INDEX_DB:
        return None
    os.makedirs(os.path.dirname(INDEX_DB) or ".", exist_ok=True)
    conn = sqlite3.connect(INDEX_DB, timeout=30)
    conn.execute("PRAGMA journal_mode=WAL")
    conn.execute("PRAGMA synchronous=NORMAL")
    conn.execute("""CREATE TABLE IF NOT EXISTS catalog (
        url TEXT PRIMARY KEY, title TEXT NOT NULL, files_json TEXT NOT NULL DEFAULT '[]',
        scanned_at REAL NOT NULL DEFAULT 0, updated_at REAL NOT NULL
    )""")
    conn.execute("CREATE INDEX IF NOT EXISTS idx_catalog_title ON catalog(title)")
    # Additive tables: existing catalog and download data are not changed.
    conn.execute("""CREATE TABLE IF NOT EXISTS search_verification (
        user_id INTEGER PRIMARY KEY, verified_until REAL NOT NULL DEFAULT 0
    )""")
    conn.execute("""CREATE TABLE IF NOT EXISTS verification_tokens (
        token_hash TEXT PRIMARY KEY, user_id INTEGER NOT NULL, query TEXT NOT NULL,
        created_at REAL NOT NULL, expires_at REAL NOT NULL, consumed INTEGER NOT NULL DEFAULT 0
    )""")
    # Server-tracked funnel stages. These columns are added without deleting old data.
    token_columns = {row[1] for row in conn.execute("PRAGMA table_info(verification_tokens)").fetchall()}
    if "step1_started_at" not in token_columns:
        conn.execute("ALTER TABLE verification_tokens ADD COLUMN step1_started_at REAL")
    if "step1_completed_at" not in token_columns:
        conn.execute("ALTER TABLE verification_tokens ADD COLUMN step1_completed_at REAL")
    if "completed_at" not in token_columns:
        conn.execute("ALTER TABLE verification_tokens ADD COLUMN completed_at REAL")
    conn.execute("CREATE INDEX IF NOT EXISTS idx_verification_tokens_expiry ON verification_tokens(expires_at)")
    conn.execute("CREATE INDEX IF NOT EXISTS idx_search_verification_expiry ON search_verification(verified_until)")
    conn.execute("""CREATE TABLE IF NOT EXISTS verification_route_state (
        id INTEGER PRIMARY KEY CHECK(id=1), last_index INTEGER NOT NULL DEFAULT -1
    )""")
    conn.execute("INSERT OR IGNORE INTO verification_route_state(id,last_index) VALUES(1,-1)")
    conn.execute("""CREATE TABLE IF NOT EXISTS upload_alerts (
        url TEXT PRIMARY KEY, title TEXT NOT NULL, alerted_at REAL NOT NULL
    )""")
    conn.commit()
    return conn



def _token_hash(token: str) -> str:
    return hashlib.sha256(token.encode("utf-8")).hexdigest()


def _cleanup_verification_storage(now: float | None = None) -> tuple[int, int]:
    """Delete expired verification sessions and expired/used one-time tokens."""
    now = time.time() if now is None else float(now)
    conn = _db_connect()
    try:
        conn.execute("BEGIN IMMEDIATE")
        expired_users = conn.execute(
            "DELETE FROM search_verification WHERE verified_until <= ?", (now,)
        ).rowcount
        old_tokens = conn.execute(
            "DELETE FROM verification_tokens WHERE expires_at <= ? OR consumed=1", (now,)
        ).rowcount
        conn.commit()
        return max(0, expired_users), max(0, old_tokens)
    except Exception:
        conn.rollback()
        raise
    finally:
        conn.close()


def _verification_stage(token: str, stage: str):
    """Advance a token through server-timed stages; final Telegram deep-link is rejected until complete."""
    if not token or len(token) > 80 or stage not in ("begin", "step1", "complete"):
        return False, "invalid_token"
    now = time.time()
    conn = _db_connect()
    try:
        conn.execute("BEGIN IMMEDIATE")
        row = conn.execute(
            "SELECT expires_at, consumed, step1_started_at, step1_completed_at, completed_at "
            "FROM verification_tokens WHERE token_hash=?",
            (_token_hash(token),)
        ).fetchone()
        if not row or row[1] or float(row[0]) <= now:
            conn.rollback()
            return False, "expired_or_invalid"
        expires_at, consumed, started_at, step1_at, completed_at = row
        if stage == "begin":
            if started_at is None:
                conn.execute(
                    "UPDATE verification_tokens SET step1_started_at=? WHERE token_hash=?",
                    (now, _token_hash(token))
                )
            conn.commit()
            return True, "step1_started"
        if stage == "step1":
            if started_at is None or now - float(started_at) < 9:
                conn.rollback()
                return False, "step1_wait"
            if step1_at is None:
                conn.execute(
                    "UPDATE verification_tokens SET step1_completed_at=? WHERE token_hash=?",
                    (now, _token_hash(token))
                )
            conn.commit()
            return True, "step1_ok"
        if step1_at is None or now - float(step1_at) < 6:
            conn.rollback()
            return False, "step2_wait"
        conn.execute(
            "UPDATE verification_tokens SET completed_at=COALESCE(completed_at, ?) WHERE token_hash=?",
            (now, _token_hash(token))
        )
        conn.commit()
        return True, "completed"
    except Exception:
        conn.rollback()
        raise
    finally:
        conn.close()


def _is_search_verified(user_id: int) -> bool:
    try:
        _cleanup_verification_storage()
        conn = _db_connect()
        row = conn.execute("SELECT verified_until FROM search_verification WHERE user_id=?", (int(user_id),)).fetchone()
        conn.close()
        return bool(row and float(row[0] or 0) > time.time())
    except Exception as exc:
        print(f"Verification status check failed: {exc}", flush=True)
        return False


def _next_verification_destination() -> str | None:
    """Return one randomly selected, valid configured verification website."""
    valid = []
    from urllib.parse import urlsplit
    for candidate in TARGET_WEBSITES:
        try:
            parts = urlsplit(candidate)
            if parts.scheme in ("http", "https") and parts.netloc:
                valid.append(candidate)
        except Exception:
            continue
    return secrets.choice(valid) if valid else None


def _make_verification_link(user_id: int, query: str) -> str | None:
    _cleanup_verification_storage()
    destination = _next_verification_destination()
    if not destination:
        return None
    token = secrets.token_urlsafe(18)
    now = time.time()
    conn = _db_connect()
    conn.execute(
        "INSERT INTO verification_tokens(token_hash,user_id,query,created_at,expires_at,consumed) VALUES(?,?,?,?,?,0)",
        (_token_hash(token), int(user_id), query[:500], now, now + VERIFY_TOKEN_TTL),
    )
    conn.commit()
    conn.close()
    from urllib.parse import urlsplit, urlunsplit, parse_qsl, urlencode
    parts = urlsplit(destination)
    params = dict(parse_qsl(parts.query, keep_blank_values=True))
    params["ffv"] = token
    return urlunsplit((parts.scheme, parts.netloc, parts.path or "/", urlencode(params), parts.fragment))


def _consume_verification_token(user_id: int, token: str):
    if not token or len(token) > 80:
        return None
    conn = _db_connect()
    try:
        conn.execute("BEGIN IMMEDIATE")
        row = conn.execute(
            "SELECT query,expires_at,consumed,completed_at FROM verification_tokens WHERE token_hash=? AND user_id=?",
            (_token_hash(token), int(user_id)),
        ).fetchone()
        if not row or row[2] or float(row[1]) <= time.time() or row[3] is None:
            conn.rollback()
            return None
        conn.execute("UPDATE verification_tokens SET consumed=1 WHERE token_hash=?", (_token_hash(token),))
        conn.execute(
            "INSERT INTO search_verification(user_id,verified_until) VALUES(?,?) "
            "ON CONFLICT(user_id) DO UPDATE SET verified_until=excluded.verified_until",
            (int(user_id), time.time() + VERIFY_TTL),
        )
        conn.commit()
        return row[0]
    except Exception:
        conn.rollback()
        raise
    finally:
        conn.close()


def _begin_search_verification(message, query: str):
    link = _make_verification_link(message.from_user.id, query)
    if not link:
        bot.reply_to(message, "⚙️ <b>Verification temporarily unavailable</b>\nPlease try again shortly or contact support.")
        return
    kb = InlineKeyboardMarkup(row_width=1)
    kb.add(InlineKeyboardButton("🛡️ Continue Secure Verification", url=link))
    bot.reply_to(
        message,
        "<b>🛡️ MOVIES HUB | SECURE ACCESS</b>\n\n"
        "To protect search access and keep the service reliable, please complete the quick verification below.\n\n"
        "<b>What happens next?</b>\n"
        "1. Open the verification page.\n"
        "2. Complete both on-screen steps.\n"
        "3. You will return to Telegram automatically.\n\n"
        "<b>Access duration:</b> 2 hours after successful verification.\n"
        "<i>Your pending search will continue automatically after verification.</i>",
        reply_markup=kb,
    )


def _resume_verified_query(chat_id: int, user_id: int, query: str):
    if not query:
        bot.send_message(chat_id, "✅ Verification successful! Ab movie ya web-series ka naam bhejein.")
        return
    if not _guard_force_sub(user_id, chat_id, f"q:{query}"):
        return
    wait = bot.send_message(chat_id, f"🔎 Searching <b>{query}</b>... (0s)")
    _send_search_with_timer(chat_id, query, wait.message_id)


def _notify_new_uploads(new_items):
    """Send one durable admin alert per genuinely new post; skip initial baseline."""
    if ADMIN_ID is None or not new_items:
        return
    for item in new_items:
        url = item.get("url", "")
        title = item.get("title", "Untitled")
        if not url:
            continue
        try:
            conn = _db_connect()
            cur = conn.execute(
                "INSERT OR IGNORE INTO upload_alerts(url,title,alerted_at) VALUES(?,?,?)",
                (url, title, time.time()),
            )
            conn.commit()
            inserted = cur.rowcount == 1
            conn.close()
            if inserted:
                bot.send_message(
                    ADMIN_ID,
                    "🆕 <b>NEW WEBSITE UPLOAD</b>\n"
                    f"🎬 <b>{title[:300]}</b>\n"
                    f"🌐 {SITE_BASE}\n"
                    f"🔗 <a href=\"{url}\">Open Post</a>\n"
                    f"🕒 {time.strftime('%d-%m-%Y %H:%M:%S', time.localtime())}",
                    disable_web_page_preview=True,
                )
        except Exception as exc:
            print(f"New-upload admin alert failed for {url}: {exc}", flush=True)


def _load_index_snapshot():
    """Load the durable SQLite catalog first, then merge a JSON snapshot if present."""
    loaded = {}
    try:
        conn = _db_connect()
        if conn:
            rows = conn.execute("SELECT title,url,files_json,scanned_at FROM catalog").fetchall()
            for title, url, files_json, scanned_at in rows:
                url = _canonical_site_url(url)
                title = _clean_title(title)
                if url and _is_catalog_post_url(url) and not _is_junk(title, url):
                    try: files = json.loads(files_json or "[]")
                    except Exception: files = []
                    loaded[url] = {"title": title, "url": url, "files": files if isinstance(files, list) else [], "scanned_at": float(scanned_at or 0)}
            conn.close()
    except Exception as exc:
        print(f"SQLite catalog load skipped: {exc}", flush=True)
    try:
        if INDEX_FILE and os.path.isfile(INDEX_FILE):
            with open(INDEX_FILE, "r", encoding="utf-8") as fh:
                payload = json.load(fh)
            for item in payload.get("items", []) if isinstance(payload, dict) else []:
                if not isinstance(item, dict): continue
                url = _canonical_site_url(item.get("url", ""))
                title = _clean_title(item.get("title", ""))
                if url and _is_catalog_post_url(url) and not _is_junk(title, url):
                    loaded.setdefault(url, {"title": title, "url": url, "files": item.get("files", []), "scanned_at": item.get("scanned_at", 0)})
            ARCHIVE_INDEX["ts"] = float(payload.get("ts", 0) or 0)
            ARCHIVE_INDEX["pages"] = int(payload.get("pages", 0) or 0)
    except Exception as exc:
        print(f"JSON snapshot load skipped: {exc}", flush=True)
    ARCHIVE_INDEX["items"] = _limit_items(list(loaded.values()))
    print(f"Loaded catalog: {len(ARCHIVE_INDEX['items'])} titles from persistent/local storage", flush=True)


def _save_index_snapshot(items, pages):
    """Persist complete catalog records to SQLite and atomically write a backup snapshot."""
    now = time.time()
    try:
        conn = _db_connect()
        if conn:
            with conn:
                conn.executemany(
                    "INSERT INTO catalog(url,title,files_json,scanned_at,updated_at) VALUES(?,?,?,?,?) "
                    "ON CONFLICT(url) DO UPDATE SET title=excluded.title, files_json=excluded.files_json, "
                    "scanned_at=excluded.scanned_at, updated_at=excluded.updated_at",
                    [(it["url"], it["title"], json.dumps(it.get("files", []), ensure_ascii=False),
                      float(it.get("scanned_at", 0) or 0), now) for it in items]
                )
            conn.close()
    except Exception as exc:
        print(f"SQLite catalog save failed: {exc}", flush=True)
    if not INDEX_FILE:
        return
    tmp = INDEX_FILE + ".tmp"
    try:
        os.makedirs(os.path.dirname(INDEX_FILE) or ".", exist_ok=True)
        with open(tmp, "w", encoding="utf-8") as fh:
            json.dump({"ts": now, "pages": pages, "items": items}, fh, ensure_ascii=False, separators=(",", ":"))
        os.replace(tmp, INDEX_FILE)
    except Exception as exc:
        print(f"Index snapshot save failed: {exc}", flush=True)
        try:
            if os.path.exists(tmp): os.remove(tmp)
        except OSError: pass


def _scan_post_details(item):
    """Record file/download anchors and quality labels exposed on a public post page."""
    html, landed = _fetch(item.get("url", ""), "GET", timeout=12)
    if not html:
        return item
    soup = BeautifulSoup(html, "html.parser")
    heading = soup.select_one("h1") or soup.title
    title = _clean_title(heading.get_text(" ", strip=True) if heading else item.get("title", ""))
    files, seen = [], set()
    # Prefer post-body links to avoid menus/footers; fall back to all anchors
    # for themes whose content container uses a non-standard class.
    anchors = soup.select(".entry-content a[href], article a[href], .post-content a[href], .download-links a[href], button[data-href]")
    if not anchors:
        anchors = soup.select("a[href], button[data-href]")
    for a in anchors:
        href = (a.get("href") or a.get("data-href") or "").strip()
        href = urljoin(landed or item["url"], href)
        label = " ".join(a.get_text(" ", strip=True).split())[:120]
        if not _is_http(href) or href in seen or _is_asset(href) or _same_host(href):
            continue
        if _is_tutorial_or_help_link(label, href):
            continue
        # Record every off-site link found in the post body, not only links
        # whose labels happen to contain the word Download.
        seen.add(href)
        files.append({"label": label or "External/File link", "url": href})
    item = dict(item)
    item["title"] = title or item.get("title", "")
    item["files"] = files[:100]
    item["scanned_at"] = time.time()
    return item


def _enrich_catalog_items(items):
    """Scan details for new/unscanned posts; reuse existing detail records."""
    existing = {it.get("url"): it for it in ARCHIVE_INDEX.get("items", []) if it.get("url")}
    todo = []
    merged = []
    for item in items:
        old = existing.get(item.get("url"))
        if old and old.get("scanned_at") and old.get("files") is not None:
            merged.append({**item, "files": old.get("files", []), "scanned_at": old.get("scanned_at", 0)})
        else:
            todo.append(item)
    if todo:
        print(f"Scanning details for {len(todo)} new/unscanned posts with {DETAIL_WORKERS} workers", flush=True)
        with ThreadPoolExecutor(max_workers=DETAIL_WORKERS) as pool:
            for result in pool.map(_scan_post_details, todo):
                merged.append(result)
    return _limit_items(merged), len(todo)

def build_archive_index(force: bool = False):
    now = time.time()
    if not force and ARCHIVE_INDEX["items"] and (now - ARCHIVE_INDEX["ts"]) < INDEX_TTL:
        return ARCHIVE_INDEX["items"]

    with INDEX_LOCK:
        now = time.time()
        if not force and ARCHIVE_INDEX["items"] and (now - ARCHIVE_INDEX["ts"]) < INDEX_TTL:
            return ARCHIVE_INDEX["items"]
        if ARCHIVE_INDEX["building"]:
            return ARCHIVE_INDEX["items"]
        ARCHIVE_INDEX["building"] = True

    items, seen_urls, seen_pages = [], set(), set()
    previous_items = list(ARCHIVE_INDEX.get("items", []))
    queue = [SITE_BASE + "/"]
    queued = { _canonical_site_url(SITE_BASE + "/") }
    pages_crawled = 0

    def add(title: str, href: str):
        canonical = _canonical_site_url(href)
        if not canonical or canonical in seen_urls or not _is_catalog_post_url(canonical):
            return
        clean = _clean_title(title)
        if _is_junk(clean, canonical):
            return
        seen_urls.add(canonical)
        items.append({"title": clean, "url": canonical})

    def enqueue(href: str):
        canonical = _canonical_site_url(href)
        if canonical and _same_host(canonical) and canonical not in queued and canonical not in seen_pages:
            queued.add(canonical)
            queue.append(canonical)

    try:
        # Public XML/feed endpoints first. Some installations expose only a subset.
        sitemap_candidates = (
            f"{SITE_BASE}/sitemap.xml",
            f"{SITE_BASE}/sitemap_index.xml",
            f"{SITE_BASE}/post-sitemap.xml",
            f"{SITE_BASE}/feed/",
            f"{SITE_BASE}/feeds/posts/default?alt=rss",
        )
        sub_maps = []
        for sx in sitemap_candidates:
            txt, landed = _fetch(sx, "GET", timeout=9)
            if not txt:
                continue
            locs, entries = _parse_xml(txt)
            for ent in entries:
                add(ent["title"], ent["url"])
            for loc in locs:
                if not _is_http(loc):
                    continue
                if loc.lower().endswith(".xml"):
                    if loc not in sub_maps and len(sub_maps) < 20:
                        sub_maps.append(loc)
                else:
                    add(loc.rstrip("/").split("/")[-1].replace("-", " "), loc)

        for sub in sub_maps:
            txt, _ = _fetch(sub, "GET", timeout=9)
            if not txt:
                continue
            locs, entries = _parse_xml(txt)
            for ent in entries:
                add(ent["title"], ent["url"])
            for loc in locs:
                if _is_http(loc):
                    add(loc.rstrip("/").split("/")[-1].replace("-", " "), loc)

        # Crawl home, category archives and pagination. FilmyFly uses ?page=N
        # for its archive pages, so numeric page links are followed explicitly.
        while queue and (MAX_PAGES == 0 or pages_crawled < MAX_PAGES):
            page_url = queue.pop(0)
            canonical_page = _canonical_site_url(page_url)
            if not canonical_page or canonical_page in seen_pages:
                continue
            seen_pages.add(canonical_page)
            ARCHIVE_INDEX["pages"] = pages_crawled

            html, landed = _fetch(page_url, "GET", timeout=10)
            if not html:
                continue
            pages_crawled += 1
            ARCHIVE_INDEX["pages"] = pages_crawled
            base = landed or page_url
            soup = BeautifulSoup(html, "html.parser")

            # Extract only same-site catalog post links; external download hosts are
            # intentionally not part of the public catalog index.
            for a in soup.select("a[href]"):
                href = urljoin(base, (a.get("href") or "").strip())
                label = " ".join(a.get_text(" ", strip=True).split())
                if _is_catalog_post_url(href) and len(label) >= 3:
                    add(label, href)

            # Discover category archive pages without indexing them as movie records.
            for a in soup.select("a[href]"):
                href = urljoin(base, (a.get("href") or "").strip())
                label = " ".join(a.get_text(" ", strip=True).split()).lower()
                path = urlparse(href).path.lower()
                classes = " ".join(a.get("class") or []).lower()
                if not _same_host(href) or _is_asset(href):
                    continue
                if any(k in label for k in (
                    "bollywood", "hollywood", "south hindi", "web series",
                    "animation", "punjabi", "japanese anime", "marvel", "dubbed"
                )) or "category" in path or "cat-item" in classes:
                    enqueue(href)

            # Follow rel=next, visible Next/Older links, and numbered page links.
            for a in soup.select("a[rel~='next'], a.next, .pagination a, .nav-links a, .page-numbers, a[href*='?page='], a[href*='&page=']"):
                href = urljoin(base, (a.get("href") or "").strip())
                label = " ".join(a.get_text(" ", strip=True).lower().split())
                cls = " ".join(a.get("class") or []).lower()
                rel = " ".join(a.get("rel") or []).lower()
                if not _same_host(href):
                    continue
                is_next = (
                    "next" in rel or "next" in cls or
                    label in ("next", "next ❯", "next »", "next page", "older posts", "»", "❯", ">")
                    or "page=" in urlparse(href).query
                )
                if is_next:
                    enqueue(href)

        if items:
            # Only alert when there was an existing catalog before this scan; the
            # first successful scan is a baseline and must not spam old uploads.
            previous_urls = {it.get("url") for it in previous_items if it.get("url")}
            fresh_uploads = [it for it in items if it.get("url") and it.get("url") not in previous_urls] if previous_urls else []
            # Merge rather than replace: temporary sitemap/crawl failures must not erase known records.
            merged_by_url = {it.get("url"): it for it in previous_items if it.get("url")}
            for it in items:
                merged_by_url[it["url"]] = {**merged_by_url.get(it["url"], {}), **it}
            discovered = _limit_items(list(merged_by_url.values()))
            detailed, detail_count = _enrich_catalog_items(discovered)
            ARCHIVE_INDEX["items"] = detailed
            ARCHIVE_INDEX["ts"] = time.time()
            ARCHIVE_INDEX["last_sync"] = ARCHIVE_INDEX["ts"]
            ARCHIVE_INDEX["new_items"] = max(0, len(ARCHIVE_INDEX["items"]) - len(previous_items))
            ARCHIVE_INDEX["details_scanned"] = detail_count
            ARCHIVE_INDEX["pages"] = pages_crawled
            ARCHIVE_INDEX["last_error"] = ""
            _save_index_snapshot(ARCHIVE_INDEX["items"], pages_crawled)
            if fresh_uploads:
                threading.Thread(target=_notify_new_uploads, args=(fresh_uploads,), name="new-upload-alerts", daemon=True).start()
            _start_drive_backup()
            print(f"Catalog sync complete: {len(ARCHIVE_INDEX['items'])} posts; detail scans this run: {detail_count}", flush=True)
        else:
            ARCHIVE_INDEX["last_error"] = "No catalog posts discovered; previous records retained."
        return ARCHIVE_INDEX["items"]
    except Exception as exc:
        ARCHIVE_INDEX["last_error"] = str(exc)[:300]
        print(f"Catalog indexing error: {exc}", flush=True)
        return ARCHIVE_INDEX["items"]
    finally:
        with INDEX_LOCK:
            ARCHIVE_INDEX["building"] = False


def _start_background_index():
    if ARCHIVE_INDEX["building"]:
        return
    threading.Thread(target=build_archive_index, kwargs={"force": True}, daemon=True).start()


def _sync_scheduler():
    """Run a full discovery pass at startup, then check for additions every SYNC_INTERVAL."""
    while True:
        try:
            _cleanup_verification_storage()
            if not ARCHIVE_INDEX["building"]:
                build_archive_index(force=True)
        except Exception as exc:
            ARCHIVE_INDEX["last_error"] = str(exc)[:300]
            print(f"Scheduled catalog sync error: {exc}", flush=True)
        time.sleep(SYNC_INTERVAL)


def live_search(query: str) -> list[dict]:
    _cleanup()
    q_key = " ".join(_norm(query).split()) or query.strip().lower()
    if q_key in SEARCH_CACHE:
        return SEARCH_CACHE[q_key]["items"]

    # Search the local catalog first. Live-site probing is only a fallback when
    # the catalog is empty, which reduces latency and load on the website.
    archive = ARCHIVE_INDEX["items"]
    if not archive and not ARCHIVE_INDEX["building"]:
        archive = build_archive_index(force=False)
    variants = _variants(query)
    if archive:
        local_found = []
        for it in archive:
            score = max(_score(v, it["title"], it["url"]) for v in variants)
            if score >= 35.0:
                local_found.append((score, it))
        local_found.sort(key=lambda row: row[0], reverse=True)
        local_items = [{"title": row[1]["title"], "url": row[1]["url"]} for row in local_found[:10]]
        SEARCH_CACHE[q_key] = {"ts": time.time(), "items": local_items}
        return local_items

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
        if _is_junk(it.get("title", ""), it.get("url", "")):
            continue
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
    return bool(re.search(r"\b(480p|720p|1080p|hd|hevc|x265|x264|\d+(?:\.\d+)?\s*(?:mb|gb))\b", low))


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
    title = (
        _clean_title(fallback_title)
        if (fallback_title and scraped_title in ("Movie", "Title"))
        else (scraped_title or _clean_title(fallback_title))
    )

    protector_url = None
    download_candidates = []
    for a in soup.select(".entry-content a[href], article a[href], .post-content a[href], .download-links a[href], a[href]"):
        label = " ".join(a.get_text(" ", strip=True).split())
        href = urljoin(final_url, (a.get("href") or "").strip())
        if not _is_http(href) or _is_asset(href) or _is_tutorial_or_help_link(label, href):
            continue
        low = (label + " " + href).lower()
        has_quality = bool(re.search(r"\b(480p|720p|1080p|2160p|4k|\d+(?:\.\d+)?\s*(?:gb|mb)|hevc|x265|x264)\b", low))
        is_resolver = any(k in low for k in ("linkmake", "get-link", "getlink", "shortlink", "short-url"))
        is_external_download = (not _same_host(href)) and any(k in low for k in ("download", "file", "drive", "stream", "cloud"))
        # Generic same-site "Download" links are often tutorial/help posts; never use them.
        if has_quality or is_resolver or is_external_download:
            rank = 0 if has_quality else (1 if is_resolver else 2)
            download_candidates.append((rank, href))
    if download_candidates:
        download_candidates.sort(key=lambda item: item[0])
        protector_url = download_candidates[0][1]

    data = {
        "ts": time.time(),
        "key": pkey,
        "url": final_url,
        "title": title,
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
            if _is_tutorial_or_help_link(label, href):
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
        return []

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


def _send_search_with_timer(chat_id: int, query: str, edit_msg_id: int):
    done = threading.Event()
    result_box = {"items": []}

    def worker():
        result_box["items"] = live_search(query)
        done.set()

    threading.Thread(target=worker, daemon=True).start()

    sec = 1
    while not done.wait(timeout=2.0):
        try:
            bot.edit_message_text(f"🔎 Searching <b>{query}</b>... ({sec * 2}s)", chat_id, edit_msg_id)
        except Exception:
            pass
        sec += 1
        if sec > 10:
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
        bot.edit_message_text(f"🎬 <b>{post['title']}</b>", chat_id, message_id, reply_markup=kb)
    except Exception:
        bot.send_message(chat_id, f"🎬 <b>{post['title']}</b>", reply_markup=kb)


@bot.message_handler(commands=["start"])
def cmd_start(m):
    payload = (m.text or "").partition(" ")[2].strip()
    if payload.startswith("verify_"):
        token = payload[len("verify_"):]
        try:
            pending_query = _consume_verification_token(m.from_user.id, token)
        except Exception as exc:
            print(f"Verification token processing failed: {exc}", flush=True)
            pending_query = None
        if pending_query is None:
            bot.reply_to(m, "❌ Verification link invalid ya expire ho gaya. Movie ka naam dobara bhejkar naya link lein.")
            return
        bot.reply_to(m, "✅ <b>Verification successful!</b>\nAb aapki search continue ho rahi hai. (2 hours valid)")
        _resume_verified_query(m.chat.id, m.from_user.id, pending_query)
        return

    welcome = (
        "🎬 <b>Welcome to Movies Hub</b>\n"
        "━━━━━━━━━━━━━━━━━━━━━━\n"
        "Search any <b>Movie</b> or <b>Web Series</b> by sending its name.\n"
        "• Fast quality selection (up to 1080p)\n"
        "• Direct Telegram handoff\n\n"
        "👇 <i>Send a movie or web series title to get started.</i>"
    )
    bot.reply_to(m, welcome)


@bot.message_handler(commands=["index", "reindex", "scraping", "scanne"])
def cmd_reindex(m):
    if ADMIN_ID is None or m.from_user.id != ADMIN_ID:
        bot.reply_to(m, "🔒 यह कमांड केवल Admin के लिए है। Render में ADMIN_ID सेट करें।")
        return
    if ARCHIVE_INDEX["building"]:
        bot.reply_to(m, "⏳ Website scan पहले से चल रहा है। /status से स्थिति देखें।")
        return
    wait = bot.reply_to(m, "🚀 <b>Full website scan शुरू हो रहा है...</b>\nSitemap, feeds, category pages और pagination स्कैन होंगे। इसमें समय लग सकता है।")
    def _run_admin_scan():
        try:
            items = build_archive_index(force=True)
            bot.edit_message_text(
                f"✅ <b>Scan run पूरा हुआ</b>\n📚 Catalog records: <b>{len(items)}</b>\n📄 Pages scanned: <b>{ARCHIVE_INDEX.get('pages', 0)}</b>\n🔎 New detail pages: <b>{ARCHIVE_INDEX.get('details_scanned', 0)}</b>\n☁️ Google Drive backup: {'configured' if _drive_credentials_ready() else 'not configured'}\n⚠️ {ARCHIVE_INDEX.get('last_error') or 'कोई scan error दर्ज नहीं हुआ।'}",
                wait.chat.id, wait.message_id
            )
        except Exception as exc:
            try:
                bot.edit_message_text(f"❌ Scan error: {str(exc)[:500]}", wait.chat.id, wait.message_id)
            except Exception:
                pass
    threading.Thread(target=_run_admin_scan, name="admin-full-scan", daemon=True).start()


@bot.message_handler(commands=["status"])
def cmd_status(m):
    if ADMIN_ID is None or m.from_user.id != ADMIN_ID:
        bot.reply_to(m, "🔒 यह कमांड केवल Admin के लिए है।")
        return
    drive_status = "Enabled" if _drive_credentials_ready() else "Not configured"
    msg = (
        "📊 <b>Movies Hub Index Status</b>\n"
        f"📚 Catalog: <b>{len(ARCHIVE_INDEX['items'])}</b>\n"
        f"📄 Pages scanned: <b>{ARCHIVE_INDEX.get('pages', 0)}</b>\n"
        f"🔄 Scan running: <b>{'Yes' if ARCHIVE_INDEX['building'] else 'No'}</b>\n"
        f"☁️ Google Drive: <b>{drive_status}</b>\n"
        f"🕒 Last backup: <code>{int(DRIVE_STATE.get('last_backup', 0)) or 'Not yet'}</code>\n"
        f"⚠️ Last error: <code>{(ARCHIVE_INDEX.get('last_error') or DRIVE_STATE.get('last_error') or 'None')[:250]}</code>"
    )
    bot.reply_to(m, msg)


@bot.message_handler(commands=["backup"])
def cmd_backup(m):
    if ADMIN_ID is None or m.from_user.id != ADMIN_ID:
        bot.reply_to(m, "🔒 यह कमांड केवल Admin के लिए है।")
        return
    if not _drive_credentials_ready():
        bot.reply_to(m, "Google Drive OAuth Environment Variables सेट नहीं हैं।")
        return
    wait = bot.reply_to(m, "☁️ Google Drive पर सुरक्षित Backup अपलोड हो रहा है...")
    def _run_backup():
        ok = google_drive_backup()
        try:
            bot.edit_message_text("✅ Google Drive Backup सफल हुआ।" if ok else f"❌ Backup failed: {DRIVE_STATE.get('last_error', 'Unknown error')}", wait.chat.id, wait.message_id)
        except Exception:
            pass
    threading.Thread(target=_run_backup, name="manual-drive-backup", daemon=True).start()


@bot.message_handler(func=lambda m: bool(m.text) and not m.text.startswith("/"))
def on_search(m):
    query = m.text.strip()
    if not _is_search_verified(m.from_user.id):
        _begin_search_verification(m, query)
        return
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
        kb.add(InlineKeyboardButton("⬅️ Back", callback_data=f"card|{pkey}|{skey}"))
        quality_prompt = (
            f"🎬 <b>{post['title']}</b>\nSelect Quality / Size:"
            if options else
            f"🎬 <b>{post['title']}</b>\n\n⚠️ No verified download options are available right now. Please try another result."
        )

        bot.edit_message_text(
            quality_prompt,
            c.message.chat.id,
            c.message.message_id,
            reply_markup=kb,
        )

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

        bot.edit_message_text(f"🎬 <b>{title}</b>", c.message.chat.id, c.message.message_id, reply_markup=kb)

    elif cmd == "card":
        _, pkey, _ = parts
        post = POST_CACHE.get(pkey) or (scrape_card(URL_STORE[pkey]) if pkey in URL_STORE else None)
        if not post:
            bot.answer_callback_query(c.id, "Please search again.")
            return
        kb = InlineKeyboardMarkup(row_width=1)
        kb.add(InlineKeyboardButton("⬇️ Download", callback_data=f"qual|{pkey}|0"))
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
        bot.edit_message_text(
            f"🎬 <b>Results for:</b> {sdata['query']}",
            c.message.chat.id,
            c.message.message_id,
            reply_markup=kb,
        )


app = Flask(__name__)


@app.get("/")
@app.get("/health")
def health():
    return jsonify({"ok": True, "service": "movies-hub-telegram-bot"}), 200


@app.route("/verify/begin", methods=["POST", "OPTIONS"])
@app.route("/verify/step1", methods=["POST", "OPTIONS"])
@app.route("/verify/complete", methods=["POST", "OPTIONS"])
def verification_funnel_api():
    # Public CORS is needed because the funnel pages live on several domains.
    if request.method == "OPTIONS":
        response = app.make_response(("", 204))
        response.headers["Access-Control-Allow-Origin"] = "*"
        response.headers["Access-Control-Allow-Methods"] = "POST, OPTIONS"
        response.headers["Access-Control-Allow-Headers"] = "Content-Type"
        response.headers["Access-Control-Max-Age"] = "600"
        return response

    body = request.get_json(silent=True) or {}
    token = str(body.get("token", "")).strip()
    stage = request.path.rsplit("/", 1)[-1]
    try:
        ok, reason = _verification_stage(token, stage)
        code = 200 if ok else (429 if reason.endswith("_wait") else 400)
        response = jsonify({"ok": ok, "stage": reason})
        response.status_code = code
    except Exception as exc:
        print(f"Verification funnel API error: {exc}", flush=True)
        response = jsonify({"ok": False, "stage": "server_error"})
        response.status_code = 500
    response.headers["Access-Control-Allow-Origin"] = "*"
    response.headers["Cache-Control"] = "no-store"
    return response


@app.get("/status")
def status():
    return jsonify({
        "ok": True,
        "indexed_titles": len(ARCHIVE_INDEX["items"]),
        "index_building": bool(ARCHIVE_INDEX["building"]),
        "pages_crawled": ARCHIVE_INDEX.get("pages", 0),
        "index_age_seconds": int(max(0, time.time() - ARCHIVE_INDEX["ts"])) if ARCHIVE_INDEX["ts"] else None,
        "max_pages": MAX_PAGES,
        "max_pages_unlimited": MAX_PAGES == 0,
        "index_limit": INDEX_LIMIT,
        "index_limit_unlimited": INDEX_LIMIT == 0,
        "sync_interval_seconds": SYNC_INTERVAL,
        "search_verification_enabled": bool(TARGET_WEBSITES),
        "verification_destination_count": len(TARGET_WEBSITES),
        "search_verification_hours": 2,
        "verification_server_stage_checks": True,
        "verification_cleanup": "expired sessions and used/expired tokens are deleted",
        "last_sync": ARCHIVE_INDEX.get("last_sync", 0),
        "new_items_last_sync": ARCHIVE_INDEX.get("new_items", 0),
        "details_scanned_last_sync": ARCHIVE_INDEX.get("details_scanned", 0),
        "records_with_file_links": sum(1 for it in ARCHIVE_INDEX["items"] if it.get("files")),
        "storage_path": INDEX_DB,
        "google_drive_enabled": _drive_credentials_ready(),
        "google_drive_file_id_configured": bool(DRIVE_STATE.get("file_id")),
        "google_drive_last_backup": DRIVE_STATE.get("last_backup", 0),
        "google_drive_last_restore": DRIVE_STATE.get("last_restore", 0),
        "google_drive_last_error": DRIVE_STATE.get("last_error", ""),
        "last_error": ARCHIVE_INDEX.get("last_error", ""),
    }), 200


@app.post("/admin/reindex")
def http_reindex():
    supplied = request.headers.get("X-Admin-Key", "")
    if not ADMIN_API_KEY or supplied != ADMIN_API_KEY:
        return jsonify({"ok": False, "error": "unauthorized"}), 401
    if ARCHIVE_INDEX["building"]:
        return jsonify({"ok": True, "message": "index build already running"}), 202
    _start_background_index()
    return jsonify({"ok": True, "message": "index build started"}), 202


def run_bot():
    while True:
        try:
            bot.infinity_polling(skip_pending=True, timeout=20, long_polling_timeout=20)
        except Exception as exc:
            print(f"Telegram polling stopped: {exc}; retrying in 5 seconds", flush=True)
            time.sleep(5)


def _start_services():
    """Start one polling thread and the background indexer in this process."""
    global BOT_THREAD_STARTED
    with BOT_THREAD_LOCK:
        if not BOT_THREAD_STARTED:
            threading.Thread(target=run_bot, name="telegram-polling", daemon=True).start()
            BOT_THREAD_STARTED = True
    threading.Thread(target=_sync_scheduler, name="catalog-auto-sync", daemon=True).start()


google_drive_restore(force=False)
_load_index_snapshot()
_start_services()

if __name__ == "__main__":
    app.run(host="0.0.0.0", port=PORT, use_reloader=False)
