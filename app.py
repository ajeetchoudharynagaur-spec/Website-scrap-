def search_movies(query: str):
    _cleanup()
    q_norm = " ".join(_norm_text(query).split())
    if q_norm in SEARCH_CACHE:
        return SEARCH_CACHE[q_norm]["items"]

    variants = _query_variants(query)
    found = {}

    # 1. Pehle Archive Index (variants + substring + fuzzy)
    archive = build_archive_index()
    for it in archive:
        sc = max(_fuzzy_score(v, it["title"], it["url"]) for v in variants)
        if sc >= 22.0 and (it["url"] not in found or sc > found[it["url"]]["score"]):
            found[it["url"]] = {"title": it["title"], "url": it["url"], "score": sc}

    # 2. Agar archive mein match na mile -> Live Website Search (forms + endpoints + APIs + pagination)
    if not found:
        home_html = _fetch_text(SITE_BASE, timeout=10)
        forms = []
        if home_html:
            for v in variants:
                _collect_html_matches(home_html, SITE_BASE, v, found)
            soup = BeautifulSoup(home_html, "html.parser")
            for form in soup.select("form"):
                inp = form.select_one(
                    "input[type='search'], input[name='s'], input[name='q'], input[name*='search' i], input[type='text']"
                )
                if not inp:
                    continue
                name = (inp.get("name") or "s").strip()
                action = urljoin(SITE_BASE + "/", (form.get("action") or "").strip())
                if not _same_host(action):
                    action = SITE_BASE + "/"
                method = (form.get("method") or "GET").strip().upper()
                extra = {h["name"]: h.get("value", "") for h in form.select("input[type='hidden'][name]")}
                forms.append((action, method, name, extra))

        for v in variants:
            for action, method, name, extra in forms:
                payload = dict(extra)
                payload[name] = v
                html = _fetch_text(
                    action,
                    method=method,
                    params=payload if method == "GET" else None,
                    data=payload if method == "POST" else None,
                    timeout=10,
                )
                if html:
                    _collect_html_matches(html, action, v, found)

            for ep in (
                f"{SITE_BASE}/?s={quote_plus(v)}",
                f"{SITE_BASE}/search?q={quote_plus(v)}",
                f"{SITE_BASE}/?s={quote_plus(v)}&post_type=post",
            ):
                html = _fetch_text(ep, timeout=10)
                if html:
                    _collect_html_matches(html, ep, v, found)

        for v in variants[:2]:
            for api in (
                f"{SITE_BASE}/wp-json/wp/v2/search?search={quote_plus(v)}&per_page=10",
                f"{SITE_BASE}/feeds/posts/summary?alt=json&q={quote_plus(v)}",
            ):
                txt = _fetch_text(api, timeout=8)
                if not txt:
                    continue
                try:
                    js = json.loads(txt)
                    if isinstance(js, list):
                        for row in js:
                            href = row.get("url") or ""
                            title = _clean_title(row.get("title") or "")
                            sc = max(_fuzzy_score(v, title, href) for v in variants)
                            if _is_http(href) and sc >= 15.0 and (href not in found or sc > found[href]["score"]):
                                found[href] = {"title": title, "url": href, "score": sc}
                    elif isinstance(js, dict):
                        for ent in js.get("feed", {}).get("entry", []):
                            href = next((lk.get("href") for lk in ent.get("link", []) if lk.get("rel") == "alternate"), "")
                            title = _clean_title((ent.get("title") or {}).get("$t") or "")
                            sc = max(_fuzzy_score(v, title, href) for v in variants)
                            if _is_http(href) and sc >= 15.0 and (href not in found or sc > found[href]["score"]):
                                found[href] = {"title": title, "url": href, "score": sc}
                except Exception:
                    pass

        # Live pagination scan agar abhi bhi khali ho
        if not found:
            fresh_archive = build_archive_index(force=True)
            for it in fresh_archive:
                sc = max(_fuzzy_score(v, it["title"], it["url"]) for v in variants)
                if sc >= 15.0 and (it["url"] not in found or sc > found[it["url"]]["score"]):
                    found[it["url"]] = {"title": it["title"], "url": it["url"], "score": sc}

    ranked = sorted(found.values(), key=lambda x: x["score"], reverse=True)[:10]
    if not ranked and archive:
        scored_all = sorted(
            archive,
            key=lambda it: max(_fuzzy_score(v, it["title"], it["url"]) for v in variants),
            reverse=True,
        )
        ranked = [{"title": it["title"], "url": it["url"], "score": 1.0} for it in scored_all[:5]]

    items = [{"title": r["title"], "url": r["url"]} for r in ranked]
    SEARCH_CACHE[q_norm] = {"ts": time.time(), "items": items}
    return items
