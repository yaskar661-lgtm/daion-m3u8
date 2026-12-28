from __future__ import annotations

from collections import OrderedDict
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timezone
from decimal import Decimal, ROUND_HALF_UP
import hashlib
import logging
import math
import os
import random
import re
import threading
import time
from urllib.parse import quote, urljoin
from flask import Flask, Response, abort, jsonify, redirect, request
import requests
from requests.adapters import HTTPAdapter
from urllib3.util.retry import Retry

logging.basicConfig(level=logging.INFO, format="%(asctime)s [%(levelname)s] %(message)s")
logger = logging.getLogger("era_splice_proxy")

app = Flask(__name__)

# --- Kanal tanımları (Türknet / ERCdn ERA tabanlı) ---
CHANNELS: dict[str, dict[str, object]] = {
    "tv8": {
        "master_url": (
            "https://tv8.daioncdn.net/tv8/tv8.m3u8"
            "?app=7ddc255a-ef47-4e81-ab14-c0e5f2949788&ce=3"
        ),
        "era_base": "https://rkhubpaomb.turknet.ercdn.net/fwjkgpasof/",
        "era_name": "tv8",
    },
    "tv8bucuk": {
        "master_url": (
            "https://tv8.daioncdn.net/tv8bucuk/tv8bucuk.m3u8"
            "?app=bf58ab52-4865-4c81-b223-26b41009801e&ce=3"
        ),
        "era_base": "https://rkhubpaomb.turknet.ercdn.net/fwjkgpasof/",
        "era_name": "tv8bucuk",
    },
    "showtv": {
        "master_url": (
            "https://ciner.daioncdn.net/showtv/showtv.m3u8"
            "?ce=3&app=4bc856ef-4c68-4a94-bc87-37dfaaa66558&st=RBzhSuGauna0OGld-DJUVA&e=1664766175&tv=1"
        ),
        "era_base": "https://rmtftbjlne.turknet.ercdn.net/bpeytmnqyp/",
        "era_name": "showtv",
        "quality_source_overrides": {
            "720p": "https://www.euromediacenter.com/show-tv-6192-6192.m3u8",
        },
    },
    "haberturktv": {
        "master_url": (
            "https://ciner.daioncdn.net/haberturktv/haberturktv.m3u8"
            "?app=c98ab0b0-50cc-495b-bb37-778e91f5ff5b&ce=3"
        ),
        "era_base": "https://rmtftbjlne.turknet.ercdn.net/bpeytmnqyp/",
        "era_name": "haberturktv",
    },
    "bloomberght": {
        "master_url": (
            "https://ciner.daioncdn.net/bloomberght/bloomberght.m3u8"
            "?app=201b9556-b11c-4d92-b264-f21fd24e9aaf"
        ),
        "era_base": "https://rmtftbjlne.turknet.ercdn.net/bpeytmnqyp/",
        "era_name": "bloomberght",
    },
    "htspor": {
        "master_url": (
            "https://ciner.daioncdn.net/ht-spor/ht-spor.m3u8"
            "?app=web"
        ),
        "era_base": "https://rmtftbjlne.turknet.ercdn.net/bpeytmnqyp/",
        "era_name": "ht-spor",
    },
    "showturk": {
        "master_url": (
            "https://ciner.daioncdn.net/showturk/showturk.m3u8"
            "?app=web"
        ),
        "era_base": "https://rmtftbjlne.turknet.ercdn.net/bpeytmnqyp/",
        "era_name": "showturk",
    },
}

EURO_MEDIACENTER_SHOWTV_URL = "https://www.euromediacenter.com/show-tv-6192-6192.m3u8"

MAX_SEGMENTS = 0
MASTER_TTL_SEC = 10.0
VARIANT_TTL_SEC = 1.5
STALE_MAX_SEC = 300.0
NEG_COOLDOWN_SEC = 3.0
MIN_SECONDS = Decimal("0")
SLOT_SECONDS = Decimal("10")
SLOT_MS = 10_000
MAX_SEQ_MAP = 4096
TS_POLL_INTERVAL_SEC = 0.8
TS_MAX_AGE_SEC = 0.6
MAX_TS_DRIFT_MS = 30_000
HTTP_TIMEOUT = (1.2, 3.0)
POLL_HTTP_TIMEOUT = (0.6, 1.4)
ERA_PROBE_TIMEOUT = (0.5, 1.2)
ERA_PROBE_MAX_WORKERS = 4
ERA_PROBE_TTL_SEC = 1.2
ERA_PROBE_STALE_SEC = 15.0
ERA_PROBE_NEG_COOLDOWN_SEC = 2.5

EXTERNAL_QUALITY_TTL_SEC = 2.0
EXTERNAL_QUALITY_STALE_SEC = 30.0
EXTERNAL_QUALITY_TIMEOUT = (0.8, 2.0)

EPOCH_ZERO = datetime(1970, 1, 1, tzinfo=timezone.utc)

HEADERS = {
    "User-Agent": "Mozilla/5.0",
    "Referer": "https://www.tv8.com.tr/",
}

QUALITY_MAP = {
    "1080p": ("1920x1080", "2200000", "2000000"),
    "720p": ("1280x720", "1050000", "950000"),
    "480p": ("854x480", "850000", "700000"),
    "360p": ("640x360", "550000", "500000"),
}

DEFAULT_ERA_PROBE_ORDER = ("360p", "480p", "720p", "1080p")
BLOOMBERG_ERA_PROBE_ORDER = ("360p", "480p", "720p")

EXTINF_RE = re.compile(r"^#EXTINF:([0-9]+(?:\.[0-9]+)?)(?:,(.*))?$")
ADV_PAIR_RE = re.compile(r"ADV-(?:IN|OUT|TYPE)=[^,\s]+", re.IGNORECASE)
TARGET_DUR_RE = re.compile(r"^#EXT-X-TARGETDURATION:(\d+)")
DISCONT_RE = re.compile(r"^#EXT-X-DISCONTINUITY$")
PDT_LINE_RE = re.compile(r"^#EXT-X-PROGRAM-DATE-TIME:(.+)$")
SCHEME_RE = re.compile(r"^https?://", re.IGNORECASE)
DASH_TS_RE = re.compile(r"-(\d+)\.ts(?:\?|$)", re.IGNORECASE)
QUALITY_TOKEN_RE = re.compile(r"(1080p|720p|480p|360p)", re.IGNORECASE)
EURO_QUALITY_RE = re.compile(r"(?:720p|1080p|480p|360p)", re.IGNORECASE)


def _build_session() -> requests.Session:
    sess = requests.Session()
    sess.headers.update(HEADERS)
    retry = Retry(
        total=1,
        backoff_factor=0.1,
        status_forcelist=(429, 500, 502, 503, 504),
        allowed_methods=("GET", "HEAD"),
    )
    adapter = HTTPAdapter(pool_connections=32, pool_maxsize=64, max_retries=retry)
    sess.mount("https://", adapter)
    sess.mount("http://", adapter)
    return sess


SESSION = _build_session()

STATE_LOCK = threading.Lock()
CHANNEL_POLL_LOCKS: dict[str, threading.Lock] = {ch: threading.Lock() for ch in CHANNELS}
CHANNEL_IN_FLIGHT: set[str] = set()
CHANNEL_LAST_POLL_MONO: dict[str, float] = {}
IN_FLIGHT: set[str] = set()
NEG_CACHE: dict[str, float] = {}
MASTER_CACHE: dict[str, dict[str, object]] = {}
VARIANT_CACHE: dict[tuple[str, str], tuple[float, float, str]] = {}
VARIANT_LAST_GOOD_URL: dict[tuple[str, str], str] = {}
VARIANT_LAST_RENDERED: dict[tuple[str, str], str] = {}
EXTERNAL_QUALITY_CACHE: dict[tuple[str, str], tuple[float, float, str]] = {}
ERA_PROBE_CACHE: dict[str, tuple[float, float, str, str]] = {}
ERA_PROBE_NEG_UNTIL: dict[str, float] = {}
ERA_PROBE_IN_FLIGHT: set[str] = set()
SEQ_URL_MAP: OrderedDict[tuple[str, str, int], str] = OrderedDict()

LAST_1080P_TS_STATE: dict[str, dict[str, object]] = {}
CREA_STATE: dict[str, dict[str, object]] = {}
TS_POLL_THREAD_STARTED = False
TS_EXECUTOR = ThreadPoolExecutor(max_workers=8, thread_name_prefix="ts-poller")


@app.after_request
def add_cors_headers(response: Response) -> Response:
    response.headers["Access-Control-Allow-Origin"] = "*"
    response.headers["Access-Control-Allow-Methods"] = "GET, POST, OPTIONS"
    response.headers["Access-Control-Allow-Headers"] = "*"
    response.headers["Access-Control-Expose-Headers"] = "*"
    return response


def resolve_channel(raw: str | None) -> str:
    key = (raw or "haberturktv").strip().lower()
    return key if key in CHANNELS else "haberturktv"


def get_era_base(channel: str) -> str:
    raw = str(CHANNELS[resolve_channel(channel)].get("era_base") or "").strip()
    return raw.rstrip("/") + "/" if raw else ""


def get_era_name(channel: str) -> str:
    ch = resolve_channel(channel)
    return str(CHANNELS[ch].get("era_name") or ch).strip("/")


def get_era_base_dir(channel: str) -> str:
    base = get_era_base(channel)
    name = get_era_name(channel)
    if not base:
        return ""
    return f"{base}{name}/" if name else base


def get_era_probe_order(channel: str) -> tuple[str, ...]:
    ch = resolve_channel(channel)
    if ch == "bloomberght":
        return BLOOMBERG_ERA_PROBE_ORDER
    return DEFAULT_ERA_PROBE_ORDER


def is_crea_url(url: str) -> bool:
    return "crea" in url.lower()


def is_era_url(channel: str, url: str) -> bool:
    lowered = url.lower()
    if "_era.ts" in lowered:
        return True
    base = get_era_base(channel)
    return bool(base and lowered.startswith(base.lower()))


def normalize_url(line: str, base_url: str) -> str:
    cleaned = line.strip()
    if SCHEME_RE.match(cleaned):
        full = cleaned
    else:
        base = base_url if base_url.endswith("/") else base_url.rstrip("/") + "/"
        full = urljoin(base, cleaned.lstrip("/"))
    return full[:-1] if full.endswith("?") else full


def rewrite_quality_in_url(url: str, target_quality: str) -> str:
    q = target_quality if target_quality in QUALITY_MAP else "720p"
    return QUALITY_TOKEN_RE.sub(q, url)


def _rewrite_m3u8_for_quality(m3u8_text: str, base_dir: str, target_quality: str) -> str:
    out: list[str] = []
    for raw_line in m3u8_text.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        if line.startswith("#"):
            out.append(line)
            continue
        out.append(rewrite_quality_in_url(normalize_url(line, base_dir), target_quality))
    return "\n".join(out) + "\n"


def fetch_text(url: str, timeout: tuple[float, float] = HTTP_TIMEOUT) -> str:
    resp = SESSION.get(url, timeout=timeout)
    resp.raise_for_status()
    return resp.text


def fetch_showtv_euromediacenter_for_quality(target_quality: str) -> str:
    q = target_quality if target_quality in QUALITY_MAP else "720p"
    cache_key = ("showtv", f"euro:{q}")
    now = time.monotonic()
    stale: str | None = None

    with STATE_LOCK:
        cached = EXTERNAL_QUALITY_CACHE.get(cache_key)
        if cached is not None:
            exp, stored_at, text = cached
            if now < exp:
                return text
            if (now - stored_at) <= EXTERNAL_QUALITY_STALE_SEC:
                stale = text

    def _refresh() -> str:
        resp = requests.get(
            EURO_MEDIACENTER_SHOWTV_URL,
            headers={
                "User-Agent": HEADERS["User-Agent"],
                "Referer": "https://www.euromediacenter.com/",
            },
            timeout=EXTERNAL_QUALITY_TIMEOUT,
        )
        resp.raise_for_status()
        text = resp.text
        if "#EXTM3U" not in text:
            raise ValueError("Geçersiz euromediacenter M3U8")

        base_dir = EURO_MEDIACENTER_SHOWTV_URL.rsplit("/", 1)[0] + "/"
        out: list[str] = []
        for raw_line in text.splitlines():
            line = raw_line.strip()
            if not line:
                continue
            if line.startswith("#"):
                out.append(line)
                continue
            full_url = normalize_url(line, base_dir)
            out.append(EURO_QUALITY_RE.sub(q, full_url))
        rendered = "\n".join(out) + "\n"
        t = time.monotonic()
        with STATE_LOCK:
            EXTERNAL_QUALITY_CACHE[cache_key] = (t + EXTERNAL_QUALITY_TTL_SEC, t, rendered)
        return rendered

    if stale is not None:
        TS_EXECUTOR.submit(_refresh)
        return stale
    return _refresh()


def _fetch_single_ercdn_candidate(channel: str, candidate_quality: str) -> tuple[str, str, str] | None:
    era_base_dir = get_era_base_dir(channel)
    era_name = get_era_name(channel)
    if not era_base_dir or not era_name:
        return None
    target_ercdn_url = f"{era_base_dir}{era_name}_{candidate_quality}.m3u8"
    try:
        resp = SESSION.get(target_ercdn_url, timeout=ERA_PROBE_TIMEOUT)
        resp.raise_for_status()
        text = resp.text
        if "#EXTM3U" not in text or "#EXTINF:" not in text:
            return None
        return (candidate_quality, target_ercdn_url, text)
    except Exception:
        return None


def _probe_ercdn_parallel(channel: str) -> tuple[str, str, str] | None:
    ch = resolve_channel(channel)
    order = get_era_probe_order(ch)
    workers = min(ERA_PROBE_MAX_WORKERS, max(1, len(order)))
    executor = ThreadPoolExecutor(max_workers=workers, thread_name_prefix=f"ercdn-{ch}")
    try:
        future_to_q = {
            executor.submit(_fetch_single_ercdn_candidate, ch, q): (idx, q)
            for idx, q in enumerate(order)
        }
        best_result: tuple[int, str, str, str] | None = None
        for fut in as_completed(future_to_q):
            idx, _ = future_to_q[fut]
            try:
                res = fut.result()
            except Exception:
                res = None
            if res is not None:
                cand_q, cand_url, cand_text = res
                if best_result is None or idx < best_result[0]:
                    best_result = (idx, cand_q, cand_url, cand_text)
                if idx == 0:
                    break
        if best_result is None:
            return None
        return (best_result[1], best_result[2], best_result[3])
    finally:
        executor.shutdown(wait=False, cancel_futures=True)


def get_ercdn_variant_for_quality(channel: str, requested_quality: str) -> tuple[str, str] | None:
    ch = resolve_channel(channel)
    if ch == "showtv":
        return None
    era_base_dir = get_era_base_dir(ch)
    if not era_base_dir:
        return None

    now = time.monotonic()
    stale: tuple[str, str, str] | None = None
    with STATE_LOCK:
        cached = ERA_PROBE_CACHE.get(ch)
        if cached is not None:
            exp, stored_at, found_q, raw_text = cached
            if now < exp:
                return _rewrite_m3u8_for_quality(raw_text, era_base_dir, requested_quality), f"ercdn_probe_cache:{found_q}"
            if (now - stored_at) <= ERA_PROBE_STALE_SEC:
                stale = (found_q, era_base_dir, raw_text)
        neg_until = ERA_PROBE_NEG_UNTIL.get(ch, 0.0)
        already_running = ch in ERA_PROBE_IN_FLIGHT
        if stale is None and now < neg_until:
            return None
        if not already_running:
            ERA_PROBE_IN_FLIGHT.add(ch)

    def _run_probe() -> tuple[str, str, str] | None:
        try:
            probed = _probe_ercdn_parallel(ch)
            t = time.monotonic()
            if probed is not None:
                found_q, found_url, raw_text = probed
                with STATE_LOCK:
                    ERA_PROBE_CACHE[ch] = (t + ERA_PROBE_TTL_SEC, t, found_q, raw_text)
                    ERA_PROBE_NEG_UNTIL.pop(ch, None)
                return (found_q, found_url, raw_text)
            with STATE_LOCK:
                ERA_PROBE_NEG_UNTIL[ch] = t + ERA_PROBE_NEG_COOLDOWN_SEC
            return None
        finally:
            with STATE_LOCK:
                ERA_PROBE_IN_FLIGHT.discard(ch)

    if stale is not None:
        if not already_running:
            TS_EXECUTOR.submit(_run_probe)
        found_q, _, raw_text = stale
        return _rewrite_m3u8_for_quality(raw_text, era_base_dir, requested_quality), f"ercdn_probe_stale:{found_q}"

    if already_running:
        return None

    probed = _run_probe()
    if probed is None:
        return None
    found_q, _, raw_text = probed
    return _rewrite_m3u8_for_quality(raw_text, era_base_dir, requested_quality), f"ercdn_probe_live:{found_q}"


def _stable_1080p_url_from_channel(channel: str) -> str:
    ch = resolve_channel(channel)
    master_url = str(CHANNELS[ch]["master_url"])
    base, _, qs = master_url.partition("?")
    if base.endswith(".m3u8"):
        base = base[:-5] + "_1080p.m3u8"
    return f"{base}?{qs}" if qs else base


def extract_dash_ts(url: str) -> int | None:
    m = DASH_TS_RE.search(url.split("?", 1)[0])
    if not m:
        return None
    val = int(m.group(1))
    return val * 1000 if val < 10**12 else val


def _manifest_has_crea(m3u8_text: str) -> tuple[bool, str]:
    matched = ""
    for line in m3u8_text.splitlines():
        s = line.strip()
        if s and not s.startswith("#") and is_crea_url(s):
            matched = s
    return bool(matched), matched


def _apply_1080p_manifest_timestamp(channel: str, raw_m3u8: str) -> int:
    ch = resolve_channel(channel)
    last_url = ""
    for ln in raw_m3u8.splitlines():
        s = ln.strip()
        if s and not s.startswith("#"):
            last_url = s
    extracted_ms = extract_dash_ts(last_url) if last_url else None
    content_hash = hashlib.sha1(raw_m3u8.encode("utf-8", errors="ignore")).hexdigest()
    has_crea, matched_url = _manifest_has_crea(raw_m3u8)

    with STATE_LOCK:
        st = LAST_1080P_TS_STATE.get(ch)
        prev_ms = int(st["current_ms"]) if st is not None else 0  # type: ignore[arg-type]
        prev_hash = str(st["hash"]) if st is not None else ""
        base_ms = max(prev_ms, extracted_ms or 0)
        step_ms = SLOT_MS

        if has_crea:
            new_ms = (base_ms + step_ms) if (content_hash != prev_hash or prev_ms == 0) else (prev_ms + step_ms)
            if extracted_ms and (new_ms - extracted_ms) > MAX_TS_DRIFT_MS:
                new_ms = extracted_ms + step_ms
        else:
            new_ms = base_ms if base_ms > 0 else prev_ms

        if extracted_ms is None and st is None:
            return 0

        LAST_1080P_TS_STATE[ch] = {
            "hash": content_hash,
            "current_ms": new_ms,
            "last_url": last_url,
        }
        CREA_STATE[ch] = {
            "channel": ch,
            "crea": has_crea,
            "matched_url": matched_url,
            "timestamp_ms": new_ms,
        }
        return new_ms


def _refresh_channel_ts_worker(ch: str) -> None:
    lock = CHANNEL_POLL_LOCKS.get(ch)
    if lock is not None and not lock.acquire(blocking=False):
        return
    try:
        with STATE_LOCK:
            variant_url = VARIANT_LAST_GOOD_URL.get((ch, "1080p"))
        if not variant_url:
            variant_url = _stable_1080p_url_from_channel(ch)
        raw_m3u8 = fetch_text(variant_url, timeout=POLL_HTTP_TIMEOUT)
        ts = time.monotonic()
        with STATE_LOCK:
            VARIANT_CACHE[(ch, "1080p")] = (ts + VARIANT_TTL_SEC, ts, raw_m3u8)
            VARIANT_LAST_GOOD_URL[(ch, "1080p")] = variant_url
            NEG_CACHE.pop(f"var:{ch}:1080p", None)
        _apply_1080p_manifest_timestamp(ch, raw_m3u8)
    except Exception:
        with STATE_LOCK:
            NEG_CACHE[f"var:{ch}:1080p"] = time.monotonic() + NEG_COOLDOWN_SEC
    finally:
        with STATE_LOCK:
            CHANNEL_IN_FLIGHT.discard(ch)
        if lock is not None:
            lock.release()


def trigger_channel_ts_refresh_async(channel: str, force: bool = False) -> bool:
    ch = resolve_channel(channel)
    now = time.monotonic()
    with STATE_LOCK:
        if ch in CHANNEL_IN_FLIGHT:
            return False
        neg_until = NEG_CACHE.get(f"var:{ch}:1080p", 0.0)
        last_poll = CHANNEL_LAST_POLL_MONO.get(ch, 0.0)
        if not force and (now < neg_until or (now - last_poll) < TS_MAX_AGE_SEC):
            return False
        CHANNEL_IN_FLIGHT.add(ch)
        CHANNEL_LAST_POLL_MONO[ch] = now
    TS_EXECUTOR.submit(_refresh_channel_ts_worker, ch)
    return True


def get_channel_timestamp_nonblocking(channel: str) -> int:
    ch = resolve_channel(channel)
    if not TS_POLL_THREAD_STARTED:
        ensure_continuous_ts_thread()
    trigger_channel_ts_refresh_async(ch, force=False)
    with STATE_LOCK:
        st = LAST_1080P_TS_STATE.get(ch)
        if st is not None:
            return int(st["current_ms"])  # type: ignore[arg-type]
    return int(time.time() * 1000)


def _continuous_1080p_ts_loop() -> None:
    while True:
        for ch in list(CHANNELS.keys()):
            trigger_channel_ts_refresh_async(ch, force=False)
            time.sleep(random.uniform(0.02, 0.06))
        time.sleep(TS_POLL_INTERVAL_SEC)


def ensure_continuous_ts_thread() -> None:
    global TS_POLL_THREAD_STARTED
    if TS_POLL_THREAD_STARTED:
        return
    with STATE_LOCK:
        if TS_POLL_THREAD_STARTED:
            return
        TS_POLL_THREAD_STARTED = True
        threading.Thread(target=_continuous_1080p_ts_loop, daemon=True, name="ts-1080p-poller").start()


def build_era_segment_url(channel: str, quality: str, ts_ms: int) -> str | None:
    base = get_era_base(channel)
    if not base:
        return None
    name = get_era_name(channel)
    q = quality if quality in QUALITY_MAP else "720p"
    return f"{base}{name}/{name}_{q}-{ts_ms}_era.ts"


def build_master_m3u8(channel: str) -> str:
    ch = resolve_channel(channel)
    lines = ["#EXTM3U", "#EXT-X-VERSION:3", "#EXT-X-INDEPENDENT-SEGMENTS"]
    for q, (res, bw, avg_bw) in QUALITY_MAP.items():
        lines.append(
            f"#EXT-X-STREAM-INF:PROGRAM-ID=4300,AVERAGE-BANDWIDTH={avg_bw},"
            f"BANDWIDTH={bw},NAME={q},RESOLUTION={res}"
        )
        lines.append(f"{ch}_{q}.m3u8")
    return "\n".join(lines) + "\n"


def get_master_and_variants(channel: str) -> tuple[str, dict[str, str]]:
    ch = resolve_channel(channel)
    master_url = str(CHANNELS[ch]["master_url"])
    now = time.monotonic()

    with STATE_LOCK:
        entry = MASTER_CACHE.get(ch)
        if entry is not None and entry["text"] is not None and now < float(entry["expires"]):  # type: ignore[arg-type]
            return str(entry["text"]), dict(entry["variants"])  # type: ignore[arg-type]

    master_text = fetch_text(master_url, timeout=POLL_HTTP_TIMEOUT)
    lines = [ln.strip() for ln in master_text.splitlines() if ln.strip()]
    variants: dict[str, str] = {}
    fallback_url: str | None = None
    master_base = master_url.rsplit("/", 1)[0] + "/"

    for quality, (res, _, _) in QUALITY_MAP.items():
        matched: str | None = None
        for i, line in enumerate(lines):
            if line.startswith("#EXT-X-STREAM-INF") and i + 1 < len(lines):
                cand = normalize_url(lines[i + 1], master_base)
                if fallback_url is None:
                    fallback_url = cand
                if f"RESOLUTION={res}" in line or f"NAME={quality}" in line:
                    matched = cand
                    break
        if matched is None and fallback_url is not None:
            matched = fallback_url
        if matched is not None:
            variants[quality] = matched

    with STATE_LOCK:
        MASTER_CACHE[ch] = {
            "expires": time.monotonic() + MASTER_TTL_SEC,
            "text": master_text,
            "variants": dict(variants),
        }
        for q, u in variants.items():
            VARIANT_LAST_GOOD_URL[(ch, q)] = u
    return master_text, variants


def _get_variant_cached_swr(channel: str, quality: str) -> tuple[str, str]:
    ch = resolve_channel(channel)
    key = f"var:{ch}:{quality}"
    cache_key = (ch, quality)

    with STATE_LOCK:
        last_url = VARIANT_LAST_GOOD_URL.get(cache_key)

    _, variants = get_master_and_variants(ch)
    variant_url = variants.get(quality) or last_url
    if not variant_url:
        raise ValueError(f"Varyant playlist bulunamadı: {ch} {quality}")

    now = time.monotonic()
    with STATE_LOCK:
        neg_until = NEG_CACHE.get(key, 0.0)
        cached = VARIANT_CACHE.get(cache_key)
        stale: str | None = None
        if cached is not None:
            expires_at, stored_at, val = cached
            if now < expires_at:
                VARIANT_LAST_GOOD_URL[cache_key] = variant_url
                return val, variant_url
            if (now - stored_at) <= STALE_MAX_SEC:
                stale = val
        if now < neg_until and stale is not None:
            return stale, variant_url
        if now < neg_until and stale is None:
            raise RuntimeError(f"cooldown active for {key}")
        already_running = key in IN_FLIGHT
        if not already_running:
            IN_FLIGHT.add(key)

    if already_running and stale is not None:
        return stale, variant_url

    def _refresh() -> None:
        try:
            raw = fetch_text(variant_url)
            ts = time.monotonic()
            with STATE_LOCK:
                VARIANT_CACHE[cache_key] = (ts + VARIANT_TTL_SEC, ts, raw)
                VARIANT_LAST_GOOD_URL[cache_key] = variant_url
                NEG_CACHE.pop(key, None)
            if quality == "1080p":
                _apply_1080p_manifest_timestamp(ch, raw)
        except Exception:
            with STATE_LOCK:
                NEG_CACHE[key] = time.monotonic() + NEG_COOLDOWN_SEC
        finally:
            with STATE_LOCK:
                IN_FLIGHT.discard(key)

    if stale is not None:
        TS_EXECUTOR.submit(_refresh)
        return stale, variant_url

    try:
        raw = fetch_text(variant_url)
        ts = time.monotonic()
        with STATE_LOCK:
            VARIANT_CACHE[cache_key] = (ts + VARIANT_TTL_SEC, ts, raw)
            VARIANT_LAST_GOOD_URL[cache_key] = variant_url
            NEG_CACHE.pop(key, None)
        if quality == "1080p":
            _apply_1080p_manifest_timestamp(ch, raw)
        return raw, variant_url
    except Exception:
        with STATE_LOCK:
            NEG_CACHE[key] = time.monotonic() + NEG_COOLDOWN_SEC
        raise
    finally:
        with STATE_LOCK:
            IN_FLIGHT.discard(key)


def to_decimal_dur(raw: str | Decimal | float) -> Decimal:
    return raw if isinstance(raw, Decimal) else Decimal(str(raw))


def clamp_slot_duration(dur: Decimal) -> Decimal:
    if dur < MIN_SECONDS:
        return MIN_SECONDS
    if dur > SLOT_SECONDS:
        return SLOT_SECONDS
    return dur


def dur_to_ms(dur: Decimal) -> int:
    return int((dur * Decimal(1000)).quantize(Decimal("1"), rounding=ROUND_HALF_UP))


def parse_pdt_ms(val: str) -> int | None:
    try:
        dt = datetime.fromisoformat(val.strip().replace("Z", "+00:00"))
        dt = dt.replace(tzinfo=timezone.utc) if dt.tzinfo is None else dt.astimezone(timezone.utc)
        delta = dt - EPOCH_ZERO
        return (delta.days * 86_400 + delta.seconds) * 1000 + (delta.microseconds // 1000)
    except ValueError:
        return None


def format_ms_pdt(total_ms: int) -> str:
    epoch_sec, rem_ms = divmod(total_ms, 1000)
    dt = datetime.fromtimestamp(epoch_sec, tz=timezone.utc)
    return f"{dt.strftime('%Y-%m-%dT%H:%M:%S')}.{rem_ms:03d}Z"


def parse_extinf(line: str) -> tuple[Decimal, str]:
    m = EXTINF_RE.match(line.strip())
    if not m:
        return SLOT_SECONDS, "no desc"
    dur = clamp_slot_duration(to_decimal_dur(m.group(1)))
    rest = (m.group(2) or "").strip()
    cleaned = ADV_PAIR_RE.sub("", rest)
    cleaned = re.sub(r"\s*,\s*", ",", cleaned).strip(" ,")
    desc = cleaned if cleaned else "no desc"
    if "no desc" not in desc:
        desc = f"{desc} no desc"
    return dur, desc


def format_extinf(dur: Decimal, desc: str) -> str:
    return f"#EXTINF:{clamp_slot_duration(dur):.6f}, {desc}"


def dedupe_consecutive_pdt(lines: list[str]) -> list[str]:
    out: list[str] = []
    last_pdt: str | None = None
    for line in lines:
        if line.startswith("#EXT-X-PROGRAM-DATE-TIME:"):
            if line == last_pdt:
                continue
            last_pdt = line
        elif line.startswith("#EXTINF:"):
            last_pdt = None
        out.append(line)
    return out


def collapse_adjacent_discontinuities(lines: list[str]) -> list[str]:
    out: list[str] = []
    prev_disc = False
    for line in lines:
        if DISCONT_RE.match(line.strip()):
            if prev_disc:
                continue
            prev_disc = True
            out.append("#EXT-X-DISCONTINUITY")
            continue
        if line.strip():
            prev_disc = False
        out.append(line)
    return out


def register_seq_urls(channel: str, quality: str, urls: list[str]) -> None:
    ch = resolve_channel(channel)
    with STATE_LOCK:
        for seq, url in enumerate(urls, start=1):
            key = (ch, quality, seq)
            SEQ_URL_MAP[key] = url
            SEQ_URL_MAP.move_to_end(key)
        while len(SEQ_URL_MAP) > MAX_SEQ_MAP:
            SEQ_URL_MAP.popitem(last=False)


def _detect_normal_step_ms(items: list[tuple[list[str], Decimal, str, str, int | None]]) -> int:
    timestamps: list[int] = []
    for _, _, _, seg_url, _ in items:
        if is_crea_url(seg_url):
            continue
        ts = extract_dash_ts(seg_url)
        if ts is not None and (not timestamps or ts != timestamps[-1]):
            timestamps.append(ts)

    diffs = [b - a for a, b in zip(timestamps, timestamps[1:]) if 0 < (b - a) <= 60_000]
    if not diffs:
        return SLOT_MS
    diffs.sort()
    return diffs[len(diffs) // 2]


def splice_variant_with_era(
    channel: str,
    quality: str,
    source_m3u8: str,
    source_base_url: str,
    max_segments: int = MAX_SEGMENTS,
    use_302_routes: bool = False,
) -> str:
    ch = resolve_channel(channel)
    src_lines = [ln.strip() for ln in source_m3u8.splitlines() if ln.strip()]

    header: list[str] = []
    items: list[tuple[list[str], Decimal, str, str, int | None]] = []
    pending_prefix: list[str] = []
    pending_pdt_ms: int | None = None
    current_extinf: tuple[Decimal, str] | None = None
    seen_segment = False

    for ln in src_lines:
        m_pdt = PDT_LINE_RE.match(ln)
        if m_pdt:
            parsed_ms = parse_pdt_ms(m_pdt.group(1))
            if parsed_ms is not None:
                pending_pdt_ms = parsed_ms
            continue
        if ln.startswith("#EXTINF:"):
            seen_segment = True
            current_extinf = parse_extinf(ln)
            continue
        if ln.startswith("#"):
            if not seen_segment:
                header.append(ln)
            else:
                pending_prefix.append(ln)
            continue
        if current_extinf is not None:
            full_url = normalize_url(ln, source_base_url)
            if not is_era_url(ch, full_url):
                dur, desc = current_extinf
                items.append((list(pending_prefix), dur, desc, full_url, pending_pdt_ms))
            pending_prefix = []
            pending_pdt_ms = None
            current_extinf = None

    if not items:
        with STATE_LOCK:
            last_rendered = VARIANT_LAST_RENDERED.get((ch, quality))
        if last_rendered:
            return last_rendered

    first_pdt_ms = next((it[4] for it in items if it[4] is not None), int(time.time() * 1000))
    step_ms = _detect_normal_step_ms(items)

    first_normal_idx = next((i for i, it in enumerate(items) if not is_crea_url(it[3])), None)
    if first_normal_idx is not None and first_normal_idx > 0:
        first_normal_ts = extract_dash_ts(items[first_normal_idx][3])
        if first_normal_ts is not None:
            target_ms = first_normal_ts - (first_normal_idx * step_ms)
        else:
            target_ms = get_channel_timestamp_nonblocking(ch)
    else:
        target_ms = get_channel_timestamp_nonblocking(ch)

    out: list[str] = list(header)
    cur_ms = first_pdt_ms
    prev_normal_dur: Decimal | None = None
    prev_normal_url: str = ""
    in_crea_block = False
    era_extinf_indices: list[int] = []

    for prefix, dur, desc, seg_url, pdt_ms in items:
        is_crea = is_crea_url(seg_url)

        if is_crea:
            if not in_crea_block:
                in_crea_block = True
                era_extinf_indices = []
                if not out or not DISCONT_RE.match(out[-1]):
                    out.append("#EXT-X-DISCONTINUITY")

                extracted_ts = extract_dash_ts(prev_normal_url) if prev_normal_url else None
                if prev_normal_dur is not None and MIN_SECONDS < prev_normal_dur < SLOT_SECONDS:
                    era_dur = SLOT_SECONDS - prev_normal_dur
                    if extracted_ts is not None:
                        target_ms = extracted_ts
                else:
                    era_dur = SLOT_SECONDS
                    if extracted_ts is not None:
                        target_ms = extracted_ts + step_ms
                    else:
                        target_ms += step_ms
            else:
                era_dur = SLOT_SECONDS
                target_ms += step_ms

            era_url = build_era_segment_url(ch, quality, target_ms) or seg_url
            out.append(f"#EXT-X-PROGRAM-DATE-TIME:{format_ms_pdt(cur_ms)}")
            out.append(format_extinf(era_dur, desc))
            era_extinf_indices.append(len(out) - 1)
            out.append(era_url)
            cur_ms += dur_to_ms(era_dur)
            continue

        if in_crea_block:
            # CREA bloğundan çıkışta normal segment < 10sn ise son ERA segmentinden çıkar
            if era_extinf_indices and MIN_SECONDS < dur < SLOT_SECONDS:
                _, last_era_desc = parse_extinf(out[era_extinf_indices[-1]])
                out[era_extinf_indices[-1]] = format_extinf(SLOT_SECONDS - dur, last_era_desc)
            in_crea_block = False
            era_extinf_indices = []
            out.append("#EXT-X-DISCONTINUITY")

        for tag in prefix:
            if not DISCONT_RE.match(tag) or tag not in out[-1:]:
                out.append(tag)

        out.append(f"#EXT-X-PROGRAM-DATE-TIME:{format_ms_pdt(cur_ms)}")
        out.append(format_extinf(dur, desc))
        out.append(seg_url)
        cur_ms += dur_to_ms(dur)

        prev_normal_dur = dur
        prev_normal_url = seg_url

    out = collapse_adjacent_discontinuities(dedupe_consecutive_pdt(out))

    max_dur = 10
    for ln in out:
        m = EXTINF_RE.match(ln)
        if m:
            max_dur = max(max_dur, math.ceil(float(m.group(1))))
    for i, ln in enumerate(out):
        m = TARGET_DUR_RE.match(ln)
        if m:
            out[i] = f"#EXT-X-TARGETDURATION:{max(int(m.group(1)), max_dur)}"

    if max_segments > 0:
        seg_positions = [i for i, ln in enumerate(out) if not ln.startswith("#")]
        if len(seg_positions) > max_segments:
            cut_pos = seg_positions[-max_segments]
            header_end = next((i for i, ln in enumerate(out) if ln.startswith("#EXTINF:")), len(out))
            out = dedupe_consecutive_pdt(out[:header_end] + out[cut_pos - 1 :])

    if use_302_routes:
        urls: list[str] = []
        rewritten: list[str] = []
        for ln in out:
            if not ln.startswith("#"):
                seq = len(urls) + 1
                urls.append(ln)
                rewritten.append(f"/{ch}/{ch}_{quality}_{seq}.ts?u={quote(ln, safe='')}")
            else:
                rewritten.append(ln)
        register_seq_urls(ch, quality, urls)
        out = rewritten

    rendered = "\n".join(out) + "\n"
    if any(not ln.startswith("#") for ln in out):
        with STATE_LOCK:
            VARIANT_LAST_RENDERED[(ch, quality)] = rendered
    return rendered


@app.route("/<channel>/timestamp.txt")
def channel_timestamp_txt(channel: str):
    if channel not in CHANNELS:
        abort(404)
    ts_ms = get_channel_timestamp_nonblocking(channel)
    return Response(
        f"{ts_ms}\n",
        mimetype="text/plain; charset=utf-8",
        headers={"Cache-Control": "no-store", "X-Content-Type-Options": "nosniff"},
    )


@app.route("/timestamp.txt")
def default_timestamp_txt():
    return channel_timestamp_txt("haberturktv")


@app.route("/<path:subpath>", methods=["OPTIONS"])
def cors_preflight(subpath: str):
    return Response("", status=204)


@app.route("/health")
def health():
    with STATE_LOCK:
        ts_map = {ch: int(info["current_ms"]) for ch, info in LAST_1080P_TS_STATE.items()}  # type: ignore[arg-type]
        return jsonify(
            status="ok",
            channels=list(CHANNELS.keys()),
            channel_timestamps_ms=ts_map,
            crea_state=CREA_STATE,
            in_flight_ts=list(CHANNEL_IN_FLIGHT),
            era_bases={k: get_era_base(k) for k in CHANNELS},
            variants_cached=[f"{k[0]}:{k[1]}" for k in VARIANT_CACHE.keys()],
            seq_map_size=len(SEQ_URL_MAP),
        )


@app.route("/master.m3u8")
def master_default():
    return Response(build_master_m3u8("haberturktv"), mimetype="application/vnd.apple.mpegurl")


@app.route("/<channel>/master.m3u8")
def master_channel(channel: str):
    if channel not in CHANNELS:
        abort(404)
    return Response(build_master_m3u8(channel), mimetype="application/vnd.apple.mpegurl")


@app.route("/haberturktv_<quality>.m3u8", methods=["GET", "POST"])
def variant_legacy(quality: str):
    return variant_channel("haberturktv", quality, "haberturktv")


@app.route("/showtv/<quality>.m3u8", methods=["GET", "POST"])
def showtv_short_variant(quality: str):
    return variant_channel("showtv", quality, "showtv")


@app.route("/showtv/showtv_<quality>.m3u8", methods=["GET", "POST"])
def showtv_named_variant(quality: str):
    return variant_channel("showtv", quality, "showtv")


@app.route("/<channel>/<ch_name>_<quality>.m3u8", methods=["GET", "POST"])
def variant_channel(channel: str, quality: str, ch_name: str | None = None):
    if channel not in CHANNELS or quality not in QUALITY_MAP:
        abort(404)

    raw_max = request.args.get("max_segments", "").strip()
    max_segments = int(raw_max) if raw_max.isdigit() else MAX_SEGMENTS
    use_302 = request.args.get("redirect") == "1"
    posted = request.get_data(as_text=True).strip() if request.method == "POST" else ""

    if posted:
        variant_base_url = str(CHANNELS[channel]["master_url"]).rsplit("/", 1)[0] + "/"
        if quality == "1080p":
            _apply_1080p_manifest_timestamp(channel, posted)
        rendered = splice_variant_with_era(channel, quality, posted, variant_base_url, max_segments, use_302)
        return Response(
            rendered,
            mimetype="application/vnd.apple.mpegurl",
            headers={"Cache-Control": "no-store", "X-Upstream-Source": "post"},
        )

    # 1) showtv için euromediacenter çekip re.sub ile istenen kaliteye çevir
    if channel == "showtv":
        try:
            ext_m3u8 = fetch_showtv_euromediacenter_for_quality(quality)
            if use_302:
                ext_m3u8 = splice_variant_with_era(
                    channel=channel,
                    quality=quality,
                    source_m3u8=ext_m3u8,
                    source_base_url=EURO_MEDIACENTER_SHOWTV_URL.rsplit("/", 1)[0] + "/",
                    max_segments=max_segments,
                    use_302_routes=True,
                )
            return Response(
                ext_m3u8,
                mimetype="application/vnd.apple.mpegurl",
                headers={
                    "Cache-Control": "no-store",
                    "X-Upstream-Source": f"euromediacenter_re_sub:{quality}",
                },
            )
        except Exception as exc:
            logger.warning("showtv euromediacenter başarısız (%s): %s", quality, exc)

    # 2) Diğer kanallar için paralel ERCdn taraması
    if channel != "showtv":
        ercdn_res = get_ercdn_variant_for_quality(channel, quality)
        if ercdn_res is not None:
            ercdn_m3u8, ercdn_tag = ercdn_res
            if use_302:
                ercdn_m3u8 = splice_variant_with_era(
                    channel=channel,
                    quality=quality,
                    source_m3u8=ercdn_m3u8,
                    source_base_url=get_era_base_dir(channel),
                    max_segments=max_segments,
                    use_302_routes=True,
                )
            return Response(
                ercdn_m3u8,
                mimetype="application/vnd.apple.mpegurl",
                headers={"Cache-Control": "no-store", "X-Upstream-Source": ercdn_tag},
            )

    # 3) Fallback: Daion + normal segment timestamp/farkına göre CREA ERA splice
    try:
        source_m3u8, variant_url = _get_variant_cached_swr(channel, quality)
        variant_base_url = variant_url.rsplit("/", 1)[0] + "/"
    except Exception as exc:
        with STATE_LOCK:
            last_rendered = VARIANT_LAST_RENDERED.get((channel, quality))
        if last_rendered:
            return Response(
                last_rendered,
                mimetype="application/vnd.apple.mpegurl",
                headers={"Cache-Control": "no-store", "X-Fallback-Rendered": "1"},
            )
        return Response(f"#EXTM3U\n#EXT-X-ERROR: {exc}\n", status=502)

    rendered = splice_variant_with_era(
        channel=channel,
        quality=quality,
        source_m3u8=source_m3u8,
        source_base_url=variant_base_url,
        max_segments=max_segments,
        use_302_routes=use_302,
    )
    return Response(
        rendered,
        mimetype="application/vnd.apple.mpegurl",
        headers={"Cache-Control": "no-store", "X-Upstream-Source": "daion_era_splice"},
    )


@app.route("/<channel>/<ch_name>_<quality>_<int:sequence>.ts")
def segment_redirect(channel: str, ch_name: str, quality: str, sequence: int):
    if channel not in CHANNELS or quality not in QUALITY_MAP:
        abort(404)
    target = request.args.get("u", "").strip()
    if not target:
        with STATE_LOCK:
            target = SEQ_URL_MAP.get((channel, quality, sequence), "")
    if not target.startswith(("http://", "https://")):
        abort(404)
    return redirect(target, code=302)


if __name__ == "__main__":
    ensure_continuous_ts_thread()
    port = int(os.environ.get("PORT", "5000"))
    app.run(host="0.0.0.0", port=port, debug=False, threaded=True)
