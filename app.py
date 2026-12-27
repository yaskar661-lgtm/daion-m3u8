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
        "era_slot_shift": 0,
        "era_skip_colliding_exit": True,
    },
    "tv8bucuk": {
        "master_url": (
            "https://tv8.daioncdn.net/tv8bucuk/tv8bucuk.m3u8"
            "?app=bf58ab52-4865-4c81-b223-26b41009801e&ce=3"
        ),
        "era_base": "https://rkhubpaomb.turknet.ercdn.net/fwjkgpasof/",
        "era_name": "tv8bucuk",
        "era_slot_shift": 0,
        "era_skip_colliding_exit": True,
    },
    "showtv": {
        "master_url": (
            "https://ciner.daioncdn.net/showtv/showtv.m3u8"
            "?ce=3&app=4bc856ef-4c68-4a94-bc87-37dfaaa66558&st=RBzhSuGauna0OGld-DJUVA&e=1664766175&tv=1"
        ),
        "era_base": "https://rmtftbjlne.turknet.ercdn.net/bpeytmnqyp/",
        "era_name": "showtv",
        "era_slot_shift": 0,
        "era_skip_colliding_exit": False,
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
        "era_slot_shift": 0,
        "era_skip_colliding_exit": True,
    },
    "bloomberght": {
        "master_url": (
            "https://ciner.daioncdn.net/bloomberght/bloomberght.m3u8"
            "?app=201b9556-b11c-4d92-b264-f21fd24e9aaf"
        ),
        "era_base": "https://rmtftbjlne.turknet.ercdn.net/bpeytmnqyp/",
        "era_name": "bloomberght",
        "era_slot_shift": 0,
        "era_skip_colliding_exit": True,
    },
    "htspor": {
        "master_url": (
            "https://ciner.daioncdn.net/ht-spor/ht-spor.m3u8"
            "?app=web"
        ),
        "era_base": "https://rmtftbjlne.turknet.ercdn.net/bpeytmnqyp/",
        "era_name": "ht-spor",
        "era_slot_shift": 0,
        "era_skip_colliding_exit": True,
    },
    "showturk": {
        "master_url": (
            "https://ciner.daioncdn.net/showturk/showturk.m3u8"
            "?app=web"
        ),
        "era_base": "https://rmtftbjlne.turknet.ercdn.net/bpeytmnqyp/",
        "era_name": "showturk",
        "era_slot_shift": 0,
        "era_skip_colliding_exit": False,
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
ONE_SEC_MS = 1_000
PLUS_1S_TOL_MS = 50
MAX_SEQ_MAP = 4096
MAX_JUMP_FILL_SLOTS = 16
MAX_MISSING_ERA_FILL_SLOTS = 6
ERA_WINDOW_INITIAL_SLOTS = 6
ERA_WINDOW_GROW_STEP = 2
ERA_WINDOW_HARD_CAP_SLOTS = 120
TAIL_NO_CREA_WINDOW = 2
SHIFT_LAST_ERA_ON_COLLISION = False
OVERWRITE_ERA_URL_ON_EXIT = False
SKIP_BACKWARD_EXIT_SEGMENTS = True
SKIP_COLLIDING_EXIT_SEGMENTS = True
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
SEG_MS_EPOCH_RE = re.compile(r"-(\d{10,})(?:_era)?\.ts$", re.IGNORECASE)
ERA_EPOCH_RE = re.compile(r"-(1\d{9,12})(?:_era)?\.ts(?:\?|$)", re.IGNORECASE)
URL_EPOCH_RE = re.compile(r"[-_](\d{10,})(?:_era)?\.ts(?:\?|$)", re.IGNORECASE)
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
VARIANT_RAW_CREA_MAP: dict[tuple[str, str], dict[str, object]] = {}
VARIANT_LAST_GOOD_URL: dict[tuple[str, str], str] = {}
VARIANT_LAST_RENDERED: dict[tuple[str, str], str] = {}
EXTERNAL_QUALITY_CACHE: dict[tuple[str, str], tuple[float, float, str]] = {}
ERA_PROBE_CACHE: dict[str, tuple[float, float, str, str]] = {}
ERA_PROBE_NEG_UNTIL: dict[str, float] = {}
ERA_PROBE_IN_FLIGHT: set[str] = set()
SEQ_URL_MAP: OrderedDict[tuple[str, str, int], str] = OrderedDict()

LAST_1080P_TS_STATE: dict[str, dict[str, object]] = {}
CREA_STATE: dict[str, dict[str, object]] = {}
CREA_BREAK_STATE: dict[str, dict[str, object]] = {}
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


def get_era_slot_shift(channel: str) -> int:
    ch = resolve_channel(channel)
    raw = CHANNELS[ch].get("era_slot_shift", 0)
    try:
        return int(raw)  # type: ignore[arg-type]
    except (TypeError, ValueError):
        return 0


def get_era_skip_colliding_exit(channel: str) -> bool:
    ch = resolve_channel(channel)
    raw = CHANNELS[ch].get("era_skip_colliding_exit", SKIP_COLLIDING_EXIT_SEGMENTS)
    return bool(raw)


def get_era_probe_order(channel: str) -> tuple[str, ...]:
    ch = resolve_channel(channel)
    if ch == "bloomberght":
        return BLOOMBERG_ERA_PROBE_ORDER
    return DEFAULT_ERA_PROBE_ORDER


def get_quality_override_url(channel: str, quality: str) -> str | None:
    ch = resolve_channel(channel)
    overrides = CHANNELS[ch].get("quality_source_overrides")
    if isinstance(overrides, dict):
        val = overrides.get(quality)
        if isinstance(val, str) and val.strip():
            return val.strip()
    return None


def is_crea_url(url: str) -> bool:
    return "crea" in url.lower()


def is_era_url(channel: str, url: str) -> bool:
    lowered = url.lower()
    if "_era.ts" in lowered:
        return True
    base = get_era_base(channel)
    if not base:
        return False
    return lowered.startswith(base.lower())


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


def _rewrite_m3u8_for_quality(
    m3u8_text: str,
    base_dir: str,
    target_quality: str,
    rewrite_quality: bool = True,
) -> str:
    out: list[str] = []
    for raw_line in m3u8_text.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        if line.startswith("#"):
            out.append(line)
            continue
        full_url = normalize_url(line, base_dir)
        if rewrite_quality:
            full_url = rewrite_quality_in_url(full_url, target_quality)
        out.append(full_url)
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


def _fetch_single_ercdn_candidate(
    channel: str,
    candidate_quality: str,
) -> tuple[str, str, str] | None:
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
            idx, q = future_to_q[fut]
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


def get_ercdn_variant_for_quality(
    channel: str,
    requested_quality: str,
) -> tuple[str, str] | None:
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
                rewritten = _rewrite_m3u8_for_quality(raw_text, era_base_dir, requested_quality, True)
                return rewritten, f"ercdn_probe_cache:{found_q}"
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
        rewritten = _rewrite_m3u8_for_quality(raw_text, era_base_dir, requested_quality, True)
        return rewritten, f"ercdn_probe_stale:{found_q}"

    if already_running:
        return None

    probed = _run_probe()
    if probed is None:
        return None
    found_q, _, raw_text = probed
    rewritten = _rewrite_m3u8_for_quality(raw_text, era_base_dir, requested_quality, True)
    return rewritten, f"ercdn_probe_live:{found_q}"


def _stable_1080p_url_from_channel(channel: str) -> str:
    ch = resolve_channel(channel)
    master_url = str(CHANNELS[ch]["master_url"])
    base, _, qs = master_url.partition("?")
    if base.endswith(".m3u8"):
        base = base[:-5] + "_1080p.m3u8"
    return f"{base}?{qs}" if qs else base


def _parse_raw_crea_flags(m3u8_text: str) -> dict[str, object]:
    seg_urls: list[str] = []
    crea_flags: list[bool] = []
    for line in m3u8_text.splitlines():
        s = line.strip()
        if s and not s.startswith("#"):
            seg_urls.append(s)
            crea_flags.append(is_crea_url(s))
    tail_flags = crea_flags[-TAIL_NO_CREA_WINDOW:] if crea_flags else []
    return {
        "has_any_crea": any(crea_flags),
        "tail_has_crea": any(tail_flags),
        "tail_no_crea": bool(tail_flags) and not any(tail_flags),
        "crea_count": sum(1 for f in crea_flags if f),
        "seg_count": len(seg_urls),
        "last_url": seg_urls[-1] if seg_urls else "",
    }


def _record_raw_crea_flags(channel: str, quality: str, raw_m3u8: str, is_fresh_source: bool) -> dict[str, object]:
    ch = resolve_channel(channel)
    key = (ch, quality)
    parsed = _parse_raw_crea_flags(raw_m3u8)
    with STATE_LOCK:
        prev = VARIANT_RAW_CREA_MAP.get(key)
        if is_fresh_source or prev is None:
            info = {
                **parsed,
                "updated_at": time.monotonic(),
                "trusted_raw": is_fresh_source,
            }
            VARIANT_RAW_CREA_MAP[key] = info
            return dict(info)
        merged = {
            **parsed,
            "updated_at": prev.get("updated_at", time.monotonic()),
            "trusted_raw": False,
        }
        VARIANT_RAW_CREA_MAP[key] = merged
        return dict(merged)


def fetch_stable_1080p_crea_status(channel: str, force: bool = True) -> dict[str, object]:
    ch = resolve_channel(channel)
    url = _stable_1080p_url_from_channel(ch)
    try:
        raw = fetch_text(url, timeout=POLL_HTTP_TIMEOUT)
        parsed = _parse_raw_crea_flags(raw)
        extracted_ms, _ = extract_last_ts_between_dash_and_ts(raw)
        return {
            "channel": ch,
            "url": url,
            "ok": True,
            "extracted_ms": extracted_ms or 0,
            **parsed,
        }
    except Exception as exc:
        logger.debug("Doğrudan 1080p CREA kontrolü başarısız (%s): %s", ch, exc)
        return {
            "channel": ch,
            "url": url,
            "ok": False,
            "has_any_crea": False,
            "tail_has_crea": False,
            "tail_no_crea": True,
            "crea_count": 0,
            "seg_count": 0,
            "last_url": "",
        }


def extract_last_ts_between_dash_and_ts(m3u8_text: str) -> tuple[int | None, str]:
    last_seg_line = ""
    for line in m3u8_text.splitlines():
        s = line.strip()
        if s and not s.startswith("#"):
            last_seg_line = s
    if not last_seg_line:
        return None, ""

    path_part = last_seg_line.split("?", 1)[0]
    m = SEG_MS_EPOCH_RE.search(path_part)
    if not m:
        return None, last_seg_line
    raw_val = int(m.group(1))
    ms_val = raw_val * 1000 if raw_val < 10**12 else raw_val
    return ms_val, last_seg_line


def _manifest_has_crea_only(m3u8_text: str) -> tuple[bool, str]:
    matched_url = ""
    for line in m3u8_text.splitlines():
        s = line.strip()
        if s and not s.startswith("#") and is_crea_url(s):
            matched_url = s
    return (bool(matched_url), matched_url)


def _apply_1080p_manifest_timestamp(channel: str, raw_m3u8: str) -> int:
    ch = resolve_channel(channel)
    extracted_ms, last_url = extract_last_ts_between_dash_and_ts(raw_m3u8)
    content_hash = hashlib.sha1(raw_m3u8.encode("utf-8", errors="ignore")).hexdigest()
    has_crea, matched_url = _manifest_has_crea_only(raw_m3u8)
    _record_raw_crea_flags(ch, "1080p", raw_m3u8, is_fresh_source=True)

    with STATE_LOCK:
        st = LAST_1080P_TS_STATE.get(ch)
        prev_current_ms = int(st["current_ms"]) if st is not None else 0  # type: ignore[arg-type]
        prev_hash = str(st["hash"]) if st is not None else ""
        base_ms = max(prev_current_ms, extracted_ms or 0)

        if has_crea:
            if content_hash != prev_hash or prev_current_ms == 0:
                new_ms = (base_ms + SLOT_MS) if base_ms > 0 else SLOT_MS
            else:
                new_ms = prev_current_ms + SLOT_MS
            if extracted_ms and (new_ms - extracted_ms) > MAX_TS_DRIFT_MS:
                new_ms = extracted_ms + SLOT_MS
        else:
            new_ms = base_ms if base_ms > 0 else prev_current_ms

        if extracted_ms is None and st is None:
            return 0

        LAST_1080P_TS_STATE[ch] = {
            "hash": content_hash,
            "last_extracted_ms": extracted_ms or (int(st["last_extracted_ms"]) if st is not None else 0),  # type: ignore[arg-type]
            "current_ms": new_ms,
            "last_url": last_url or (str(st["last_url"]) if st is not None else ""),
        }
        CREA_STATE[ch] = {
            "channel": ch,
            "quality": "1080p",
            "crea": has_crea,
            "matched_url": matched_url,
            "timestamp_ms": new_ms,
            "extracted_ms": extracted_ms or 0,
            "source": "manifest",
        }
        return new_ms


def check_crea_status(channel: str, quality: str = "1080", force_fetch: bool = False) -> dict[str, object]:
    ch = resolve_channel(channel)
    q_norm = "1080p" if quality in ("1080", "1080p") else (quality if quality in QUALITY_MAP else "1080p")
    now_mono = time.monotonic()

    stable_1080p = fetch_stable_1080p_crea_status(ch, force=True)
    raw_m3u8 = ""
    with STATE_LOCK:
        cached = VARIANT_CACHE.get((ch, q_norm))
        if cached is not None and not force_fetch:
            expires_at, _, val = cached
            if now_mono < expires_at and "#EXTINF:" in val:
                raw_m3u8 = val
        st = LAST_1080P_TS_STATE.get(ch)
        fallback_ms = int(st["current_ms"]) if st is not None else (int(time.time() * 1000) // SLOT_MS) * SLOT_MS

    if not raw_m3u8:
        if force_fetch:
            try:
                raw_m3u8, variant_url = _get_variant_cached_swr(ch, q_norm)
                if variant_url:
                    with STATE_LOCK:
                        VARIANT_LAST_GOOD_URL[(ch, q_norm)] = variant_url
            except Exception:
                has_crea_fb = bool(stable_1080p.get("has_any_crea", False)) if stable_1080p.get("ok") else False
                return {
                    "channel": ch,
                    "quality": q_norm,
                    "crea": has_crea_fb,
                    "matched_url": str(stable_1080p.get("last_url", "")),
                    "timestamp_ms": fallback_ms,
                    "stable_1080p": stable_1080p,
                    "source": "fallback",
                }
        else:
            trigger_channel_ts_refresh_async(ch, force=False)
            has_crea_seed = bool(stable_1080p.get("has_any_crea", False)) if stable_1080p.get("ok") else False
            return {
                "channel": ch,
                "quality": q_norm,
                "crea": has_crea_seed,
                "matched_url": str(stable_1080p.get("last_url", "")),
                "timestamp_ms": fallback_ms,
                "stable_1080p": stable_1080p,
                "source": "direct_1080p_seed",
            }

    has_crea_manifest, matched_url = _manifest_has_crea_only(raw_m3u8)
    has_crea = bool(stable_1080p.get("has_any_crea")) if stable_1080p.get("ok") else has_crea_manifest
    extracted_ms, last_url = extract_last_ts_between_dash_and_ts(raw_m3u8)
    content_hash = hashlib.sha1(raw_m3u8.encode("utf-8", errors="ignore")).hexdigest()

    with STATE_LOCK:
        st = LAST_1080P_TS_STATE.get(ch)
        prev_current_ms = int(st["current_ms"]) if st is not None else 0  # type: ignore[arg-type]
        prev_hash = str(st["hash"]) if st is not None else ""
        base_ms = max(prev_current_ms, extracted_ms or 0)

        if has_crea:
            if content_hash != prev_hash or prev_current_ms == 0:
                new_ms = (base_ms + SLOT_MS) if base_ms > 0 else SLOT_MS
            else:
                new_ms = prev_current_ms + SLOT_MS
            if extracted_ms and (new_ms - extracted_ms) > MAX_TS_DRIFT_MS:
                new_ms = extracted_ms + SLOT_MS
        else:
            new_ms = base_ms if base_ms > 0 else prev_current_ms

        LAST_1080P_TS_STATE[ch] = {
            "hash": content_hash,
            "last_extracted_ms": extracted_ms or (int(st["last_extracted_ms"]) if st is not None else 0),  # type: ignore[arg-type]
            "current_ms": new_ms,
            "last_url": last_url or (str(st["last_url"]) if st is not None else ""),
        }
        info: dict[str, object] = {
            "channel": ch,
            "quality": q_norm,
            "crea": has_crea,
            "matched_url": matched_url,
            "timestamp_ms": new_ms,
            "extracted_ms": extracted_ms or 0,
            "stable_1080p": stable_1080p,
            "source": "direct_1080p",
        }
        CREA_STATE[ch] = info
        return info


def _ensure_crea_break_budget(
    channel: str,
    raw_items: list[tuple[list[str], Decimal, str, str, int | None]],
    in_era_block: bool,
) -> dict[str, object]:
    ch = resolve_channel(channel)
    crea_indices = [i for i, it in enumerate(raw_items) if is_crea_url(it[3])]
    has_raw_crea = bool(crea_indices)
    first_crea_idx = crea_indices[0] if has_raw_crea else -1
    last_crea_idx = crea_indices[-1] if has_raw_crea else -1
    manifest_sig = (
        f"{first_crea_idx}:{last_crea_idx}:{len(crea_indices)}"
        if has_raw_crea
        else f"era_only:{len(raw_items)}"
    )

    with STATE_LOCK:
        st = CREA_BREAK_STATE.get(ch)
        prev_sig = str(st.get("sig", "")) if st else ""
        break_id = int(st.get("break_id", 0)) if st else 0

        if has_raw_crea and (not in_era_block or prev_sig != manifest_sig):
            break_id += 1
            budget = max(ERA_WINDOW_INITIAL_SLOTS, len(crea_indices) + ERA_WINDOW_GROW_STEP)
            st = {
                "break_id": break_id,
                "sig": manifest_sig,
                "crea_count": len(crea_indices),
                "budget": min(ERA_WINDOW_HARD_CAP_SLOTS, budget),
                "seen_in_break": 0,
            }
            CREA_BREAK_STATE[ch] = st
        elif st is None:
            st = {
                "break_id": 1,
                "sig": manifest_sig,
                "crea_count": len(crea_indices),
                "budget": ERA_WINDOW_INITIAL_SLOTS,
                "seen_in_break": 0,
            }
            CREA_BREAK_STATE[ch] = st
        elif has_raw_crea:
            st["sig"] = manifest_sig
            st["crea_count"] = len(crea_indices)
            target_budget = max(int(st.get("budget", ERA_WINDOW_INITIAL_SLOTS)), len(crea_indices) + 1)
            st["budget"] = min(ERA_WINDOW_HARD_CAP_SLOTS, target_budget)
        return dict(st)


def _bump_crea_break_budget(channel: str, seen_count: int) -> int:
    ch = resolve_channel(channel)
    with STATE_LOCK:
        st = CREA_BREAK_STATE.get(ch)
        if st is None:
            st = {
                "break_id": 1,
                "sig": "dynamic",
                "crea_count": 0,
                "budget": ERA_WINDOW_INITIAL_SLOTS,
                "seen_in_break": 0,
            }
            CREA_BREAK_STATE[ch] = st
        budget = int(st.get("budget", ERA_WINDOW_INITIAL_SLOTS))
        if seen_count >= budget:
            budget = min(ERA_WINDOW_HARD_CAP_SLOTS, seen_count + ERA_WINDOW_GROW_STEP)
            st["budget"] = budget
        st["seen_in_break"] = seen_count
        return budget


def _reset_crea_break_budget(channel: str) -> None:
    ch = resolve_channel(channel)
    with STATE_LOCK:
        st = CREA_BREAK_STATE.get(ch)
        next_id = (int(st.get("break_id", 0)) if st else 0) + 1
        CREA_BREAK_STATE[ch] = {
            "break_id": next_id,
            "sig": "",
            "crea_count": 0,
            "budget": ERA_WINDOW_INITIAL_SLOTS,
            "seen_in_break": 0,
        }


def _tail_has_no_crea(
    items: list[tuple[list[str], Decimal, str, str, int | None]],
    idx: int,
    stable_1080p_crea: bool | None = None,
    window: int = TAIL_NO_CREA_WINDOW,
) -> bool:
    if stable_1080p_crea is False:
        return True
    tail = items[idx : idx + max(1, window)]
    if not tail:
        return False
    return all(not is_crea_url(it[3]) for it in tail)


def _collect_missing_era_epochs(
    prev_era_ms: int | None,
    target_era_ms: int,
    emitted_era_epochs: set[int],
    max_slots: int = MAX_MISSING_ERA_FILL_SLOTS,
) -> list[int]:
    if prev_era_ms is None or prev_era_ms <= 0 or target_era_ms <= prev_era_ms:
        return []
    gap_ms = target_era_ms - prev_era_ms
    if gap_ms <= SLOT_MS:
        return []
    missing_count = (gap_ms // SLOT_MS) - 1
    if missing_count <= 0 or missing_count > max_slots:
        return []

    epochs: list[int] = []
    cur = prev_era_ms + SLOT_MS
    while cur < target_era_ms and len(epochs) < max_slots:
        if cur not in emitted_era_epochs:
            epochs.append(cur)
        cur += SLOT_MS
    return epochs


def _fallback_1080p_url(channel: str) -> str:
    return _stable_1080p_url_from_channel(channel)


def _refresh_channel_ts_worker(ch: str) -> None:
    lock = CHANNEL_POLL_LOCKS.get(ch)
    if lock is not None and not lock.acquire(blocking=False):
        return
    try:
        with STATE_LOCK:
            variant_url = VARIANT_LAST_GOOD_URL.get((ch, "1080p"))
            entry = MASTER_CACHE.get(ch)
            if not variant_url and entry is not None:
                variants_map = entry.get("variants")
                if isinstance(variants_map, dict):
                    variant_url = variants_map.get("1080p")

        if not variant_url:
            variant_url = _fallback_1080p_url(ch)
            TS_EXECUTOR.submit(get_master_and_variants, ch)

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
        if not force:
            if now < neg_until or (now - last_poll) < TS_MAX_AGE_SEC:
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

    return (int(time.time() * 1000) // SLOT_MS) * SLOT_MS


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
        t = threading.Thread(
            target=_continuous_1080p_ts_loop,
            daemon=True,
            name="ts-1080p-poller",
        )
        t.start()


def build_era_segment_url(
    channel: str,
    quality: str,
    seg_unix_by_ms: int | None = None,
) -> str | None:
    base = get_era_base(channel)
    if not base:
        return None
    name = get_era_name(channel)
    q = quality if quality in QUALITY_MAP else "720p"
    ts_ms = (
        seg_unix_by_ms
        if (seg_unix_by_ms is not None and seg_unix_by_ms > 0)
        else get_channel_timestamp_nonblocking(channel)
    )
    return f"{base}{name}/{name}_{q}-{ts_ms}_era.ts"


def extract_epoch_ms(seg_url: str, fallback_ms: int) -> int:
    m = ERA_EPOCH_RE.search(seg_url) or URL_EPOCH_RE.search(seg_url)
    if not m:
        return fallback_ms
    raw_digits = m.group(1)
    val = int(raw_digits)
    return val if len(raw_digits) >= 12 else val * 1000


def _is_plus_one_sec_jump(actual_ms: int | None, expected_ms: int | None) -> bool:
    if actual_ms is None or expected_ms is None:
        return False
    diff = actual_ms - expected_ms
    return (ONE_SEC_MS - PLUS_1S_TOL_MS) <= diff <= (ONE_SEC_MS + PLUS_1S_TOL_MS)


def resolve_first_era_duration(
    era_url: str,
    current_dur: Decimal,
    prev_era_epoch_ms: int | None,
    next_normal_dur: Decimal | None,
) -> tuple[Decimal, bool]:
    epoch_ms = extract_epoch_ms(era_url, fallback_ms=-1)
    needs_disc = False

    if prev_era_epoch_ms is not None and epoch_ms >= 0:
        if (epoch_ms - prev_era_epoch_ms) > SLOT_MS:
            needs_disc = True

    if next_normal_dur is not None and MIN_SECONDS < next_normal_dur < SLOT_SECONDS:
        expected = SLOT_SECONDS - next_normal_dur
        if abs(current_dur - expected) > Decimal("0.01"):
            return expected, needs_disc

    if current_dur <= MIN_SECONDS or current_dur > SLOT_SECONDS:
        return SLOT_SECONDS, True

    return current_dur, needs_disc


def build_master_m3u8(channel: str) -> str:
    ch = resolve_channel(channel)
    lines = [
        "#EXTM3U",
        "#EXT-X-VERSION:3",
        "#EXT-X-INDEPENDENT-SEGMENTS",
    ]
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

    try:
        master_text = fetch_text(master_url, timeout=POLL_HTTP_TIMEOUT)
    except requests.RequestException:
        with STATE_LOCK:
            entry = MASTER_CACHE.get(ch)
            if entry is not None and entry["text"] is not None:
                return str(entry["text"]), dict(entry["variants"])  # type: ignore[arg-type]
        raise

    lines = [line.strip() for line in master_text.splitlines() if line.strip()]
    variants: dict[str, str] = {}
    fallback_url: str | None = None
    master_base = master_url.rsplit("/", 1)[0] + "/"

    for quality, (res, _, _) in QUALITY_MAP.items():
        matched: str | None = None
        for i, line in enumerate(lines):
            if line.startswith("#EXT-X-STREAM-INF") and i + 1 < len(lines):
                candidate = normalize_url(lines[i + 1], master_base)
                if fallback_url is None:
                    fallback_url = candidate
                if f"RESOLUTION={res}" in line or f"NAME={quality}" in line:
                    matched = candidate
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
            _record_raw_crea_flags(ch, quality, raw, is_fresh_source=True)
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
        _record_raw_crea_flags(ch, quality, raw, is_fresh_source=True)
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
            IN_FLIGHT.discard(key)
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


def _shift_pdt_lines_from(out: list[str], start_idx: int, delta_ms: int) -> None:
    for i in range(max(0, start_idx), len(out)):
        m = PDT_LINE_RE.match(out[i])
        if m:
            cur_pdt = parse_pdt_ms(m.group(1))
            if cur_pdt is not None:
                out[i] = f"#EXT-X-PROGRAM-DATE-TIME:{format_ms_pdt(cur_pdt + delta_ms)}"


def _recompute_pdt_from_extinf(
    lines: list[str],
    start_ms: int,
    channel: str = "haberturktv",
    quality: str = "1080p",
) -> list[str]:
    cur = start_ms
    last_emitted_ms: int | None = None
    out: list[str] = []
    pending_pdt_idx: int | None = None
    pending_pdt_val: int | None = None

    for ln in lines:
        m_pdt = PDT_LINE_RE.match(ln)
        if m_pdt:
            parsed_ms = parse_pdt_ms(m_pdt.group(1))
            if parsed_ms is not None:
                if pending_pdt_idx is None:
                    cur = parsed_ms if last_emitted_ms is None else max(parsed_ms, last_emitted_ms)
                    out.append(f"#EXT-X-PROGRAM-DATE-TIME:{format_ms_pdt(cur)}")
                    pending_pdt_idx = len(out) - 1
                    pending_pdt_val = cur
                else:
                    val = parsed_ms if last_emitted_ms is None else max(parsed_ms, last_emitted_ms)
                    out[pending_pdt_idx] = f"#EXT-X-PROGRAM-DATE-TIME:{format_ms_pdt(val)}"
                    pending_pdt_val = val
            continue

        m = EXTINF_RE.match(ln)
        if m:
            if pending_pdt_idx is not None and pending_pdt_val is not None:
                if last_emitted_ms is not None and pending_pdt_val < last_emitted_ms:
                    pending_pdt_val = last_emitted_ms
                out[pending_pdt_idx] = f"#EXT-X-PROGRAM-DATE-TIME:{format_ms_pdt(pending_pdt_val)}"
                cur = pending_pdt_val
                pending_pdt_idx = None
                pending_pdt_val = None
            else:
                if last_emitted_ms is not None and cur < last_emitted_ms:
                    cur = last_emitted_ms
                out.append(f"#EXT-X-PROGRAM-DATE-TIME:{format_ms_pdt(cur)}")
            last_emitted_ms = cur
            out.append(ln)
            cur += dur_to_ms(clamp_slot_duration(to_decimal_dur(m.group(1))))
            continue

        out.append(ln)
    return out


def _verify_exit_pdt_alignment(channel: str, quality: str, lines: list[str]) -> None:
    prev_pdt_ms: int | None = None
    prev_dur_ms: int | None = None
    prev_was_era = False
    for i, ln in enumerate(lines):
        m_pdt = PDT_LINE_RE.match(ln)
        if m_pdt:
            pdt_ms = parse_pdt_ms(m_pdt.group(1))
            m_ext = EXTINF_RE.match(lines[i + 1]) if i + 1 < len(lines) else None
            url = lines[i + 2] if i + 2 < len(lines) else ""
            if pdt_ms is not None and m_ext is not None:
                dur = clamp_slot_duration(to_decimal_dur(m_ext.group(1)))
                dur_ms = dur_to_ms(dur)
                if prev_was_era and prev_pdt_ms is not None and prev_dur_ms is not None:
                    expected_ms = prev_pdt_ms + prev_dur_ms
                    drift_ms = abs(pdt_ms - expected_ms)
                    if drift_ms > 1:
                        logger.warning(
                            "Çıkış PDT sapması (%s %s): beklenen=%s gelen=%s fark=%sms url=%s",
                            channel,
                            quality,
                            format_ms_pdt(expected_ms),
                            format_ms_pdt(pdt_ms),
                            drift_ms,
                            url,
                        )
                prev_pdt_ms = pdt_ms
                prev_dur_ms = dur_ms
                prev_was_era = is_era_url(channel, url)


def _append_era_segment(
    out: list[str],
    channel: str,
    quality: str,
    epoch_ms: int,
    dur: Decimal,
    desc: str,
    cur_ms: int,
    fallback_url: str,
    era_extinf_indices: list[int],
    era_url_indices: list[int],
    era_pdt_indices: list[int],
    era_block_epochs: list[int],
    emitted_era_epochs: set[int],
) -> int:
    era_url = build_era_segment_url(channel, quality, epoch_ms)
    chosen_url = era_url if era_url else fallback_url
    out.append(f"#EXT-X-PROGRAM-DATE-TIME:{format_ms_pdt(cur_ms)}")
    era_pdt_indices.append(len(out) - 1)
    out.append(format_extinf(dur, desc))
    era_extinf_indices.append(len(out) - 1)
    out.append(chosen_url)
    era_url_indices.append(len(out) - 1)
    era_block_epochs.append(epoch_ms)
    emitted_era_epochs.add(epoch_ms)
    return cur_ms + dur_to_ms(clamp_slot_duration(dur))


def splice_variant_with_era(
    channel: str,
    quality: str,
    source_m3u8: str,
    source_base_url: str,
    max_segments: int = MAX_SEGMENTS,
    use_302_routes: bool = False,
    skip_bad_exit: bool = True,
    is_fresh_source: bool = True,
) -> str:
    ch = resolve_channel(channel)
    slot_shift = get_era_slot_shift(ch)
    skip_colliding_exit = get_era_skip_colliding_exit(ch)
    src_lines = [ln.strip() for ln in source_m3u8.splitlines() if ln.strip()]

    _record_raw_crea_flags(ch, quality, source_m3u8, is_fresh_source=is_fresh_source)
    direct_1080p = fetch_stable_1080p_crea_status(ch, force=True)
    has_source_crea = any(is_crea_url(ln) for ln in src_lines if ln and not ln.startswith("#"))

    has_live_crea: bool = (
        bool(direct_1080p.get("has_any_crea"))
        if direct_1080p.get("ok")
        else has_source_crea
    )
    stable_1080p_crea = has_live_crea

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
            dur, desc = parse_extinf(ln)
            current_extinf = (dur, desc)
            continue
        if ln.startswith("#"):
            if not seen_segment:
                header.append(ln)
            else:
                pending_prefix.append(ln)
            continue
        if current_extinf is not None:
            full_url = normalize_url(ln, source_base_url)
            dur, desc = current_extinf
            items.append((list(pending_prefix), dur, desc, full_url, pending_pdt_ms))
            pending_prefix = []
            pending_pdt_ms = None
            current_extinf = None

    if not items:
        with STATE_LOCK:
            last_rendered = VARIANT_LAST_RENDERED.get((ch, quality))
        if last_rendered and any(not ln.startswith("#") for ln in last_rendered.splitlines()):
            return last_rendered

    if not has_live_crea:
        _reset_crea_break_budget(ch)
        out_normal: list[str] = list(header)
        first_pdt_ms = next((it[4] for it in items if it[4] is not None), int(time.time() * 1000))
        cur_ms = first_pdt_ms
        normal_seg_count = 0

        for prefix, raw_dur, desc, seg_url, pdt_ms in items:
            if is_era_url(ch, seg_url):
                continue
            dur = clamp_slot_duration(raw_dur)
            for tag in prefix:
                if not DISCONT_RE.match(tag) or tag not in out_normal[-1:]:
                    out_normal.append(tag)
            seg_start_ms = pdt_ms if pdt_ms is not None else cur_ms
            out_normal.append(f"#EXT-X-PROGRAM-DATE-TIME:{format_ms_pdt(seg_start_ms)}")
            out_normal.append(format_extinf(dur, desc))
            out_normal.append(seg_url)
            cur_ms = seg_start_ms + dur_to_ms(dur)
            normal_seg_count += 1

        out_normal = collapse_adjacent_discontinuities(dedupe_consecutive_pdt(out_normal))
        if max_segments > 0 and normal_seg_count > 0:
            seg_positions = [i for i, ln in enumerate(out_normal) if not ln.startswith("#")]
            if len(seg_positions) > max_segments:
                cut_pos = seg_positions[-max_segments]
                header_end = next((i for i, ln in enumerate(out_normal) if ln.startswith("#EXTINF:")), len(out_normal))
                out_normal = dedupe_consecutive_pdt(out_normal[:header_end] + out_normal[cut_pos - 1 :])

        rendered_normal = "\n".join(out_normal) + "\n"
        if normal_seg_count > 0:
            with STATE_LOCK:
                VARIANT_LAST_RENDERED[(ch, quality)] = rendered_normal
            return rendered_normal

        with STATE_LOCK:
            last_rendered = VARIANT_LAST_RENDERED.get((ch, quality))
        if last_rendered and any(not ln.startswith("#") for ln in last_rendered.splitlines()):
            return last_rendered
        return rendered_normal

    first_pdt_ms = next((it[4] for it in items if it[4] is not None), int(time.time() * 1000))
    seg_unix_by_ms = get_channel_timestamp_nonblocking(ch)

    out: list[str] = list(header)
    cur_ms: int = first_pdt_ms
    last_normal_ms: int | None = None
    last_normal_dur: Decimal | None = None
    last_normal_end_ms: int | None = None
    last_was_normal = False
    last_era_ms: int | None = None
    in_era_block = False
    era_consecutive_count = 0
    pending_exit_disc = False
    era_extinf_indices: list[int] = []
    era_url_indices: list[int] = []
    era_pdt_indices: list[int] = []
    era_block_epochs: list[int] = []
    emitted_era_epochs: set[int] = set()

    break_state = _ensure_crea_break_budget(ch, items, in_era_block=False)
    break_budget = int(break_state.get("budget", ERA_WINDOW_INITIAL_SLOTS))

    for idx, (prefix, raw_dur, desc, seg_url, pdt_ms) in enumerate(items):
        dur = clamp_slot_duration(raw_dur)
        dur_ms = dur_to_ms(dur)
        next_normal_dur: Decimal | None = None
        for _, nxt_dur, _, nxt_url, _ in items[idx + 1 :]:
            if not is_crea_url(nxt_url) and not is_era_url(ch, nxt_url):
                next_normal_dur = clamp_slot_duration(nxt_dur)
                break

        raw_is_crea = is_crea_url(seg_url)
        raw_is_era = is_era_url(ch, seg_url)
        tail_no_crea = _tail_has_no_crea(items, idx, stable_1080p_crea=stable_1080p_crea)

        force_exit_from_era = (
            in_era_block
            and raw_is_era
            and not raw_is_crea
            and (
                (not stable_1080p_crea)
                or (MIN_SECONDS < dur < SLOT_SECONDS and tail_no_crea)
                or (
                    era_consecutive_count >= break_budget
                    and (
                        (MIN_SECONDS < dur < SLOT_SECONDS and era_consecutive_count >= 2)
                        or (not stable_1080p_crea and era_consecutive_count >= ERA_WINDOW_INITIAL_SLOTS)
                    )
                )
            )
        )

        if (raw_is_crea or (raw_is_era and stable_1080p_crea)) and not force_exit_from_era:
            if not in_era_block and raw_is_crea:
                break_state = _ensure_crea_break_budget(ch, items[idx:], in_era_block=False)
                break_budget = int(break_state.get("budget", ERA_WINDOW_INITIAL_SLOTS))
                era_consecutive_count = 0

            era_consecutive_count += 1
            break_budget = _bump_crea_break_budget(ch, era_consecutive_count)
            pending_exit_disc = False
            is_crea = raw_is_crea
            raw_era_ms = extract_epoch_ms(seg_url, fallback_ms=seg_unix_by_ms)
            fill_epochs: list[int] = []
            need_jump_disc = False

            if not in_era_block:
                era_extinf_indices = []
                era_url_indices = []
                era_pdt_indices = []
                era_block_epochs = []

                if raw_era_ms > 0:
                    aligned_raw_ms = (raw_era_ms // SLOT_MS) * SLOT_MS
                    next_era_ms = ((aligned_raw_ms // SLOT_MS) + slot_shift) * SLOT_MS
                else:
                    base_ts_ms = seg_unix_by_ms if seg_unix_by_ms > 0 else 0
                    extra_slot = 1 if (last_normal_dur is not None and last_normal_dur == SLOT_SECONDS) else 0
                    next_era_ms = max(0, ((base_ts_ms // SLOT_MS) + slot_shift + extra_slot) * SLOT_MS)

                if next_era_ms in emitted_era_epochs:
                    next_era_ms = max(emitted_era_epochs) + SLOT_MS
                effective_dur = SLOT_SECONDS if is_crea else dur
            else:
                effective_dur = SLOT_SECONDS if is_crea else dur
                expected_ms = (last_era_ms or raw_era_ms) + SLOT_MS
                aligned_raw_ms = (raw_era_ms // SLOT_MS) * SLOT_MS if raw_era_ms > 0 else expected_ms

                if aligned_raw_ms > expected_ms:
                    jump_slots = (aligned_raw_ms - last_era_ms) // SLOT_MS if last_era_ms is not None else 0
                    if 1 <= jump_slots <= MAX_JUMP_FILL_SLOTS and last_era_ms is not None:
                        cur_fill = last_era_ms + SLOT_MS
                        while cur_fill < aligned_raw_ms:
                            if cur_fill not in emitted_era_epochs:
                                fill_epochs.append(cur_fill)
                            cur_fill += SLOT_MS
                        next_era_ms = aligned_raw_ms
                    else:
                        next_era_ms = expected_ms
                else:
                    next_era_ms = expected_ms

            if (
                not in_era_block
                and last_normal_dur is not None
                and MIN_SECONDS < last_normal_dur < SLOT_SECONDS
                and last_normal_end_ms is not None
            ):
                candidate_pdt_ms = pdt_ms if pdt_ms is not None else cur_ms
                if _is_plus_one_sec_jump(candidate_pdt_ms, last_normal_end_ms):
                    cur_ms = candidate_pdt_ms - ONE_SEC_MS

            if not era_url_indices and raw_is_era:
                resolved_dur, first_era_disc = resolve_first_era_duration(
                    era_url=seg_url,
                    current_dur=effective_dur,
                    prev_era_epoch_ms=last_era_ms,
                    next_normal_dur=next_normal_dur,
                )
                effective_dur = resolved_dur
                if first_era_disc:
                    need_jump_disc = True

            need_entry_disc = (not in_era_block and last_was_normal) or need_jump_disc

            prefix_iter = [t for t in prefix if not DISCONT_RE.match(t)] if is_crea else prefix
            for tag in prefix_iter:
                if not DISCONT_RE.match(tag) or tag not in out[-1:]:
                    out.append(tag)
            if need_entry_disc and (not out or not DISCONT_RE.match(out[-1])):
                out.append("#EXT-X-DISCONTINUITY")

            partial_epoch_ms: int | None = None
            if (
                not in_era_block
                and last_normal_dur is not None
                and MIN_SECONDS < last_normal_dur < SLOT_SECONDS
            ):
                partial_dur = SLOT_SECONDS - last_normal_dur
                partial_epoch_ms = (
                    (last_normal_ms // SLOT_MS) * SLOT_MS
                    if last_normal_ms is not None
                    else max(0, next_era_ms - SLOT_MS)
                )
                if partial_epoch_ms not in emitted_era_epochs:
                    cur_ms = _append_era_segment(
                        out=out,
                        channel=ch,
                        quality=quality,
                        epoch_ms=partial_epoch_ms,
                        dur=partial_dur,
                        desc=desc,
                        cur_ms=cur_ms,
                        fallback_url=seg_url,
                        era_extinf_indices=era_extinf_indices,
                        era_url_indices=era_url_indices,
                        era_pdt_indices=era_pdt_indices,
                        era_block_epochs=era_block_epochs,
                        emitted_era_epochs=emitted_era_epochs,
                    )
                    last_era_ms = partial_epoch_ms
                    if next_era_ms <= partial_epoch_ms or (next_era_ms - partial_epoch_ms) > SLOT_MS:
                        next_era_ms = partial_epoch_ms + SLOT_MS

            if not fill_epochs and last_era_ms is not None and next_era_ms > last_era_ms + SLOT_MS:
                fill_epochs = _collect_missing_era_epochs(
                    prev_era_ms=last_era_ms,
                    target_era_ms=next_era_ms,
                    emitted_era_epochs=emitted_era_epochs,
                )

            for fill_ms in fill_epochs:
                cur_ms = _append_era_segment(
                    out=out,
                    channel=ch,
                    quality=quality,
                    epoch_ms=fill_ms,
                    dur=SLOT_SECONDS,
                    desc=desc,
                    cur_ms=cur_ms,
                    fallback_url=seg_url,
                    era_extinf_indices=era_extinf_indices,
                    era_url_indices=era_url_indices,
                    era_pdt_indices=era_pdt_indices,
                    era_block_epochs=era_block_epochs,
                    emitted_era_epochs=emitted_era_epochs,
                )

            cur_ms = _append_era_segment(
                out=out,
                channel=ch,
                quality=quality,
                epoch_ms=next_era_ms,
                dur=effective_dur,
                desc=desc,
                cur_ms=cur_ms,
                fallback_url=seg_url,
                era_extinf_indices=era_extinf_indices,
                era_url_indices=era_url_indices,
                era_pdt_indices=era_pdt_indices,
                era_block_epochs=era_block_epochs,
                emitted_era_epochs=emitted_era_epochs,
            )

            last_era_ms = next_era_ms
            in_era_block = True
            last_was_normal = False
            continue

        era_consecutive_count = 0
        normal_epoch_ms = extract_epoch_ms(seg_url, fallback_ms=cur_ms)
        emit_exit_disc = pending_exit_disc or force_exit_from_era
        pending_exit_disc = False

        if in_era_block and last_era_ms is not None:
            _reset_crea_break_budget(ch)
            break_budget = ERA_WINDOW_INITIAL_SLOTS

            is_zero_exit = dur == MIN_SECONDS
            is_short_exit = MIN_SECONDS < dur < SLOT_SECONDS

            if is_short_exit and era_pdt_indices:
                last_era_pdt_idx = era_pdt_indices[-1]
                last_era_pdt_ms = parse_pdt_ms(out[last_era_pdt_idx].split(":", 1)[1])
                last_era_dur, _ = parse_extinf(out[era_extinf_indices[-1]])
                expected_exit_ms = (
                    last_era_pdt_ms + dur_to_ms(last_era_dur)
                    if last_era_pdt_ms is not None
                    else None
                )
                candidate_exit_ms = pdt_ms if pdt_ms is not None else cur_ms
                if _is_plus_one_sec_jump(candidate_exit_ms, expected_exit_ms):
                    _shift_pdt_lines_from(out, last_era_pdt_idx, -ONE_SEC_MS)
                    cur_ms -= ONE_SEC_MS

                if era_extinf_indices:
                    _, desc_last = parse_extinf(out[era_extinf_indices[-1]])
                    out[era_extinf_indices[-1]] = format_extinf(SLOT_SECONDS - dur, desc_last)

            prev_epoch = era_block_epochs[-2] if len(era_block_epochs) >= 2 else None
            gap_ms = normal_epoch_ms - last_era_ms
            out_of_order = normal_epoch_ms < last_era_ms
            has_collision = gap_ms == 0

            if has_collision and SHIFT_LAST_ERA_ON_COLLISION and era_url_indices:
                shifted_ms = max(0, last_era_ms - SLOT_MS)
                if (prev_epoch is None or shifted_ms != prev_epoch) and shifted_ms not in emitted_era_epochs:
                    shifted_url = build_era_segment_url(ch, quality, shifted_ms)
                    if shifted_url:
                        out[era_url_indices[-1]] = shifted_url
                        era_block_epochs[-1] = shifted_ms
                        emitted_era_epochs.add(shifted_ms)
                        last_era_ms = shifted_ms
                        gap_ms = normal_epoch_ms - last_era_ms
                        out_of_order = normal_epoch_ms < last_era_ms
                        has_collision = gap_ms == 0

            should_skip_exit = skip_bad_exit and not force_exit_from_era and (
                (SKIP_BACKWARD_EXIT_SEGMENTS and out_of_order)
                or (skip_colliding_exit and has_collision)
            )

            if should_skip_exit:
                logger.warning(
                    "Çakışan/geriye düşen çıkış segmenti atlandı (%s %s): normal=%s vs last_era=%s",
                    ch,
                    quality,
                    normal_epoch_ms,
                    last_era_ms,
                )
                pending_exit_disc = is_zero_exit or has_collision or out_of_order or gap_ms > SLOT_MS
                last_was_normal = False
                continue

            if emit_exit_disc or is_zero_exit or has_collision or out_of_order or gap_ms > SLOT_MS:
                out.append("#EXT-X-DISCONTINUITY")

            in_era_block = False
            last_era_ms = None
            era_extinf_indices = []
            era_url_indices = []
            era_pdt_indices = []
            era_block_epochs = []

        last_normal_ms = normal_epoch_ms
        last_normal_dur = dur
        last_was_normal = True

        for tag in prefix:
            if not DISCONT_RE.match(tag) or tag not in out[-1:]:
                out.append(tag)
        if emit_exit_disc and (not out or not DISCONT_RE.match(out[-1])):
            out.append("#EXT-X-DISCONTINUITY")

        out.append(f"#EXT-X-PROGRAM-DATE-TIME:{format_ms_pdt(cur_ms)}")
        out.append(format_extinf(dur, desc))
        out.append(seg_url)
        cur_ms += dur_ms
        last_normal_end_ms = cur_ms

    out = collapse_adjacent_discontinuities(dedupe_consecutive_pdt(out))
    out = _recompute_pdt_from_extinf(out, first_pdt_ms, channel=ch, quality=quality)
    _verify_exit_pdt_alignment(ch, quality, out)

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


@app.route("/crea-status")
def crea_status_route():
    raw_ch = request.args.get("ch", "haberturktv")
    if raw_ch not in CHANNELS:
        abort(404)
    quality = request.args.get("quality", "1080").strip()
    force_fetch = request.args.get("refresh") == "1"
    data = check_crea_status(raw_ch, quality=quality, force_fetch=force_fetch)
    return jsonify(data)


@app.route("/<channel>/timestamp.txt")
def channel_timestamp_txt(channel: str):
    if channel not in CHANNELS:
        abort(404)
    if not TS_POLL_THREAD_STARTED:
        ensure_continuous_ts_thread()

    status = check_crea_status(channel, quality="1080", force_fetch=False)
    ts_ms = int(status["timestamp_ms"])  # type: ignore[arg-type]

    if status.get("crea"):
        trigger_channel_ts_refresh_async(channel, force=False)

    return Response(
        f"{ts_ms}\n",
        mimetype="text/plain; charset=utf-8",
        headers={
            "Cache-Control": "no-store",
            "X-Content-Type-Options": "nosniff",
            "X-Crea-Active": "1" if status.get("crea") else "0",
        },
    )


@app.route("/timestamp.txt")
def default_timestamp_txt():
    return channel_timestamp_txt("haberturktv")


@app.route("/<path:subpath>", methods=["OPTIONS"])
def cors_preflight(subpath: str):
    return Response("", status=204)


@app.route("/health")
def health():
    if not TS_POLL_THREAD_STARTED:
        ensure_continuous_ts_thread()
    with STATE_LOCK:
        ts_map = {
            ch: int(info["current_ms"])  # type: ignore[arg-type]
            for ch, info in LAST_1080P_TS_STATE.items()
        }
        return jsonify(
            status="ok",
            channels=list(CHANNELS.keys()),
            channel_timestamps_ms=ts_map,
            crea_state=CREA_STATE,
            crea_break_state=CREA_BREAK_STATE,
            direct_1080p_crea_mode=True,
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
    skip_bad_exit = request.args.get("skip_bad_exit", "1") != "0"
    posted = request.get_data(as_text=True).strip() if request.method == "POST" else ""
    is_fresh_source = bool(posted)

    if posted:
        source_m3u8 = posted
        variant_base_url = str(CHANNELS[channel]["master_url"]).rsplit("/", 1)[0] + "/"
        _record_raw_crea_flags(channel, quality, source_m3u8, is_fresh_source=True)
        if quality == "1080p":
            _apply_1080p_manifest_timestamp(channel, source_m3u8)
        rendered = splice_variant_with_era(
            channel=channel,
            quality=quality,
            source_m3u8=source_m3u8,
            source_base_url=variant_base_url,
            max_segments=max_segments,
            use_302_routes=use_302,
            skip_bad_exit=skip_bad_exit,
            is_fresh_source=True,
        )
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
                    skip_bad_exit=skip_bad_exit,
                    is_fresh_source=True,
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

    # 2) showtv dışındaki kanallar için paralel ERCdn taraması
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
                    skip_bad_exit=skip_bad_exit,
                    is_fresh_source=True,
                )
            return Response(
                ercdn_m3u8,
                mimetype="application/vnd.apple.mpegurl",
                headers={"Cache-Control": "no-store", "X-Upstream-Source": ercdn_tag},
            )

    # 3) Fallback: daioncdn + CREA anında ERA splice
    try:
        source_m3u8, variant_url = _get_variant_cached_swr(channel, quality)
        variant_base_url = variant_url.rsplit("/", 1)[0] + "/"
    except Exception as exc:
        with STATE_LOCK:
            last_rendered = VARIANT_LAST_RENDERED.get((channel, quality))
        if last_rendered and any(not ln.startswith("#") for ln in last_rendered.splitlines()):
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
        skip_bad_exit=skip_bad_exit,
        is_fresh_source=is_fresh_source,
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
