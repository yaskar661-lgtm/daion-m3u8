from __future__ import annotations

from collections import OrderedDict
from datetime import datetime, timezone
from decimal import Decimal, ROUND_HALF_UP
import logging
import math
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
    },
    "tv8bucuk": {
        "master_url": (
            "https://tv8.daioncdn.net/tv8bucuk/tv8bucuk.m3u8"
            "?app=bf58ab52-4865-4c81-b223-26b41009801e&ce=3"
        ),
        "era_base": "https://rkhubpaomb.turknet.ercdn.net/fwjkgpasof/",
        "era_name": "tv8bucuk",
        "era_slot_shift": 0,
    },
    "showtv": {
        "master_url": (
            "https://ciner.daioncdn.net/showtv/showtv.m3u8"
            "?ce=3&app=4bc856ef-4c68-4a94-bc87-37dfaaa66558&st=RBzhSuGauna0OGld-DJUVA&e=1664766175&tv=1"
        ),
        "era_base": "https://rmtftbjlne.turknet.ercdn.net/bpeytmnqyp/",
        "era_name": "showtv",
        "era_slot_shift": 0,
    },
    "haberturktv": {
        "master_url": (
            "https://ciner.daioncdn.net/haberturktv/haberturktv.m3u8"
            "?app=c98ab0b0-50cc-495b-bb37-778e91f5ff5b&ce=3"
        ),
        "era_base": "https://rmtftbjlne.turknet.ercdn.net/bpeytmnqyp/",
        "era_name": "haberturktv",
        "era_slot_shift": 0,
    },
    "bloomberght": {
        "master_url": (
            "https://ciner.daioncdn.net/bloomberght/bloomberght.m3u8"
            "?app=201b9556-b11c-4d92-b264-f21fd24e9aaf"
        ),
        "era_base": "https://rmtftbjlne.turknet.ercdn.net/bpeytmnqyp/",
        "era_name": "bloomberght",
        "era_slot_shift": 0,
    },
    "htspor": {
        "master_url": (
            "https://ciner.daioncdn.net/ht-spor/ht-spor.m3u8"
            "?app=web"
        ),
        "era_base": "https://rmtftbjlne.turknet.ercdn.net/bpeytmnqyp/",
        "era_name": "ht-spor",
        "era_slot_shift": 0,
    },
    "showturk": {
        "master_url": (
            "https://ciner.daioncdn.net/showturk/showturk.m3u8"
            "?app=web"
        ),
        "era_base": "https://rmtftbjlne.turknet.ercdn.net/bpeytmnqyp/",
        "era_name": "showturk",
        "era_slot_shift": 0,
    },
}

MAX_SEGMENTS = 0
MASTER_TTL_SEC = 10.0
VARIANT_TTL_SEC = 1.5
STALE_MAX_SEC = 300.0
NEG_COOLDOWN_SEC = 5.0
MIN_SECONDS = Decimal("0")
SLOT_SECONDS = Decimal("10")
SLOT_MS = 10_000
ONE_SEC_MS = 1_000
PLUS_1S_TOL_MS = 50
MAX_SEQ_MAP = 4096
MAX_JUMP_FILL_SLOTS = 16
SHIFT_LAST_ERA_ON_COLLISION = False
OVERWRITE_ERA_URL_ON_EXIT = False
SKIP_BACKWARD_EXIT_SEGMENTS = True
SKIP_COLLIDING_EXIT_SEGMENTS = True
HTTP_TIMEOUT = (2.0, 5.0)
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

EXTINF_RE = re.compile(r"^#EXTINF:([0-9]+(?:\.[0-9]+)?)(?:,(.*))?$")
ADV_PAIR_RE = re.compile(r"ADV-(?:IN|OUT|TYPE)=[^,\s]+", re.IGNORECASE)
TARGET_DUR_RE = re.compile(r"^#EXT-X-TARGETDURATION:(\d+)")
DISCONT_RE = re.compile(r"^#EXT-X-DISCONTINUITY$")
PDT_LINE_RE = re.compile(r"^#EXT-X-PROGRAM-DATE-TIME:(.+)$")
SCHEME_RE = re.compile(r"^https?://", re.IGNORECASE)
ERA_EPOCH_RE = re.compile(r"-(1\d{9,12})(?:_era)?\.ts(?:\?|$)", re.IGNORECASE)
URL_EPOCH_RE = re.compile(r"[-_](\d{10,})(?:_era)?\.ts(?:\?|$)", re.IGNORECASE)


def _build_session() -> requests.Session:
    sess = requests.Session()
    sess.headers.update(HEADERS)
    retry = Retry(
        total=2,
        backoff_factor=0.2,
        status_forcelist=(429, 500, 502, 503, 504),
        allowed_methods=("GET", "HEAD"),
    )
    adapter = HTTPAdapter(pool_connections=16, pool_maxsize=32, max_retries=retry)
    sess.mount("https://", adapter)
    sess.mount("http://", adapter)
    return sess


SESSION = _build_session()

STATE_LOCK = threading.Lock()
IN_FLIGHT: set[str] = set()
NEG_CACHE: dict[str, float] = {}
MASTER_CACHE: dict[str, dict[str, object]] = {}
VARIANT_CACHE: dict[tuple[str, str], tuple[float, float, str]] = {}
VARIANT_LAST_GOOD_URL: dict[tuple[str, str], str] = {}
SEQ_URL_MAP: OrderedDict[tuple[str, str, int], str] = OrderedDict()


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


def get_era_slot_shift(channel: str) -> int:
    ch = resolve_channel(channel)
    raw = CHANNELS[ch].get("era_slot_shift", 0)
    try:
        return int(raw)  # type: ignore[arg-type]
    except (TypeError, ValueError):
        return 0


def build_era_segment_url(channel: str, quality: str, seg_unix_by_ms: int) -> str | None:
    base = get_era_base(channel)
    if not base:
        return None
    name = get_era_name(channel)
    q = quality if quality in QUALITY_MAP else "720p"
    return f"{base}{name}/{name}_{q}-{seg_unix_by_ms}_era.ts"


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
    """İlk ERA segmentinin süresini ve öncesi için DISCONTINUITY ihtiyacını doğrular."""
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


def normalize_url(line: str, base_url: str) -> str:
    cleaned = line.strip()
    if SCHEME_RE.match(cleaned):
        full = cleaned
    else:
        full = urljoin(base_url.rstrip("/") + "/", cleaned.lstrip("/"))
    return full[:-1] if full.endswith("?") else full


def fetch_text(url: str) -> str:
    resp = SESSION.get(url, timeout=HTTP_TIMEOUT)
    resp.raise_for_status()
    return resp.text


def get_master_and_variants(channel: str) -> tuple[str, dict[str, str]]:
    ch = resolve_channel(channel)
    master_url = str(CHANNELS[ch]["master_url"])
    now = time.monotonic()

    with STATE_LOCK:
        entry = MASTER_CACHE.get(ch)
        if entry is not None and entry["text"] is not None and now < float(entry["expires"]):  # type: ignore[arg-type]
            return str(entry["text"]), dict(entry["variants"])  # type: ignore[arg-type]

    try:
        master_text = fetch_text(master_url)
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
            with STATE_LOCK:
                VARIANT_CACHE[cache_key] = (ts + VARIANT_TTL_SEC, ts, raw)
                VARIANT_LAST_GOOD_URL[cache_key] = variant_url
                NEG_CACHE.pop(key, None)
        except Exception:
            with STATE_LOCK:
                NEG_CACHE[key] = time.monotonic() + NEG_COOLDOWN_SEC
        finally:
            with STATE_LOCK:
                IN_FLIGHT.discard(key)

    if stale is not None:
        threading.Thread(target=_refresh, daemon=True).start()
        return stale, variant_url

    try:
        raw = fetch_text(variant_url)
        ts = time.monotonic()
        with STATE_LOCK:
            VARIANT_CACHE[cache_key] = (ts + VARIANT_TTL_SEC, ts, raw)
            VARIANT_LAST_GOOD_URL[cache_key] = variant_url
            NEG_CACHE.pop(key, None)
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


def _set_extinf_value(out: list[str], target_idx: int | None, dur: Decimal) -> None:
    if target_idx is None or not (0 <= target_idx < len(out)):
        return
    _, desc = parse_extinf(out[target_idx])
    out[target_idx] = format_extinf(clamp_slot_duration(dur), desc)


def _set_extinf_complement(out: list[str], target_idx: int | None, ref_dur: Decimal | None) -> None:
    if target_idx is None or ref_dur is None:
        return
    clamped = clamp_slot_duration(ref_dur)
    if MIN_SECONDS < clamped < SLOT_SECONDS:
        _set_extinf_value(out, target_idx, SLOT_SECONDS - clamped)


def _shift_pdt_lines_from(out: list[str], start_idx: int, delta_ms: int) -> None:
    for i in range(max(0, start_idx), len(out)):
        m = PDT_LINE_RE.match(out[i])
        if m:
            cur_pdt = parse_pdt_ms(m.group(1))
            if cur_pdt is not None:
                out[i] = f"#EXT-X-PROGRAM-DATE-TIME:{format_ms_pdt(cur_pdt + delta_ms)}"


def _insert_before_era_end(
    out: list[str],
    era_url_indices: list[int],
    era_extinf_indices: list[int],
    era_pdt_indices: list[int],
    tag: str,
) -> None:
    if not era_url_indices:
        return
    insert_at = era_url_indices[-1] + 1
    if insert_at <= len(out) and (insert_at == 0 or out[insert_at - 1] != tag):
        out.insert(insert_at, tag)
        for i, v in enumerate(era_url_indices):
            if v >= insert_at:
                era_url_indices[i] = v + 1
        for i, v in enumerate(era_extinf_indices):
            if v >= insert_at:
                era_extinf_indices[i] = v + 1
        for i, v in enumerate(era_pdt_indices):
            if v >= insert_at:
                era_pdt_indices[i] = v + 1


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
                    logger.warning(
                        "PDT geride kaldı, kelepçelendi (%s %s): %s -> %s",
                        channel,
                        quality,
                        format_ms_pdt(pending_pdt_val),
                        format_ms_pdt(last_emitted_ms),
                    )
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
    return cur_ms + dur_to_ms(clamp_slot_duration(dur))


def splice_variant_with_era(
    channel: str,
    quality: str,
    source_m3u8: str,
    source_base_url: str,
    max_segments: int = MAX_SEGMENTS,
    use_302_routes: bool = False,
    skip_bad_exit: bool = True,
) -> str:
    ch = resolve_channel(channel)
    slot_shift = get_era_slot_shift(ch)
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

    first_pdt_ms = next((it[4] for it in items if it[4] is not None), int(time.time() * 1000))

    out: list[str] = list(header)
    cur_ms: int = first_pdt_ms
    last_normal_ms: int | None = None
    last_normal_dur: Decimal | None = None
    last_normal_end_ms: int | None = None
    last_was_normal = False
    last_era_ms: int | None = None
    pre_crea_ts_ms: int | None = None
    in_era_block = False
    pending_exit_disc = False
    era_extinf_indices: list[int] = []
    era_url_indices: list[int] = []
    era_pdt_indices: list[int] = []
    era_block_epochs: list[int] = []

    for idx, (prefix, raw_dur, desc, seg_url, pdt_ms) in enumerate(items):
        dur = clamp_slot_duration(raw_dur)
        dur_ms = dur_to_ms(dur)
        next_normal_dur: Decimal | None = None
        for _, nxt_dur, _, nxt_url, _ in items[idx + 1 :]:
            if not is_crea_url(nxt_url) and not is_era_url(ch, nxt_url):
                next_normal_dur = clamp_slot_duration(nxt_dur)
                break

        if is_crea_url(seg_url):
            pending_exit_disc = False
            cleaned_prefix = [tag for tag in prefix if not DISCONT_RE.match(tag)]
            entry_short_dur: Decimal | None = None

            if not in_era_block:
                era_extinf_indices = []
                era_url_indices = []
                era_pdt_indices = []
                era_block_epochs = []
                entry_short_dur = (
                    last_normal_dur
                    if last_normal_dur is not None and MIN_SECONDS < last_normal_dur < SLOT_SECONDS
                    else None
                )
                effective_dur = (
                    (SLOT_SECONDS - entry_short_dur) if entry_short_dur is not None else SLOT_SECONDS
                )
                base_ts_ms = last_normal_ms if last_normal_ms is not None else cur_ms
                extra_slot = 1 if (last_normal_dur is not None and last_normal_dur == SLOT_SECONDS) else 0
                next_era_ms = max(0, ((base_ts_ms // SLOT_MS) + slot_shift + extra_slot) * SLOT_MS)
                if last_normal_ms is not None and next_era_ms == last_normal_ms:
                    next_era_ms += SLOT_MS
                pre_crea_ts_ms = next_era_ms
            else:
                effective_dur = SLOT_SECONDS
                prev_era_ms = last_era_ms if last_era_ms is not None else (pre_crea_ts_ms or cur_ms)
                next_era_ms = max(0, prev_era_ms + SLOT_MS)

            if (
                not in_era_block
                and last_normal_dur is not None
                and MIN_SECONDS < last_normal_dur < SLOT_SECONDS
                and last_normal_end_ms is not None
            ):
                candidate_pdt_ms = pdt_ms if pdt_ms is not None else cur_ms
                if _is_plus_one_sec_jump(candidate_pdt_ms, last_normal_end_ms):
                    cur_ms = candidate_pdt_ms - ONE_SEC_MS
                    logger.info(
                        "CREA girişi +1s düzeltildi (%s %s): %s -> %s",
                        ch,
                        quality,
                        format_ms_pdt(candidate_pdt_ms),
                        format_ms_pdt(cur_ms),
                    )

            need_entry_disc = last_was_normal or (
                not in_era_block
                and last_normal_ms is not None
                and next_era_ms == last_normal_ms
            )

            for tag in cleaned_prefix:
                if tag not in out[-1:]:
                    out.append(tag)
            if need_entry_disc and (not out or not DISCONT_RE.match(out[-1])):
                out.append("#EXT-X-DISCONTINUITY")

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
            )
            last_era_ms = next_era_ms
            in_era_block = True
            last_was_normal = False
            continue

        if is_era_url(ch, seg_url):
            pending_exit_disc = False
            raw_era_ms = extract_epoch_ms(seg_url, fallback_ms=cur_ms)
            fill_epochs: list[int] = []
            need_jump_disc = False
            entry_short_dur = None

            if not in_era_block:
                era_extinf_indices = []
                era_url_indices = []
                era_pdt_indices = []
                era_block_epochs = []
                entry_short_dur = (
                    last_normal_dur
                    if last_normal_dur is not None and MIN_SECONDS < last_normal_dur < SLOT_SECONDS
                    else None
                )
                effective_dur = (
                    (SLOT_SECONDS - entry_short_dur) if entry_short_dur is not None else dur
                )
                base_ts_ms = last_normal_ms if last_normal_ms is not None else raw_era_ms
                extra_slot = 1 if (last_normal_dur is not None and last_normal_dur == SLOT_SECONDS) else 0
                next_era_ms = max(0, ((base_ts_ms // SLOT_MS) + slot_shift + extra_slot) * SLOT_MS)
                if last_normal_ms is not None and next_era_ms == last_normal_ms:
                    next_era_ms += SLOT_MS
                pre_crea_ts_ms = next_era_ms
            else:
                effective_dur = dur
                expected_ms = (last_era_ms or raw_era_ms) + SLOT_MS
                if raw_era_ms > expected_ms:
                    jump_slots = (raw_era_ms - last_era_ms) // SLOT_MS if last_era_ms is not None else 0
                    if 1 <= jump_slots <= MAX_JUMP_FILL_SLOTS and last_era_ms is not None:
                        cur_fill = last_era_ms + SLOT_MS
                        while cur_fill < raw_era_ms:
                            fill_epochs.append(cur_fill)
                            cur_fill += SLOT_MS
                        next_era_ms = raw_era_ms
                        logger.warning(
                            "ERA atlama dolduruldu (%s %s): last_era=%s raw_era=%s expected=%s jump_slots=%s fill_epochs=%s",
                            ch,
                            quality,
                            last_era_ms,
                            raw_era_ms,
                            expected_ms,
                            jump_slots,
                            fill_epochs,
                        )
                    else:
                        next_era_ms = expected_ms
                        need_jump_disc = True
                        logger.warning(
                            "ERA büyük sıçrama/kilit (%s %s): last_era=%s raw_era=%s expected=%s jump_slots=%s missing_range=[%s..%s]",
                            ch,
                            quality,
                            last_era_ms,
                            raw_era_ms,
                            expected_ms,
                            jump_slots,
                            expected_ms,
                            max(expected_ms, raw_era_ms - SLOT_MS),
                        )
                else:
                    next_era_ms = max(raw_era_ms, expected_ms)

            if (
                not in_era_block
                and last_normal_dur is not None
                and MIN_SECONDS < last_normal_dur < SLOT_SECONDS
                and last_normal_end_ms is not None
            ):
                candidate_pdt_ms = pdt_ms if pdt_ms is not None else cur_ms
                if _is_plus_one_sec_jump(candidate_pdt_ms, last_normal_end_ms):
                    cur_ms = candidate_pdt_ms - ONE_SEC_MS
                    logger.info(
                        "ERA girişi +1s düzeltildi (%s %s): %s -> %s",
                        ch,
                        quality,
                        format_ms_pdt(candidate_pdt_ms),
                        format_ms_pdt(cur_ms),
                    )

            if not era_url_indices:
                resolved_dur, first_era_disc = resolve_first_era_duration(
                    era_url=seg_url,
                    current_dur=effective_dur,
                    prev_era_epoch_ms=last_era_ms,
                    next_normal_dur=next_normal_dur,
                )
                effective_dur = resolved_dur
                if first_era_disc:
                    need_jump_disc = True

            need_entry_disc = last_was_normal or need_jump_disc or (
                not in_era_block
                and last_normal_ms is not None
                and next_era_ms == last_normal_ms
            )

            for tag in prefix:
                if not DISCONT_RE.match(tag) or tag not in out[-1:]:
                    out.append(tag)
            if need_entry_disc and (not out or not DISCONT_RE.match(out[-1])):
                out.append("#EXT-X-DISCONTINUITY")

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
            )
            last_era_ms = next_era_ms
            in_era_block = True
            last_was_normal = False
            continue

        # Normal yayına dönüş
        normal_epoch_ms = extract_epoch_ms(seg_url, fallback_ms=cur_ms)
        emit_exit_disc = pending_exit_disc
        pending_exit_disc = False

        if in_era_block and last_era_ms is not None:
            is_zero_exit = dur == MIN_SECONDS
            is_short_exit = MIN_SECONDS < dur < SLOT_SECONDS
            is_full_exit = dur == SLOT_SECONDS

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
                    _insert_before_era_end(
                        out=out,
                        era_url_indices=era_url_indices,
                        era_extinf_indices=era_extinf_indices,
                        era_pdt_indices=era_pdt_indices,
                        tag="#EXT-X-DISCONTINUITY",
                    )
                    logger.info(
                        "CREA çıkışı +1s düzeltildi (URL korunarak) (%s %s): %s -> %s",
                        ch,
                        quality,
                        format_ms_pdt(candidate_exit_ms),
                        format_ms_pdt(cur_ms),
                    )

            prev_epoch = era_block_epochs[-2] if len(era_block_epochs) >= 2 else None
            if OVERWRITE_ERA_URL_ON_EXIT:
                if is_short_exit:
                    target_era_ms = normal_epoch_ms
                elif is_full_exit:
                    already_clean_before = (
                        last_era_ms < normal_epoch_ms
                        and (normal_epoch_ms - last_era_ms) <= SLOT_MS
                    )
                    target_era_ms = (
                        last_era_ms if already_clean_before else max(0, normal_epoch_ms - SLOT_MS)
                    )
                else:
                    target_era_ms = last_era_ms

                can_apply_target = (
                    bool(era_url_indices)
                    and not is_zero_exit
                    and target_era_ms != last_era_ms
                    and (prev_epoch is None or target_era_ms != prev_epoch)
                    and not (normal_epoch_ms < last_era_ms and target_era_ms < last_era_ms)
                )
                if can_apply_target:
                    aligned_url = build_era_segment_url(ch, quality, target_era_ms)
                    if aligned_url:
                        out[era_url_indices[-1]] = aligned_url
                        era_block_epochs[-1] = target_era_ms
                        last_era_ms = target_era_ms

            gap_ms = normal_epoch_ms - last_era_ms
            out_of_order = normal_epoch_ms < last_era_ms
            has_collision = gap_ms == 0

            if has_collision and SHIFT_LAST_ERA_ON_COLLISION and era_url_indices:
                shifted_ms = max(0, last_era_ms - SLOT_MS)
                if prev_epoch is None or shifted_ms != prev_epoch:
                    shifted_url = build_era_segment_url(ch, quality, shifted_ms)
                    if shifted_url:
                        out[era_url_indices[-1]] = shifted_url
                        era_block_epochs[-1] = shifted_ms
                        last_era_ms = shifted_ms
                        gap_ms = normal_epoch_ms - last_era_ms
                        out_of_order = normal_epoch_ms < last_era_ms
                        has_collision = gap_ms == 0

            should_skip_exit = skip_bad_exit and (
                (SKIP_BACKWARD_EXIT_SEGMENTS and out_of_order)
                or (SKIP_COLLIDING_EXIT_SEGMENTS and has_collision)
            )

            if should_skip_exit:
                logger.warning(
                    "Çakışan/geriye düşen çıkış segmenti atlandı (ERA devam ediyor) (%s %s): normal=%s vs last_era=%s",
                    ch,
                    quality,
                    normal_epoch_ms,
                    last_era_ms,
                )
                pending_exit_disc = is_zero_exit or has_collision or out_of_order or gap_ms > SLOT_MS
                last_was_normal = False
                continue

            if (
                not has_collision
                and not out_of_order
                and is_short_exit
                and len(era_extinf_indices) >= 1
            ):
                if len(era_extinf_indices) >= 2:
                    _set_extinf_value(out, era_extinf_indices[-2], SLOT_SECONDS)
                _set_extinf_complement(out, era_extinf_indices[-1], dur)

            if emit_exit_disc or is_zero_exit or has_collision or out_of_order or gap_ms > SLOT_MS:
                out.append("#EXT-X-DISCONTINUITY")

            in_era_block = False
            last_era_ms = None
            pre_crea_ts_ms = None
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

    return "\n".join(out) + "\n"


@app.route("/<path:subpath>", methods=["OPTIONS"])
def cors_preflight(subpath: str):
    return Response("", status=204)


@app.route("/health")
def health():
    with STATE_LOCK:
        return jsonify(
            status="ok",
            channels=list(CHANNELS.keys()),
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


@app.route("/<channel>/<ch_name>_<quality>.m3u8", methods=["GET", "POST"])
def variant_channel(channel: str, quality: str, ch_name: str | None = None):
    if channel not in CHANNELS or quality not in QUALITY_MAP:
        abort(404)

    raw_max = request.args.get("max_segments", "").strip()
    max_segments = int(raw_max) if raw_max.isdigit() else MAX_SEGMENTS
    use_302 = request.args.get("redirect") == "1"
    skip_bad_exit = request.args.get("skip_bad_exit", "1") != "0"
    posted = request.get_data(as_text=True).strip() if request.method == "POST" else ""

    if posted:
        source_m3u8 = posted
        variant_base_url = str(CHANNELS[channel]["master_url"]).rsplit("/", 1)[0] + "/"
    else:
        try:
            source_m3u8, variant_url = _get_variant_cached_swr(channel, quality)
            variant_base_url = variant_url.rsplit("/", 1)[0] + "/"
        except Exception as exc:
            return Response(f"#EXTM3U\n#EXT-X-ERROR: {exc}\n", status=502)

    rendered = splice_variant_with_era(
        channel=channel,
        quality=quality,
        source_m3u8=source_m3u8,
        source_base_url=variant_base_url,
        max_segments=max_segments,
        use_302_routes=use_302,
        skip_bad_exit=skip_bad_exit,
    )
    return Response(
        rendered,
        mimetype="application/vnd.apple.mpegurl",
        headers={"Cache-Control": "no-store"},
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
    app.run(host="0.0.0.0", port=5000, debug=False, threaded=True)
