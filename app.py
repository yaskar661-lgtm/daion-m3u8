from __future__ import annotations

from collections import OrderedDict
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
import hashlib
import logging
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

SLOT_MS = 10_000
ONE_SEC_MS = 1_000
MAX_FILL_SLOTS_DEFAULT = 6
MASTER_TTL_SEC = 10.0
VARIANT_TTL_SEC = 1.5
CREA_1080P_TTL_SEC = 1.0
STALE_MAX_SEC = 120.0
NEG_COOLDOWN_SEC = 3.0
MAX_SEQ_MAP = 4096
TS_POLL_INTERVAL_SEC = 1.0
TS_MAX_AGE_SEC = 0.8
HTTP_TIMEOUT = (1.2, 3.0)
POLL_HTTP_TIMEOUT = (0.6, 1.4)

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

SCHEME_RE = re.compile(r"^https?://", re.IGNORECASE)
EPOCH_RE = re.compile(r"[-_](\d{10,13})(?:_era)?\.ts(?:\?|$)", re.IGNORECASE)
DISCONT_RE = re.compile(r"^#EXT-X-DISCONTINUITY$")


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
CREA_1080P_CACHE: dict[str, dict[str, object]] = {}
TS_STATE: dict[str, dict[str, object]] = {}
SEQ_URL_MAP: OrderedDict[tuple[str, str, int], str] = OrderedDict()

TS_POLL_THREAD_STARTED = False
TS_EXECUTOR = ThreadPoolExecutor(max_workers=6, thread_name_prefix="ts-poller")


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


def stable_1080p_url(channel: str) -> str:
    ch = resolve_channel(channel)
    master_url = str(CHANNELS[ch]["master_url"])
    base, _, qs = master_url.partition("?")
    if base.endswith(".m3u8"):
        base = base[:-5] + "_720p.m3u8"
    return f"{base}?{qs}" if qs else base


def has_real_crea(m3u8_text: str) -> bool:
    for line in m3u8_text.splitlines():
        s = line.strip()
        if s and not s.startswith("#") and "crea" in s.lower():
            return True
    return False


def is_era_url(channel: str, url: str) -> bool:
    lowered = url.lower()
    if "_era.ts" in lowered:
        return True
    base = get_era_base(channel)
    return bool(base and lowered.startswith(base.lower()))


def normalize_url(line: str, base_url: str) -> str:
    cleaned = line.strip()
    full = cleaned if SCHEME_RE.match(cleaned) else urljoin(base_url.rstrip("/") + "/", cleaned.lstrip("/"))
    return full[:-1] if full.endswith("?") else full


def fetch_text(url: str, timeout: tuple[float, float] = HTTP_TIMEOUT) -> str:
    resp = SESSION.get(url, timeout=timeout)
    resp.raise_for_status()
    return resp.text


def extract_epoch_ms(url: str) -> int | None:
    m = EPOCH_RE.search(url.split("?", 1)[0])
    if not m:
        return None
    digits = m.group(1)
    val = int(digits)
    return val if len(digits) >= 12 else val * 1000


def era_url_for(channel: str, quality: str, epoch_ms: int) -> str | None:
    base = get_era_base(channel)
    if not base:
        return None
    name = get_era_name(channel)
    q = quality if quality in QUALITY_MAP else "1080p"
    slot_ms = (epoch_ms // SLOT_MS) * SLOT_MS if epoch_ms > 0 else 0
    return f"{base}{name}/{name}_{q}-{slot_ms}_era.ts"


def fetch_1080p_crea_status(channel: str, force: bool = False) -> dict[str, object]:
    """Stabil 1080p m3u8'i çekip gerçek CREA varlığını döner; hata anında False döner."""
    ch = resolve_channel(channel)
    now = time.monotonic()

    with STATE_LOCK:
        cached = CREA_1080P_CACHE.get(ch)
        if cached is not None and not force and now < float(cached.get("expires_at", 0.0)):
            return dict(cached)

    url = stable_1080p_url(ch)
    try:
        raw = fetch_text(url, timeout=POLL_HTTP_TIMEOUT)
        crea_active = has_real_crea(raw)
        extracted_ms = 0
        for line in reversed(raw.splitlines()):
            s = line.strip()
            if s and not s.startswith("#"):
                extracted_ms = extract_epoch_ms(s) or 0
                break

        content_hash = hashlib.sha1(raw.encode("utf-8", errors="ignore")).hexdigest()
        with STATE_LOCK:
            prev_ts = TS_STATE.get(ch, {})
            prev_ms = int(prev_ts.get("current_ms", 0))
            base_ms = max(prev_ms, extracted_ms)
            new_ms = (base_ms + ONE_SEC_MS) if (crea_active and base_ms > 0) else (base_ms or (int(time.time() * 1000) // ONE_SEC_MS) * ONE_SEC_MS)
            TS_STATE[ch] = {
                "hash": content_hash,
                "extracted_ms": extracted_ms,
                "current_ms": new_ms,
            }
            info: dict[str, object] = {
                "channel": ch,
                "url": url,
                "ok": True,
                "crea": crea_active,
                "timestamp_ms": new_ms,
                "extracted_ms": extracted_ms,
                "expires_at": time.monotonic() + CREA_1080P_TTL_SEC,
            }
            CREA_1080P_CACHE[ch] = info
        return dict(info)
    except Exception:
        with STATE_LOCK:
            prev_ms = int(TS_STATE.get(ch, {}).get("current_ms", (int(time.time() * 1000) // ONE_SEC_MS) * ONE_SEC_MS))
        return {
            "channel": ch,
            "url": url,
            "ok": False,
            "crea": False,
            "timestamp_ms": prev_ms,
            "extracted_ms": 0,
        }


def _refresh_channel_worker(ch: str) -> None:
    lock = CHANNEL_POLL_LOCKS.get(ch)
    if lock is not None and not lock.acquire(blocking=False):
        return
    try:
        fetch_1080p_crea_status(ch, force=True)
    finally:
        with STATE_LOCK:
            CHANNEL_IN_FLIGHT.discard(ch)
        if lock is not None:
            lock.release()


def trigger_channel_refresh_async(channel: str, force: bool = False) -> bool:
    ch = resolve_channel(channel)
    now = time.monotonic()
    with STATE_LOCK:
        if ch in CHANNEL_IN_FLIGHT:
            return False
        last_poll = CHANNEL_LAST_POLL_MONO.get(ch, 0.0)
        if not force and (now - last_poll) < TS_MAX_AGE_SEC:
            return False
        CHANNEL_IN_FLIGHT.add(ch)
        CHANNEL_LAST_POLL_MONO[ch] = now
    TS_EXECUTOR.submit(_refresh_channel_worker, ch)
    return True


def _continuous_poll_loop() -> None:
    while True:
        for ch in list(CHANNELS.keys()):
            trigger_channel_refresh_async(ch, force=False)
            time.sleep(random.uniform(0.02, 0.06))
        time.sleep(TS_POLL_INTERVAL_SEC)


def ensure_poll_thread() -> None:
    global TS_POLL_THREAD_STARTED
    if TS_POLL_THREAD_STARTED:
        return
    with STATE_LOCK:
        if TS_POLL_THREAD_STARTED:
            return
        TS_POLL_THREAD_STARTED = True
        threading.Thread(target=_continuous_poll_loop, daemon=True, name="crea-1080p-poller").start()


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
        if entry is not None and now < float(entry.get("expires", 0.0)):
            return str(entry["text"]), dict(entry["variants"])  # type: ignore[arg-type]

    master_text = fetch_text(master_url, timeout=POLL_HTTP_TIMEOUT)
    lines = [ln.strip() for ln in master_text.splitlines() if ln.strip()]
    variants: dict[str, str] = {}
    fallback_url: str | None = None
    master_base = master_url.rsplit("/", 1)[0] + "/"

    for quality, (res, _, _) in QUALITY_MAP.items():
        matched: str | None = None
        for i, ln in enumerate(lines):
            if ln.startswith("#EXT-X-STREAM-INF") and i + 1 < len(lines):
                cand = normalize_url(lines[i + 1], master_base)
                if fallback_url is None:
                    fallback_url = cand
                if f"RESOLUTION={res}" in ln or f"NAME={quality}" in ln:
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

    _, variants = get_master_and_variants(ch)
    with STATE_LOCK:
        variant_url = variants.get(quality) or VARIANT_LAST_GOOD_URL.get(cache_key)
    if not variant_url:
        raise ValueError(f"Varyant bulunamadı: {ch} {quality}")

    now = time.monotonic()
    with STATE_LOCK:
        neg_until = NEG_CACHE.get(key, 0.0)
        cached = VARIANT_CACHE.get(cache_key)
        stale: str | None = None
        if cached is not None:
            exp, stored, val = cached
            if now < exp:
                return val, variant_url
            if (now - stored) <= STALE_MAX_SEC:
                stale = val
        if now < neg_until and stale is not None:
            return stale, variant_url
        if now < neg_until:
            raise RuntimeError(f"cooldown active: {key}")
        running = key in IN_FLIGHT
        if not running:
            IN_FLIGHT.add(key)

    if running and stale is not None:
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
        TS_EXECUTOR.submit(_refresh)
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


def register_seq_urls(channel: str, quality: str, urls: list[str]) -> None:
    ch = resolve_channel(channel)
    with STATE_LOCK:
        for seq, url in enumerate(urls, start=1):
            k = (ch, quality, seq)
            SEQ_URL_MAP[k] = url
            SEQ_URL_MAP.move_to_end(k)
        while len(SEQ_URL_MAP) > MAX_SEQ_MAP:
            SEQ_URL_MAP.popitem(last=False)


def splice_crea_only(
    channel: str,
    quality: str,
    source_m3u8: str,
    source_base_url: str,
    crea_active_1080p: bool,
    max_fill_slots: int = MAX_FILL_SLOTS_DEFAULT,
    use_302_routes: bool = False,
) -> str:
    """Sadece 1080p'de gerçek CREA varsa ERA segmenti üretir; yoksa kaynağı bozmadan döner."""
    ch = resolve_channel(channel)
    raw_has_crea = has_real_crea(source_m3u8)

    # CREA yoksa hiç ERA üretme; mevcut kaynak akışını koru
    if not crea_active_1080p and not raw_has_crea:
        out_lines = [ln.strip() for ln in source_m3u8.splitlines() if ln.strip()]
        rewritten: list[str] = []
        seg_urls: list[str] = []
        for ln in out_lines:
            if ln.startswith("#"):
                rewritten.append(ln)
            else:
                full = normalize_url(ln, source_base_url)
                if use_302_routes:
                    seq = len(seg_urls) + 1
                    seg_urls.append(full)
                    rewritten.append(f"/{ch}/{ch}_{quality}_{seq}.ts?u={quote(full, safe='')}")
                else:
                    rewritten.append(full)
        if use_302_routes:
            register_seq_urls(ch, quality, seg_urls)
        return "\n".join(rewritten) + "\n"

    lines = [ln.strip() for ln in source_m3u8.splitlines() if ln.strip()]
    out: list[str] = []
    pending_pdt: str | None = None
    pending_extinf: str | None = None
    in_era = False
    last_era_slot: int | None = None
    emitted_slots: set[int] = set()

    for ln in lines:
        if ln.startswith("#EXT-X-PROGRAM-DATE-TIME:"):
            pending_pdt = ln
            continue
        if ln.startswith("#EXTINF:"):
            pending_extinf = ln
            continue
        if ln.startswith("#"):
            if not DISCONT_RE.match(ln):
                out.append(ln)
            continue

        seg_url = normalize_url(ln, source_base_url)
        seg_is_crea = "crea" in seg_url.lower()
        epoch_ms = extract_epoch_ms(seg_url) or 0
        slot_ms = (epoch_ms // SLOT_MS) * SLOT_MS if epoch_ms > 0 else 0

        if seg_is_crea and get_era_base(ch):
            if not in_era:
                if not out or not DISCONT_RE.match(out[-1]):
                    out.append("#EXT-X-DISCONTINUITY")
                in_era = True
            elif last_era_slot and slot_ms > last_era_slot + SLOT_MS:
                cur = last_era_slot + SLOT_MS
                filled = 0
                while cur < slot_ms and filled < max_fill_slots:
                    if cur not in emitted_slots:
                        fill_url = era_url_for(ch, quality, cur)
                        if fill_url:
                            out.append("#EXTINF:10.000000, no desc")
                            out.append(fill_url)
                            emitted_slots.add(cur)
                            filled += 1
                    cur += SLOT_MS

            if pending_pdt:
                out.append(pending_pdt)
            out.append(pending_extinf or "#EXTINF:10.000000, no desc")
            era_url = era_url_for(ch, quality, slot_ms or epoch_ms) or seg_url
            out.append(era_url)
            if slot_ms:
                last_era_slot = slot_ms
                emitted_slots.add(slot_ms)
        else:
            if in_era:
                if not out or not DISCONT_RE.match(out[-1]):
                    out.append("#EXT-X-DISCONTINUITY")
                in_era = False
                last_era_slot = None
            if pending_pdt:
                out.append(pending_pdt)
            if pending_extinf:
                out.append(pending_extinf)
            out.append(seg_url)

        pending_pdt = None
        pending_extinf = None

    if use_302_routes:
        urls: list[str] = []
        final_lines: list[str] = []
        for ln in out:
            if ln.startswith("#"):
                final_lines.append(ln)
            else:
                seq = len(urls) + 1
                urls.append(ln)
                final_lines.append(f"/{ch}/{ch}_{quality}_{seq}.ts?u={quote(ln, safe='')}")
        register_seq_urls(ch, quality, urls)
        out = final_lines

    return "\n".join(out) + "\n"


@app.route("/crea-status")
def crea_status_route():
    ch = request.args.get("ch", "haberturktv")
    if ch not in CHANNELS:
        abort(404)
    force = request.args.get("refresh") == "1"
    return jsonify(fetch_1080p_crea_status(ch, force=force))


@app.route("/<channel>/timestamp.txt")
def channel_timestamp_txt(channel: str):
    if channel not in CHANNELS:
        abort(404)
    ensure_poll_thread()
    status = fetch_1080p_crea_status(channel, force=False)
    ts_ms = int(status.get("timestamp_ms", 0))
    return Response(
        f"{ts_ms}\n",
        mimetype="text/plain; charset=utf-8",
        headers={
            "Cache-Control": "no-store",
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
    ensure_poll_thread()
    with STATE_LOCK:
        return jsonify(
            status="ok",
            channels=list(CHANNELS.keys()),
            crea_1080p_cache=CREA_1080P_CACHE,
            ts_state=TS_STATE,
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

    use_302 = request.args.get("redirect") == "1"
    raw_fill = request.args.get("fill_slots", "").strip()
    max_fill_slots = int(raw_fill) if raw_fill.isdigit() else MAX_FILL_SLOTS_DEFAULT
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

    crea_info = fetch_1080p_crea_status(channel, force=False)
    crea_active = bool(crea_info.get("crea")) if crea_info.get("ok") else False

    rendered = splice_crea_only(
        channel=channel,
        quality=quality,
        source_m3u8=source_m3u8,
        source_base_url=variant_base_url,
        crea_active_1080p=crea_active,
        max_fill_slots=max_fill_slots,
        use_302_routes=use_302,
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
    ensure_poll_thread()
    port = int(os.environ.get("PORT", "5000"))
    app.run(host="0.0.0.0", port=port, debug=False, threaded=True)
