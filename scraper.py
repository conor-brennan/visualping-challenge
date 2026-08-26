#!/usr/bin/env python3
"""
VisualPing challenge crawler.

Crawls an authenticated challenge site breadth-first, dumps every response to
./data/{run_id}/ and extracts passwords of the form VISUALPING{0123456789abcdef}
into ./passwords/{hex}.txt

Extraction layers
-----------------
1. RAW BYTES of every object (plain text, HTML/JS comments, data-* attributes).
2. DECODED VIEWS of text-ish bodies: percent-encoding, HTML entities, rot13,
   unicode escapes, UTF-16LE/BE (both byte alignments), base64, hex, gzip, zip
   members, PDF FlateDecode streams.
3. CHARCODE ARRAYS: [86,73,83,...] and [0x56,0x49,...] decoded to text
   (String.fromCharCode-style obfuscation).
4. RESPONSE HEADERS, cookies, redirect-chain headers, and the final URL.
5. IMAGE METADATA: EXIF across all IFDs with proper UserComment decoding
   (ASCII / UNICODE-UTF16 / undefined prefixes), JPEG COM segments, PNG
   tEXt/zTXt/iTXt chunks, and any data trailing IEND / EOI.
6. IMAGE PIXELS: synthetic-gradient model fit, LSB bit-plane extraction across
   channel / scan / bit orders.
7. OCR: passwords drawn into the picture itself (whiteboard scans, screenshots),
   with confusion-repair for OCR misreads.

Budgets: any single object > 5MB is flagged and NOT downloaded; the crawl aborts
once cumulative downloaded content exceeds 50MB.

Usage:
    python scraper.py                 # uses .env in the project root
    python scraper.py --depth 50 --delay 0.1
    python scraper.py --no-ocr        # if tesseract isn't installed
"""

from __future__ import annotations

import argparse
import base64
import binascii
import codecs
import contextlib
import gzip
import html
import io
import json
import mimetypes
import os
import re
import struct
import sys
import time
import zipfile
import zlib
from collections import Counter, deque
from dataclasses import dataclass, field
from datetime import datetime
from difflib import SequenceMatcher
from pathlib import Path
from urllib.parse import unquote, urldefrag, urljoin, urlparse, urlunparse

import requests
from bs4 import BeautifulSoup
from requests.auth import HTTPBasicAuth

# Optional imagery stack - the crawler degrades gracefully without it.
try:
    from PIL import ExifTags, Image, ImageOps
    HAVE_PIL = True
except ImportError:                                        # pragma: no cover
    HAVE_PIL = False
try:
    import numpy as np
    HAVE_NUMPY = True
except ImportError:                                        # pragma: no cover
    HAVE_NUMPY = False
try:
    import pytesseract
    HAVE_TESSERACT = True
except ImportError:                                        # pragma: no cover
    HAVE_TESSERACT = False


# ==========================================================================
# Constants / budgets
# ==========================================================================

MAX_OBJECT_BYTES = 5 * 1024 * 1024         # 5 MB - flag and skip
MAX_TOTAL_BYTES = 50 * 1024 * 1024         # 50 MB - abort the whole crawl
DEFAULT_DEPTH = 50
DEFAULT_TIMEOUT = 20
DEFAULT_MAX_PAGES = 5000
MAX_DECODE_BYTES = 4 * 1024 * 1024         # cap for expensive decode passes
MAX_OCR_PIXELS = 40_000_000                # refuse to OCR absurd images
MAX_LSB_PIXELS = 4_000_000                 # LSB sweep is 32 passes: cap it

PROJECT_ROOT = Path(__file__).resolve().parent
DATA_DIR = PROJECT_ROOT / "data"
PASSWORD_DIR = PROJECT_ROOT / "passwords"

PASSWORD_RE_BYTES = re.compile(rb"VISUALPING\{([0-9a-fA-F]{16})\}")
PASSWORD_RE_TEXT = re.compile(r"VISUALPING\{([0-9a-fA-F]{16})\}")
# Bare 16-hex with no wrapper: reported as a CANDIDATE, never stored as a password.
BARE_HEX_RE = re.compile(r"(?<![0-9a-fA-F])([0-9a-fA-F]{16})(?![0-9a-fA-F])")

URL_ATTRS = {
    "href", "src", "data-src", "data-href", "data-url", "data-source",
    "action", "poster", "data", "content", "cite", "background", "formaction",
    "longdesc", "manifest", "ping", "profile", "usemap", "xlink:href",
}
SRCSET_ATTRS = {"srcset", "data-srcset", "imagesrcset"}

PATHISH_RE = re.compile(
    r"""(?:https?://[^\s'"<>()\\]+)|(?:/[A-Za-z0-9._~\-/%]+(?:\?[^\s'"<>()\\]*)?)"""
)
EXT_PATHISH_RE = re.compile(
    r"""[A-Za-z0-9._~\-/%]+\.(?:html?|php|aspx?|js|mjs|json|xml|txt|csv|md|css|
        png|jpe?g|gif|webp|svg|ico|bmp|tiff?|pdf|zip|gz|tar|wasm|map|woff2?|ttf|
        otf|mp[34]|wav|ogg|webm|yaml|yml|ini|cfg|log|bak|sql|db)\b""",
    re.VERBOSE | re.IGNORECASE,
)
CSS_URL_RE = re.compile(r"""url\(\s*['"]?([^'")]+)['"]?\s*\)""", re.IGNORECASE)
CSS_IMPORT_RE = re.compile(r"""@import\s+['"]([^'"]+)['"]""", re.IGNORECASE)
JS_STRING_RE = re.compile(r"""['"`]([^'"`\n\r]{2,300})['"`]""")
META_REFRESH_RE = re.compile(r"""url\s*=\s*['"]?([^'";]+)""", re.IGNORECASE)
LINK_HEADER_RE = re.compile(r"<([^>]+)>")
B64_CANDIDATE_RE = re.compile(rb"[A-Za-z0-9+/]{24,}={0,2}")
HEX_CANDIDATE_RE = re.compile(rb"(?:[0-9a-fA-F]{2}){20,}")
# [86, 73, 83, ...] and [0x56, 0x49, ...] - 8 elements minimum
DEC_ARRAY_RE = re.compile(r"\[\s*(\d{1,7}(?:\s*,\s*\d{1,7}){7,})\s*,?\s*\]")
HEX_ARRAY_RE = re.compile(
    r"\[\s*(0[xX][0-9a-fA-F]{1,6}(?:\s*,\s*0[xX][0-9a-fA-F]{1,6}){7,})\s*,?\s*\]")

TEXTISH_HINTS = (
    "text/", "json", "xml", "javascript", "ecmascript", "csv", "html", "css",
    "svg", "yaml", "x-sh", "urlencoded",
)

SEED_PATHS = [
    "/", "/sitemap.xml", "/sitemap_index.xml", "/robots.txt", "/favicon.ico",
    "/manifest.json", "/site.webmanifest", "/.well-known/security.txt",
]

PNG_MAGIC = b"\x89PNG\r\n\x1a\n"
JPEG_MAGIC = b"\xff\xd8\xff"


# ==========================================================================
# Config
# ==========================================================================

def load_dotenv(path: Path) -> dict[str, str]:
    """Minimal .env parser (no dependency on python-dotenv)."""
    values: dict[str, str] = {}
    if not path.exists():
        return values
    for raw in path.read_text(encoding="utf-8", errors="replace").splitlines():
        line = raw.strip()
        if not line or line.startswith("#") or "=" not in line:
            continue
        if line.lower().startswith("export "):
            line = line[7:]
        key, _, val = line.partition("=")
        values[key.strip().upper()] = val.strip().strip('"').strip("'")
    return values


def pick(env: dict[str, str], *names: str, default: str | None = None) -> str | None:
    for n in names:
        v = env.get(n.upper()) or os.environ.get(n.upper())
        if v:
            return v
    return default


@dataclass
class Config:
    base_url: str
    username: str | None
    password: str | None
    depth: int = DEFAULT_DEPTH
    delay: float = 0.0
    timeout: int = DEFAULT_TIMEOUT
    max_pages: int = DEFAULT_MAX_PAGES
    max_object: int = MAX_OBJECT_BYTES
    max_total: int = MAX_TOTAL_BYTES
    verify_tls: bool = True
    host_header: str | None = None
    extra_hosts: set[str] = field(default_factory=set)
    do_images: bool = True
    do_pixels: bool = True
    do_ocr: bool = True
    ocr_lang: str = "eng"


def build_config(args: argparse.Namespace) -> Config:
    env = load_dotenv(PROJECT_ROOT / ".env")

    base = args.url or pick(env, "BASE_URL", "TARGET_URL", "SITE_URL")
    if not base:
        ip = pick(env, "SITE_IP", "TARGET_IP", "WEBSITE_IP", "HOST", "TARGET_HOST")
        if not ip:
            sys.exit("No target. Set BASE_URL or SITE_IP in .env, or pass --url.")
        scheme = pick(env, "SCHEME", "PROTOCOL", default="http")
        port = pick(env, "PORT", "SITE_PORT")
        base = f"{scheme}://{ip}" + (f":{port}" if port else "")
    if "://" not in base:
        base = "http://" + base

    # Windows: point at tesseract.exe from the UB Mannheim installer.
    tess = pick(env, "TESSERACT_CMD", "TESSERACT_PATH")
    if tess and HAVE_TESSERACT:
        pytesseract.pytesseract.tesseract_cmd = tess

    return Config(
        base_url=base.rstrip("/") + "/",
        username=pick(env, "HTTP_USERNAME", "USERNAME", "HTTP_USER", "USER", "AUTH_USER"),
        password=pick(env, "HTTP_PASSWORD", "PASSWORD", "HTTP_PASS", "PASS", "AUTH_PASS"),
        depth=args.depth,
        delay=args.delay,
        timeout=args.timeout,
        max_pages=args.max_pages,
        verify_tls=not args.insecure,
        host_header=pick(env, "HOST_HEADER"),
        extra_hosts={h.strip().lower() for h in (args.allow_host or []) if h.strip()},
        do_images=not args.no_images,
        do_pixels=not args.no_pixels,
        do_ocr=not args.no_ocr,
        ocr_lang=args.ocr_lang,
    )


# ==========================================================================
# URL helpers
# ==========================================================================

def normalize(url: str) -> str | None:
    if not url:
        return None
    url = url.strip()
    if url.lower().startswith(("javascript:", "mailto:", "tel:", "data:", "about:", "#")):
        return None
    url, _ = urldefrag(url)
    p = urlparse(url)
    if p.scheme not in ("http", "https") or not p.netloc:
        return None
    netloc = p.netloc.lower()
    if p.scheme == "http" and netloc.endswith(":80"):
        netloc = netloc[:-3]
    if p.scheme == "https" and netloc.endswith(":443"):
        netloc = netloc[:-4]
    return urlunparse((p.scheme.lower(), netloc, p.path or "/", p.params, p.query, ""))


def looks_like_a_trap(url: str) -> bool:
    """Generated infinite chains: /a/b/a/b/a/b/... and friends."""
    segs = [s for s in urlparse(url).path.split("/") if s]
    if len(segs) > 40:
        return True
    counts = Counter(segs)
    return bool(counts and counts.most_common(1)[0][1] > 4)


def safe_filename(url: str, seq: int, content_type: str) -> str:
    p = urlparse(url)
    name = (p.path.rstrip("/").rsplit("/", 1)[-1] or "index")
    if p.query:
        name += "__" + re.sub(r"[^A-Za-z0-9._-]", "_", p.query)[:60]
    name = re.sub(r"[^A-Za-z0-9._-]", "_", unquote(name))[:80]
    if "." not in name:
        ext = mimetypes.guess_extension((content_type or "").split(";")[0].strip()) or ".bin"
        name += ext
    return f"{seq:05d}_{name}"


# ==========================================================================
# Findings
# ==========================================================================

@dataclass
class Hit:
    code: str
    where: str
    context: str
    confidence: str = "exact"          # "exact" | "ocr" | "ocr-repaired"


@dataclass
class Candidate:
    """A bare 16-hex string with no VISUALPING{} wrapper: reported, not stored."""
    code: str
    where: str
    context: str


def _context(blob: bytes | str, start: int, end: int, pad: int = 60) -> str:
    if isinstance(blob, bytes):
        text = blob[max(0, start - pad): end + pad].decode("utf-8", errors="replace")
    else:
        text = blob[max(0, start - pad): end + pad]
    return re.sub(r"\s+", " ", text).strip()


def scan_bytes(blob: bytes, where: str) -> list[Hit]:
    return [Hit(m.group(1).decode("ascii").lower(), where, _context(blob, m.start(), m.end()))
            for m in PASSWORD_RE_BYTES.finditer(blob)]


def scan_text(text: str, where: str) -> list[Hit]:
    return [Hit(m.group(1).lower(), where, _context(text, m.start(), m.end()))
            for m in PASSWORD_RE_TEXT.finditer(text)]


def bare_hex_candidates(text: str, where: str) -> list[Candidate]:
    """16-hex runs that are NOT inside a VISUALPING{} match.

    These are reported for manual verification only. Writing them to
    ./passwords would poison the store with ETags and content hashes.
    """
    taken = {m.span(1) for m in PASSWORD_RE_TEXT.finditer(text)}
    out: list[Candidate] = []
    for m in BARE_HEX_RE.finditer(text):
        if m.span(1) in taken:
            continue
        # nginx ETags look like "6a8666a9-85a": a hyphen neighbour means noise.
        if text[max(0, m.start() - 1): m.start()] == "-" or text[m.end(): m.end() + 1] == "-":
            continue
        out.append(Candidate(m.group(1).lower(), where, _context(text, m.start(), m.end())))
    return out


# ==========================================================================
# Decoding layers
# ==========================================================================

def decode_charcode_arrays(text: str, where_prefix: str) -> list[Hit]:
    """[86,73,83,...] / [0x56,0x49,...] -> String.fromCharCode-style payloads."""
    hits: list[Hit] = []
    for rx, base in ((DEC_ARRAY_RE, 10), (HEX_ARRAY_RE, 16)):
        for m in rx.finditer(text):
            try:
                nums = [int(p.strip(), base) for p in m.group(1).split(",") if p.strip()]
            except ValueError:
                continue
            if not nums or not all(0 <= n <= 0x10FFFF for n in nums):
                continue
            with contextlib.suppress(ValueError):
                hits += scan_text("".join(chr(n) for n in nums),
                                  f"{where_prefix}:charcode-array")
    return hits


def utf16_views(blob: bytes) -> list[tuple[str, str]]:
    """UTF-16 text embedded in a binary container - both encodings, both alignments.

    This is what a UTF-16 EXIF UserComment looks like to a byte-level regex:
    V\\x00I\\x00S\\x00U\\x00... The interleaved nulls defeat an ASCII match.
    """
    views = []
    for enc in ("utf-16-le", "utf-16-be"):
        for offset in (0, 1):
            chunk = blob[offset:]
            chunk = chunk[: len(chunk) // 2 * 2]
            if chunk:
                views.append((f"{enc}+{offset}", chunk.decode(enc, errors="ignore")))
    return views


def deep_scan(blob: bytes, content_type: str, where_prefix: str) -> list[Hit]:
    """Raw scan plus every decoding layer we know about."""
    hits: list[Hit] = scan_bytes(blob, f"{where_prefix}:raw")
    small = len(blob) <= MAX_DECODE_BYTES
    is_textish = any(h in (content_type or "").lower() for h in TEXTISH_HINTS)

    if is_textish and small:
        text = blob.decode("utf-8", errors="replace")
        for label, view in (
            ("urldecoded", unquote(text)),
            ("html-entities", html.unescape(text)),
            ("rot13", codecs.encode(text, "rot_13")),
        ):
            if view != text:
                hits += scan_text(view, f"{where_prefix}:{label}")
        with contextlib.suppress(UnicodeDecodeError, UnicodeEncodeError, ValueError):
            esc = codecs.decode(text.encode("utf-8", "ignore"), "unicode_escape")
            if esc != text:
                hits += scan_text(esc, f"{where_prefix}:unicode-escape")
        hits += decode_charcode_arrays(text, where_prefix)

    if small:
        if b"\x00" in blob[:8192]:      # cheap gate: only binaries carry UTF-16
            for label, view in utf16_views(blob):
                hits += scan_text(view, f"{where_prefix}:{label}")
        for m in list(B64_CANDIDATE_RE.finditer(blob))[:800]:
            chunk = m.group(0)
            with contextlib.suppress(binascii.Error, ValueError):
                hits += scan_bytes(
                    base64.b64decode(chunk + b"=" * (-len(chunk) % 4), validate=False),
                    f"{where_prefix}:base64")
        for m in list(HEX_CANDIDATE_RE.finditer(blob))[:800]:
            with contextlib.suppress(binascii.Error, ValueError):
                hits += scan_bytes(binascii.unhexlify(m.group(0)), f"{where_prefix}:hex")

    if blob[:2] == b"\x1f\x8b":
        with contextlib.suppress(OSError, EOFError):
            hits += scan_bytes(gzip.decompress(blob), f"{where_prefix}:gzip")

    if blob[:2] == b"PK":
        with contextlib.suppress(zipfile.BadZipFile, RuntimeError, OSError):
            with zipfile.ZipFile(io.BytesIO(blob)) as zf:
                for info in zf.infolist()[:200]:
                    if info.file_size <= MAX_DECODE_BYTES:
                        with contextlib.suppress(KeyError, RuntimeError, OSError):
                            hits += scan_bytes(zf.read(info),
                                               f"{where_prefix}:zip[{info.filename}]")

    if blob[:5] == b"%PDF-":
        hits += scan_pdf(blob, where_prefix)

    return hits


def scan_pdf(blob: bytes, where_prefix: str) -> list[Hit]:
    hits: list[Hit] = []
    for m in re.finditer(rb"stream\r?\n(.*?)endstream", blob, re.DOTALL):
        with contextlib.suppress(zlib.error):
            hits += scan_bytes(zlib.decompress(m.group(1)), f"{where_prefix}:pdf-stream")
    with contextlib.suppress(Exception):
        import pypdf                                        # optional
        reader = pypdf.PdfReader(io.BytesIO(blob))
        for i, page in enumerate(reader.pages):
            hits += scan_text(page.extract_text() or "", f"{where_prefix}:pdf-page{i + 1}")
        if reader.metadata:
            hits += scan_text(str(reader.metadata), f"{where_prefix}:pdf-metadata")
    return hits


# ==========================================================================
# Image analysis - container structure
# ==========================================================================

def png_chunks(blob: bytes):
    """Yield (chunk_type, data, offset_after_chunk)."""
    i, n = 8, len(blob)
    while i + 8 <= n:
        try:
            length = struct.unpack(">I", blob[i:i + 4])[0]
        except struct.error:
            return
        ctype = blob[i + 4:i + 8].decode("latin1", "replace")
        yield ctype, blob[i + 8:i + 8 + length], i + 12 + length
        if ctype == "IEND":
            return
        i += 12 + length


def jpeg_segments(blob: bytes):
    """Yield (marker_byte, payload) for every segment up to the scan data."""
    i, n = 2, len(blob)
    while i + 3 < n:
        if blob[i] != 0xFF:
            i += 1
            continue
        marker = blob[i + 1]
        if marker in (0xD8, 0xD9, 0x01) or 0xD0 <= marker <= 0xD7:
            i += 2
            continue
        length = int.from_bytes(blob[i + 2:i + 4], "big")
        yield marker, blob[i + 4:i + 2 + length]
        if marker == 0xDA:                                  # start of scan
            return
        i += 2 + length


def decode_exif_user_comment(raw: bytes) -> str:
    """EXIF UserComment carries an 8-byte character-code prefix.

    The UNICODE variant is UTF-16, which is exactly why an ASCII byte regex
    walks straight past a password stored here.
    """
    if len(raw) < 8:
        return raw.decode("utf-8", "replace")
    prefix, payload = raw[:8], raw[8:]
    if prefix.startswith(b"UNICODE"):
        for enc in ("utf-16-le", "utf-16-be"):
            with contextlib.suppress(UnicodeDecodeError):
                text = payload.decode(enc).rstrip("\x00")
                if text and all(c.isprintable() or c in "\r\n\t" for c in text):
                    return text
        return payload.decode("utf-16-le", "replace").rstrip("\x00")
    if prefix.startswith(b"ASCII") or prefix == b"\x00" * 8:
        return payload.decode("ascii", "replace").rstrip("\x00")
    return payload.decode("utf-8", "replace").rstrip("\x00")


def image_metadata_fields(blob: bytes) -> list[tuple[str, str]]:
    """Every named metadata field in the container, as (field_name, value)."""
    fields: list[tuple[str, str]] = []

    # --- PNG textual chunks + trailing data --------------------------------
    if blob.startswith(PNG_MAGIC):
        end_offset = len(blob)
        for ctype, data, nxt in png_chunks(blob):
            if ctype == "tEXt":
                key, _, val = data.partition(b"\x00")
                fields.append((f"png:tEXt[{key.decode('latin1', 'replace')}]",
                               val.decode("latin1", "replace")))
            elif ctype == "zTXt":
                key, _, rest = data.partition(b"\x00")
                with contextlib.suppress(zlib.error, IndexError):
                    fields.append((f"png:zTXt[{key.decode('latin1', 'replace')}]",
                                   zlib.decompress(rest[1:]).decode("latin1", "replace")))
            elif ctype == "iTXt":
                parts = data.split(b"\x00", 5)
                if len(parts) >= 6:
                    fields.append((f"png:iTXt[{parts[0].decode('latin1', 'replace')}]",
                                   parts[5].decode("utf-8", "replace")))
            elif ctype not in ("IHDR", "IDAT", "IEND", "PLTE"):
                fields.append((f"png:{ctype}", data[:4000].decode("latin1", "replace")))
            if ctype == "IEND":
                end_offset = nxt
        if end_offset < len(blob):
            fields.append(("png:trailing-after-IEND",
                           blob[end_offset:].decode("latin1", "replace")))

    # --- JPEG COM + APP segments -------------------------------------------
    if blob.startswith(JPEG_MAGIC):
        for marker, payload in jpeg_segments(blob):
            if marker == 0xFE:                              # COM
                fields.append(("jpeg:COM",
                               payload.decode("utf-8", "replace").rstrip("\x00")))
            elif 0xE0 <= marker <= 0xEF and marker != 0xE1:  # APPn except EXIF
                fields.append((f"jpeg:APP{marker - 0xE0}",
                               payload[:4000].decode("latin1", "replace")))
        eoi = blob.rfind(b"\xff\xd9")
        if eoi != -1 and eoi + 2 < len(blob):
            fields.append(("jpeg:trailing-after-EOI",
                           blob[eoi + 2:].decode("latin1", "replace")))

    # --- EXIF via PIL, every IFD -------------------------------------------
    if HAVE_PIL:
        with contextlib.suppress(Exception):
            im = Image.open(io.BytesIO(blob))
            for key, val in (im.info or {}).items():
                if key == "exif":
                    continue
                if isinstance(val, bytes):
                    val = val.decode("utf-8", "replace")
                if isinstance(val, str) and val.strip():
                    fields.append((f"info[{key}]", val))
            exif = im.getexif()
            ifds = [("exif", exif)]
            for name, tag in (("exif-sub", 0x8769), ("gps", 0x8825), ("interop", 0xA005)):
                with contextlib.suppress(Exception):
                    sub = exif.get_ifd(tag)
                    if sub:
                        ifds.append((name, sub))
            for ifd_name, ifd in ifds:
                for tag, val in ifd.items():
                    name = ExifTags.TAGS.get(tag) or ExifTags.GPSTAGS.get(tag) or f"0x{tag:04X}"
                    if name == "UserComment" and isinstance(val, bytes):
                        val = decode_exif_user_comment(val)
                    elif isinstance(val, bytes):
                        val = val.decode("utf-8", "replace")
                    if isinstance(val, str) and val.strip():
                        fields.append((f"{ifd_name}:{name}", val))
    return fields


# ==========================================================================
# Image analysis - pixels
# ==========================================================================

def fit_synthetic_channel(chan) -> dict | None:
    """Fit c(x,y) = (c0 + ax*x + ay*y + k*(x XOR y)) mod 256.

    Procedurally generated decoy images (colour fields, gradients) match this
    exactly. An exact fit proves every pixel is determined by four parameters,
    so there is no capacity for a hidden payload. Returns params, or None.
    """
    h, w = chan.shape
    if h < 3 or w < 3:
        return None
    x = np.arange(w)[None, :]
    y = np.arange(h)[:, None]
    xor = np.bitwise_xor(np.arange(w)[None, :], np.arange(h)[:, None])
    c0 = int(chan[0, 0])
    a = (int(chan[1, 1]) - c0) % 256          # ax + ay   (1 XOR 1 == 0)
    b = (int(chan[1, 0]) - c0) % 256          # ay + k    (0 XOR 1 == 1)

    # 2 is not invertible mod 256, so sweep k. Screen each candidate on a small
    # corner first - on a big photo a full-array compare 256 times is wasteful.
    ch, cw = min(h, 24), min(w, 24)
    corner = chan[:ch, :cw]
    cx, cy, cxor = x[:, :cw], y[:ch, :], xor[:ch, :cw]
    for k in range(256):
        ay = (b - k) % 256
        ax = (a - ay) % 256
        if not np.array_equal((c0 + ax * cx + ay * cy + k * cxor) % 256, corner):
            continue
        if np.array_equal((c0 + ax * x + ay * y + k * xor) % 256, chan):
            return {"c0": c0, "ax": ax, "ay": ay, "k_xor": k}
    return None


def _bits_to_bytes(bits) -> bytes:
    usable = len(bits) // 8 * 8
    return np.packbits(bits[:usable].astype(np.uint8)).tobytes()


def analyze_pixels(blob: bytes, where_prefix: str) -> tuple[list[Hit], dict]:
    """Synthetic-model fit, then LSB bit-plane extraction if anything remains."""
    hits: list[Hit] = []
    notes: dict = {}
    if not (HAVE_PIL and HAVE_NUMPY):
        return hits, {"skipped": "Pillow/numpy not installed"}

    try:
        im = Image.open(io.BytesIO(blob))
        if im.mode not in ("RGB", "L"):
            im = im.convert("RGB")
        arr = np.array(im).astype(int)
    except Exception as exc:
        return hits, {"error": f"decode failed: {exc}"}

    if arr.ndim == 2:
        arr = arr[:, :, None]
    h, w, nch = arr.shape
    notes["size"] = [w, h]

    models = [fit_synthetic_channel(arr[:, :, ch]) for ch in range(nch)]
    notes["synthetic_model"] = models
    notes["fully_synthetic"] = all(m is not None for m in models)
    if notes["fully_synthetic"]:
        notes["conclusion"] = ("procedurally generated: every pixel is determined "
                               "by the model, so no pixel payload is possible")
        return hits, notes

    # --- LSB bit-plane extraction -----------------------------------------
    if h * w > MAX_LSB_PIXELS:
        notes["lsb"] = f"skipped: {h * w:,} pixels over the {MAX_LSB_PIXELS:,} cap"
        return hits, notes
    for bit in (0, 1):
        for order, oriented in (("row", arr), ("col", np.transpose(arr, (1, 0, 2)))):
            planes = [("all", oriented.reshape(-1))]
            planes += [(f"ch{ch}", oriented[:, :, ch].reshape(-1)) for ch in range(nch)]
            for label, flat in planes:
                bits = ((flat >> bit) & 1).astype(np.uint8)
                for bitorder in ("msb", "lsb"):
                    seq = bits if bitorder == "msb" else bits.reshape(-1, 8)[:, ::-1].reshape(-1)
                    tag = f"bit{bit}/{order}/{label}/{bitorder}"
                    found = scan_bytes(_bits_to_bytes(seq), f"{where_prefix}:lsb[{tag}]")
                    if found:
                        hits += found
                        notes.setdefault("lsb_hits", []).append(tag)
    return hits, notes


# ==========================================================================
# Image analysis - OCR
# ==========================================================================

OCR_CONFUSIONS = {
    "O": "0", "o": "0", "Q": "0", "D": "0", "U": "0",
    "I": "1", "l": "1", "|": "1", "!": "1", "i": "1", "[": "1", "]": "1",
    "Z": "2", "z": "2", "S": "5", "s": "5", "G": "6", "T": "7", "?": "7",
    "B": "8", "g": "9", "q": "9", "A": "4", "$": "5", "%": "8", "&": "8",
}
LOOSE_BRACE_RE = re.compile(r"[\{\(\[]([^\}\)\]]{14,20})[\}\)\]]")


def ocr_repair_hex(raw: str) -> str | None:
    """Map OCR confusions onto hex, leaving genuine hex digits untouched.

    Deliberately conservative: 'b' stays 'b' (valid hex), only non-hex glyphs
    get remapped, and anything unmappable rejects the whole candidate.
    """
    out = []
    for ch in raw:
        if ch in " \t\n\r_-":
            continue
        if ch in "0123456789abcdefABCDEF":
            out.append(ch.lower())
        elif ch in OCR_CONFUSIONS:
            out.append(OCR_CONFUSIONS[ch])
        else:
            return None
    repaired = "".join(out)
    return repaired if len(repaired) == 16 else None


SPACED_PASSWORD_RE = re.compile(
    r"V\s*I\s*S\s*U\s*A\s*L\s*P\s*I\s*N\s*G\s*\{([^}]{0,48})\}", re.IGNORECASE)


def normalize_ocr_text(text: str) -> str:
    """OCR sprays whitespace into the token: 'VISUALPING {e1c2 e40c...}'.

    Collapse it back so the exact regex gets a fair chance before we fall
    through to lossy confusion-repair.
    """
    return SPACED_PASSWORD_RE.sub(
        lambda m: "VISUALPING{" + re.sub(r"\s+", "", m.group(1)) + "}", text)


def ocr_image(blob: bytes, lang: str) -> list[str]:
    """Grayscale, upscale, contrast-stretch, then read with several PSM modes.

    Returns one string per preprocessing/PSM variant so the caller can look for
    agreement between independent reads.
    """
    im = Image.open(io.BytesIO(blob))
    if im.width * im.height > MAX_OCR_PIXELS:
        raise ValueError("image too large to OCR")
    im = im.convert("L")
    longest = max(im.width, im.height)
    if longest < 1200:                          # small scans need upscaling first
        scale = max(2, min(8, 1200 // max(1, longest)))
        im = im.resize((im.width * scale, im.height * scale), Image.LANCZOS)
    im = ImageOps.autocontrast(im)

    variants = [im, ImageOps.invert(im), im.point(lambda p: 255 if p > 140 else 0)]
    texts: list[str] = []
    for variant in variants:
        for psm in (6, 11, 7, 3):
            with contextlib.suppress(Exception):
                txt = pytesseract.image_to_string(variant, lang=lang, config=f"--psm {psm}")
                if txt.strip():
                    texts.append(txt)
    return texts


def _codes_in_one_read(text: str) -> dict[str, tuple[str, str]]:
    """{code: (kind, context)} for a single OCR variant. Exact wins over repaired."""
    out: dict[str, tuple[str, str]] = {}
    norm = normalize_ocr_text(text)
    for m in PASSWORD_RE_TEXT.finditer(norm):
        out[m.group(1).lower()] = ("read", _context(norm, m.start(), m.end()))
    for m in LOOSE_BRACE_RE.finditer(norm):
        repaired = ocr_repair_hex(m.group(1))
        if not repaired or repaired in out:
            continue
        # Only trust a repair if the run-up really looks like the VISUALPING prefix.
        prefix = re.sub(r"[^A-Za-z]", "", norm[max(0, m.start() - 16):m.start()])[-10:].upper()
        if SequenceMatcher(None, prefix, "VISUALPING").ratio() < 0.6:
            continue
        out[repaired] = ("repaired", _context(norm, m.start(), m.end()))
    return out


def scan_ocr_reads(texts: list[str], where_prefix: str) -> list[Hit]:
    """Cross-check independent OCR variants and grade each code by agreement.

    A code read cleanly by two or more variants is far more trustworthy than
    one rescued by character substitution in a single pass, so they are graded
    differently and the weaker grade is surfaced for manual verification.
    """
    votes: dict[str, list[str]] = {}
    contexts: dict[str, str] = {}
    for text in texts:
        for code, (kind, ctx) in _codes_in_one_read(text).items():
            votes.setdefault(code, []).append(kind)
            contexts.setdefault(code, ctx)

    hits: list[Hit] = []
    for code, kinds in votes.items():
        clean = kinds.count("read")
        if clean >= 2:
            conf, where = "ocr", f"{where_prefix}:ocr"
        elif clean == 1 and len(kinds) >= 2:
            conf, where = "ocr", f"{where_prefix}:ocr"
        else:
            conf, where = "ocr-repaired", f"{where_prefix}:ocr-repaired"
        hits.append(Hit(code, where, contexts[code], conf))
    return hits


# ==========================================================================
# Image analysis - orchestration
# ==========================================================================

def analyze_image(blob: bytes, cfg: Config, where_prefix: str = "image"
                  ) -> tuple[list[Hit], list[Candidate], dict, str]:
    """Metadata -> pixels -> OCR. Returns (hits, candidates, notes, ocr_text)."""
    hits: list[Hit] = []
    cands: list[Candidate] = []
    notes: dict = {}
    ocr_text = ""

    # 1. Metadata: every field scanned individually, in its decoded form.
    for name, value in image_metadata_fields(blob):
        where = f"{where_prefix}:{name}"
        hits += scan_text(value, where)
        hits += decode_charcode_arrays(value, where)
        cands += bare_hex_candidates(value, where)
        notes.setdefault("metadata_fields", []).append({"field": name, "value": value[:200]})

    # 2. Pixel domain.
    pixel_notes: dict = {}
    if cfg.do_pixels:
        pixel_hits, pixel_notes = analyze_pixels(blob, where_prefix)
        hits += pixel_hits
        notes["pixels"] = pixel_notes

    # 3. OCR - skipped for provably synthetic images (nothing can be drawn there).
    if cfg.do_ocr and HAVE_TESSERACT and HAVE_PIL:
        if pixel_notes.get("fully_synthetic"):
            notes["ocr"] = "skipped: image is procedurally generated"
        else:
            try:
                reads = ocr_image(blob, cfg.ocr_lang)
                hits += scan_ocr_reads(reads, where_prefix)
                ocr_text = "\n\n---\n\n".join(reads)
                notes["ocr"] = {"variants": len(reads), "chars": len(ocr_text)}
            except Exception as exc:
                notes["ocr"] = {"error": str(exc)}
    elif cfg.do_ocr:
        notes["ocr"] = "unavailable: pytesseract/tesseract not installed"

    return hits, cands, notes, ocr_text


def is_image(blob: bytes, content_type: str) -> bool:
    return (blob.startswith(PNG_MAGIC) or blob.startswith(JPEG_MAGIC)
            or blob[:6] in (b"GIF87a", b"GIF89a") or blob[:2] == b"BM"
            or (blob[:4] == b"RIFF" and blob[8:12] == b"WEBP")
            or (content_type or "").lower().startswith("image/"))


# ==========================================================================
# Link extraction
# ==========================================================================

def links_from_html(body: bytes, base: str) -> set[str]:
    found: set[str] = set()
    try:
        soup = BeautifulSoup(body, "html.parser")
    except Exception:
        return found

    base_tag = soup.find("base", href=True)
    if base_tag:
        base = urljoin(base, base_tag["href"])

    for tag in soup.find_all(True):
        for attr, value in list(tag.attrs.items()):
            for v in (value if isinstance(value, list) else [value]):
                if not isinstance(v, str) or not v.strip():
                    continue
                low = attr.lower()
                if low in SRCSET_ATTRS:
                    for part in v.split(","):
                        cand = part.strip().split()[0] if part.strip() else ""
                        if cand:
                            found.add(urljoin(base, cand))
                elif low in URL_ATTRS:
                    if low == "content":
                        if tag.name == "meta":
                            m = META_REFRESH_RE.search(v)
                            if m:
                                found.add(urljoin(base, m.group(1).strip()))
                            elif PATHISH_RE.fullmatch(v.strip()):
                                found.add(urljoin(base, v.strip()))
                    else:
                        found.add(urljoin(base, v.strip()))
                else:
                    for m in PATHISH_RE.finditer(v):
                        found.add(urljoin(base, m.group(0)))
                    for m in CSS_URL_RE.finditer(v):
                        found.add(urljoin(base, m.group(1)))

    for style in soup.find_all("style"):
        found |= links_from_css((style.string or "").encode("utf-8", "replace"), base)
    for script in soup.find_all("script"):
        if script.string:
            found |= links_from_js(script.string.encode("utf-8", "replace"), base)

    for m in re.finditer(rb"<!--(.*?)-->", body, re.DOTALL):
        for mm in PATHISH_RE.finditer(m.group(1).decode("utf-8", "replace")):
            found.add(urljoin(base, mm.group(0)))
    return found


def links_from_css(body: bytes, base: str) -> set[str]:
    text = body.decode("utf-8", errors="replace")
    return ({urljoin(base, m.group(1).strip()) for m in CSS_URL_RE.finditer(text)}
            | {urljoin(base, m.group(1).strip()) for m in CSS_IMPORT_RE.finditer(text)})


def links_from_js(body: bytes, base: str) -> set[str]:
    text = body.decode("utf-8", errors="replace")
    out: set[str] = set()
    for m in JS_STRING_RE.finditer(text):
        s = m.group(1).strip()
        if not s or (" " in s and not s.startswith(("/", "http"))):
            continue
        if s.startswith(("http://", "https://", "/", "./", "../")) or EXT_PATHISH_RE.fullmatch(s):
            out.add(urljoin(base, s))
    for m in PATHISH_RE.finditer(text):
        out.add(urljoin(base, m.group(0)))
    return out


def links_from_structured(body: bytes, base: str) -> set[str]:
    text = body.decode("utf-8", errors="replace")
    out: set[str] = set()
    for m in re.finditer(r"<loc>\s*([^<\s]+)\s*</loc>", text, re.IGNORECASE):
        out.add(urljoin(base, m.group(1)))
    for m in re.finditer(r"""(?:href|src|url)\s*=\s*["']([^"']+)["']""", text, re.IGNORECASE):
        out.add(urljoin(base, m.group(1)))
    for m in PATHISH_RE.finditer(text):
        out.add(urljoin(base, m.group(0)))
    for m in EXT_PATHISH_RE.finditer(text):
        out.add(urljoin(base, m.group(0)))
    return out


def extract_links(body: bytes, content_type: str, url: str) -> set[str]:
    ct = (content_type or "").lower()
    if "html" in ct or body[:200].lstrip()[:9].lower() in (b"<!doctype", b"<html"):
        return links_from_html(body, url)
    if "css" in ct:
        return links_from_css(body, url)
    if "javascript" in ct or "ecmascript" in ct or url.endswith((".js", ".mjs")):
        return links_from_js(body, url)
    if any(h in ct for h in ("json", "xml", "svg", "text/", "csv", "yaml")):
        return links_from_structured(body, url)
    return set()


# ==========================================================================
# Password store (./passwords/{hex}.txt)
# ==========================================================================

class PasswordStore:
    def __init__(self, directory: Path, run_id: str):
        self.dir = directory
        self.run_id = run_id
        self.dir.mkdir(parents=True, exist_ok=True)
        self.new_codes: set[str] = set()
        self.new_sources = 0

    @staticmethod
    def _source_of(line: str) -> str:
        return line.rsplit(" found ", 1)[0].strip() if " found " in line else line.strip()

    def record(self, code: str, source: str) -> bool:
        """True if this (code, source) pair was newly written."""
        path = self.dir / f"{code}.txt"
        existing = []
        if path.exists():
            existing = [ln for ln in path.read_text(encoding="utf-8").splitlines() if ln.strip()]
        if any(self._source_of(ln) == source for ln in existing):
            return False
        with path.open("a", encoding="utf-8") as fh:
            fh.write(f"{source} found {self.run_id}\n")
        if not existing:
            self.new_codes.add(code)
        self.new_sources += 1
        return True


# ==========================================================================
# Crawler
# ==========================================================================

class Crawler:
    def __init__(self, cfg: Config, run_id: str):
        self.cfg = cfg
        self.run_id = run_id
        self.run_dir = DATA_DIR / run_id
        self.obj_dir = self.run_dir / "objects"
        self.ocr_dir = self.run_dir / "ocr"
        self.obj_dir.mkdir(parents=True, exist_ok=True)

        self.manifest = (self.run_dir / "manifest.jsonl").open("a", encoding="utf-8")
        self.findings = (self.run_dir / "findings.jsonl").open("a", encoding="utf-8")
        self.candidates_fh = (self.run_dir / "candidates.jsonl").open("a", encoding="utf-8")

        self.session = requests.Session()
        if cfg.username is not None:
            self.session.auth = HTTPBasicAuth(cfg.username, cfg.password or "")
        self.session.headers.update({"User-Agent": "vp-challenge-crawler/2.0", "Accept": "*/*"})
        if cfg.host_header:
            self.session.headers["Host"] = cfg.host_header

        self.host = urlparse(cfg.base_url).netloc.lower()
        self.allowed_hosts = {self.host} | cfg.extra_hosts

        self.store = PasswordStore(PASSWORD_DIR, run_id)
        self.seen: set[str] = set()
        self.queue: deque[tuple[str, int, str]] = deque()
        self.total_bytes = 0
        self.fetched = 0
        self.flagged: list[dict] = []
        self.aborted = False
        self.codes_seen: set[str] = set()
        self.low_confidence: set[str] = set()
        self.candidate_codes: dict[str, str] = {}

    # -- queue ------------------------------------------------------------
    def enqueue(self, url: str, depth: int, referrer: str) -> None:
        norm = normalize(url)
        if not norm or norm in self.seen:
            return
        if urlparse(norm).netloc.lower() not in self.allowed_hosts:
            return
        if depth > self.cfg.depth or looks_like_a_trap(norm):
            return
        self.seen.add(norm)
        self.queue.append((norm, depth, referrer))

    # -- reporting --------------------------------------------------------
    def log_record(self, rec: dict) -> None:
        self.manifest.write(json.dumps(rec, ensure_ascii=False, default=str) + "\n")
        self.manifest.flush()

    def handle_hits(self, hits: list[Hit], url: str) -> None:
        for hit in hits:
            source = f"{url} [{hit.where}]"
            if hit.confidence != "exact":
                source += f" ({hit.confidence})"
                self.low_confidence.add(hit.code)
            is_new = self.store.record(hit.code, source)
            self.codes_seen.add(hit.code)
            self.findings.write(json.dumps({
                "run_id": self.run_id, "code": hit.code, "url": url, "where": hit.where,
                "confidence": hit.confidence, "context": hit.context, "new_source": is_new,
            }, ensure_ascii=False) + "\n")
            self.findings.flush()
            if is_new:
                tag = "" if hit.confidence == "exact" else f"  ({hit.confidence})"
                print(f"    [PASSWORD] VISUALPING{{{hit.code}}}  <- {hit.where}{tag}")

    def handle_candidates(self, cands: list[Candidate], url: str) -> None:
        for c in cands:
            if c.code in self.codes_seen:
                continue
            self.candidates_fh.write(json.dumps({
                "run_id": self.run_id, "code": c.code, "url": url,
                "where": c.where, "context": c.context,
            }, ensure_ascii=False) + "\n")
            self.candidates_fh.flush()
            if c.code not in self.candidate_codes:
                self.candidate_codes[c.code] = f"{url} [{c.where}]"
                print(f"    [candidate] {c.code}  <- {c.where}  (bare hex, unwrapped)")

    # -- fetch ------------------------------------------------------------
    def fetch(self, url: str, depth: int, referrer: str) -> None:
        headers = {"Referer": referrer} if referrer else {}
        try:
            resp = self.session.get(url, stream=True, timeout=self.cfg.timeout,
                                    verify=self.cfg.verify_tls, headers=headers,
                                    allow_redirects=True)
        except requests.RequestException as exc:
            print(f"  !! {url}: {exc}")
            self.log_record({"url": url, "depth": depth, "error": str(exc)})
            return

        ctype = resp.headers.get("Content-Type", "")
        declared = resp.headers.get("Content-Length")

        if declared and declared.isdigit() and int(declared) > self.cfg.max_object:
            resp.close()
            self.flag(url, depth, int(declared), "content-length over limit", ctype)
            return

        buf = bytearray()
        oversize = False
        try:
            for chunk in resp.iter_content(64 * 1024):
                buf.extend(chunk)
                if len(buf) > self.cfg.max_object:
                    oversize = True
                    break
        except requests.RequestException as exc:
            resp.close()
            self.log_record({"url": url, "depth": depth, "error": f"stream: {exc}"})
            return
        finally:
            resp.close()

        if oversize:
            self.flag(url, depth, len(buf), "body exceeded limit mid-stream", ctype)
            return

        body = bytes(buf)
        self.total_bytes += len(body)
        self.fetched += 1

        fname = safe_filename(resp.url, self.fetched, ctype)
        (self.obj_dir / fname).write_bytes(body)
        header_text = "\n".join(f"{k}: {v}" for k, v in resp.headers.items())
        record = {
            "run_id": self.run_id, "url": url, "final_url": resp.url, "depth": depth,
            "referrer": referrer, "status": resp.status_code, "content_type": ctype,
            "bytes": len(body), "object": f"objects/{fname}",
            "headers": dict(resp.headers),
            "redirects": [r.url for r in resp.history],
            "cookies": {c.name: c.value for c in resp.cookies},
            "fetched_at": datetime.now().isoformat(timespec="seconds"),
        }
        print(f"  [{resp.status_code}] d{depth} {len(body):>9,}B  {url}")

        # --- scan: body, headers, url -------------------------------------
        hits = deep_scan(body, ctype, "body")
        hits += scan_text(header_text, "headers")
        hits += scan_text(unquote(resp.url), "url")
        for r in resp.history:
            hits += scan_text("\n".join(f"{k}: {v}" for k, v in r.headers.items()),
                              f"redirect-headers[{r.status_code}]")
        candidates = bare_hex_candidates(header_text, "headers")

        # --- scan: imagery -------------------------------------------------
        if self.cfg.do_images and is_image(body, ctype):
            img_hits, img_cands, notes, ocr_text = analyze_image(body, self.cfg, "image")
            hits += img_hits
            candidates += img_cands
            record["image_analysis"] = notes
            if ocr_text.strip():
                self.ocr_dir.mkdir(parents=True, exist_ok=True)
                (self.ocr_dir / f"{fname}.txt").write_text(ocr_text, encoding="utf-8")
                record["ocr_text"] = f"ocr/{fname}.txt"

        self.log_record(record)
        self.handle_hits(hits, resp.url)
        self.handle_candidates(candidates, resp.url)

        # --- links ----------------------------------------------------------
        for link_header in resp.headers.get("Link", "").split(","):
            m = LINK_HEADER_RE.search(link_header)
            if m:
                self.enqueue(urljoin(resp.url, m.group(1)), depth + 1, url)
        if resp.history:
            self.seen.add(normalize(resp.url) or resp.url)
        for link in extract_links(body, ctype, resp.url):
            self.enqueue(link, depth + 1, resp.url)

    def flag(self, url: str, depth: int, size: int, reason: str, ctype: str) -> None:
        entry = {"run_id": self.run_id, "url": url, "depth": depth, "bytes": size,
                 "content_type": ctype, "reason": reason, "downloaded": False}
        self.flagged.append(entry)
        self.log_record(entry | {"flagged": True})
        with (self.run_dir / "flagged.jsonl").open("a", encoding="utf-8") as fh:
            fh.write(json.dumps(entry) + "\n")
        print(f"  [FLAG] >{self.cfg.max_object // (1024 * 1024)}MB, not downloaded: "
              f"{url} ({reason})")

    # -- main loop --------------------------------------------------------
    def run(self, started: float) -> dict:
        for path in SEED_PATHS:
            self.enqueue(urljoin(self.cfg.base_url, path), 0, "")

        while self.queue:
            if self.total_bytes >= self.cfg.max_total:
                self.aborted = True
                print(f"\n!! ABORT: downloaded {self.total_bytes:,}B >= "
                      f"{self.cfg.max_total:,}B budget.")
                break
            if self.fetched >= self.cfg.max_pages:
                self.aborted = True
                print(f"\n!! STOP: hit --max-pages ({self.cfg.max_pages}).")
                break
            url, depth, referrer = self.queue.popleft()
            self.fetch(url, depth, referrer)
            if self.cfg.delay:
                time.sleep(self.cfg.delay)

        return self.summarize(started)

    def summarize(self, started: float, interrupted: bool = False) -> dict:
        summary = {
            "run_id": self.run_id,
            "base_url": self.cfg.base_url,
            "started": datetime.fromtimestamp(started).isoformat(timespec="seconds"),
            "duration_s": round(time.time() - started, 1),
            "objects_fetched": self.fetched,
            "total_bytes": self.total_bytes,
            "queue_remaining": len(self.queue),
            "urls_discovered": len(self.seen),
            "flagged_objects": self.flagged,
            "aborted": self.aborted,
            "interrupted": interrupted,
            "max_depth": self.cfg.depth,
            "ocr_enabled": bool(self.cfg.do_ocr and HAVE_TESSERACT),
            "unique_passwords": sorted(self.codes_seen),
            "low_confidence_passwords": sorted(self.low_confidence),
            "bare_hex_candidates": self.candidate_codes,
            "new_password_files": sorted(self.store.new_codes),
            "new_sources_recorded": self.store.new_sources,
        }
        (self.run_dir / "run.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
        for fh in (self.manifest, self.findings, self.candidates_fh):
            with contextlib.suppress(Exception):
                fh.close()
        return summary


# ==========================================================================
# Entry point
# ==========================================================================

def main() -> None:
    ap = argparse.ArgumentParser(description="VisualPing challenge crawler")
    ap.add_argument("--url", help="override BASE_URL from .env")
    ap.add_argument("--depth", type=int, default=DEFAULT_DEPTH)
    ap.add_argument("--delay", type=float, default=0.0, help="seconds between requests")
    ap.add_argument("--timeout", type=int, default=DEFAULT_TIMEOUT)
    ap.add_argument("--max-pages", type=int, default=DEFAULT_MAX_PAGES)
    ap.add_argument("--insecure", action="store_true", help="skip TLS verification")
    ap.add_argument("--allow-host", action="append", help="extra host to crawl (repeatable)")
    ap.add_argument("--no-images", action="store_true", help="skip all image analysis")
    ap.add_argument("--no-pixels", action="store_true", help="skip model fit / LSB analysis")
    ap.add_argument("--no-ocr", action="store_true", help="skip OCR")
    ap.add_argument("--ocr-lang", default="eng")
    args = ap.parse_args()

    cfg = build_config(args)
    run_id = datetime.now().strftime("%Y%m%d-%H%M%S")

    if cfg.do_ocr and HAVE_TESSERACT:
        ocr_state = "on"
    elif cfg.do_ocr:
        ocr_state = "OFF - tesseract/pytesseract not found"
    else:
        ocr_state = "off (--no-ocr)"
    pixel_state = ("on" if (cfg.do_pixels and HAVE_PIL and HAVE_NUMPY)
                   else "OFF - needs Pillow+numpy" if cfg.do_pixels else "off")

    print(f"Run ID : {run_id}")
    print(f"Target : {cfg.base_url}")
    print(f"Auth   : {'basic as ' + cfg.username if cfg.username else 'none'}")
    print(f"Budget : {cfg.max_object // (1024 * 1024)}MB/object, "
          f"{cfg.max_total // (1024 * 1024)}MB total, depth {cfg.depth}")
    print(f"Images : metadata {'on' if cfg.do_images else 'off'}, "
          f"pixels {pixel_state}, ocr {ocr_state}\n")

    crawler = Crawler(cfg, run_id)
    started = time.time()
    try:
        summary = crawler.run(started)
    except KeyboardInterrupt:
        print("\nInterrupted - writing partial summary.")
        summary = crawler.summarize(started, interrupted=True)

    print("\n" + "=" * 70)
    print(f"Fetched {summary['objects_fetched']} objects, "
          f"{summary['total_bytes']:,} bytes in {summary['duration_s']}s")
    print(f"Flagged (too large): {len(summary['flagged_objects'])}")
    print(f"Passwords seen this run: {len(summary['unique_passwords'])}")
    for code in summary["unique_passwords"]:
        mark = "   <-- LOW CONFIDENCE, verify" if code in summary["low_confidence_passwords"] else ""
        print(f"   VISUALPING{{{code}}}{mark}")
    if summary["bare_hex_candidates"]:
        print("\nBare 16-hex candidates (NOT written to ./passwords - verify manually):")
        for code, src in summary["bare_hex_candidates"].items():
            print(f"   {code}  <- {src}")
    print(f"\nDump: {DATA_DIR / run_id}")
    print(f"Passwords: {PASSWORD_DIR}")


if __name__ == "__main__":
    main()