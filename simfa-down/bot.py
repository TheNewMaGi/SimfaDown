"""
Simfa Down — Telegram media downloader bot.

YouTube / Instagram / TikTok / Pinterest / X / Spotify / SoundCloud.
Send a link, get the original content back.
"""
from __future__ import annotations

import asyncio
import difflib
import html
import json
import logging
import math
import os
import re
import shutil
import signal
import sqlite3
import subprocess
import sys
import tempfile
import threading
import time
import uuid
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
from pathlib import Path
from urllib.parse import parse_qs, urlencode, urlparse
from urllib.request import ProxyHandler, Request, build_opener

import yt_dlp
from aiogram import Bot, Dispatcher, F
from aiogram.client.default import DefaultBotProperties
from aiogram.client.session.aiohttp import AiohttpSession
from aiogram.enums import ChatAction, ParseMode
from aiogram.exceptions import TelegramAPIError, TelegramNetworkError, TelegramRetryAfter
from aiogram.filters import Command, CommandObject, CommandStart
from aiogram.types import (
    CallbackQuery,
    ChatMemberUpdated,
    FSInputFile,
    InlineKeyboardButton,
    InlineKeyboardMarkup,
    InputMediaAudio,
    InputMediaPhoto,
    InputMediaVideo,
    Message,
)
from dotenv import load_dotenv
from mutagen.easyid3 import EasyID3
from mutagen.id3 import ID3
from mutagen.mp3 import MP3
from PIL import Image

load_dotenv()

# ───────────────────────────── تنظیمات ─────────────────────────────
TOKEN = os.environ["BOT_TOKEN"].strip()
ADMIN_ID = int(os.environ["ADMIN_ID"])                # آیدی عددی خودت (مالک ربات)
SEED_USERS = {int(x) for x in os.getenv("ALLOWED_USERS", "").replace(" ", "").split(",") if x}
SEED_CHATS = {int(x) for x in os.getenv("ALLOWED_CHATS", "").replace(" ", "").split(",") if x}
PROXY = os.getenv("PROXY") or None                  # پروکسی فقط برای اتصال به تلگرام
DOWNLOAD_PROXY = os.getenv("DOWNLOAD_PROXY") or None  # پروکسی برای دانلود از سایت‌ها
COOKIES = os.getenv("COOKIES_FILE") or None         # کوکی اینستاگرام/ایکس (اختیاری)
SPOTIFY_ID = os.getenv("SPOTIFY_CLIENT_ID") or None
SPOTIFY_SECRET = os.getenv("SPOTIFY_CLIENT_SECRET") or None
DEEZER_ARL = (os.getenv("DEEZER_ARL") or "").strip() or None  # کوکی arl دیزر (اختیاری)
MAX_PARALLEL = int(os.getenv("MAX_PARALLEL", "3"))   # دانلود همزمان کلی
MAX_HEAVY = int(os.getenv("MAX_HEAVY", "1"))         # تبدیل صوت (MP3/اسپاتیفای/ساندکلود) همزمان
MAX_PER_USER = int(os.getenv("MAX_PER_USER", "2"))   # درخواست همزمان هر کاربر
DL_THREADS = int(os.getenv("DL_THREADS", "8"))       # اتصال موازی برای هر دانلود
JOB_TIMEOUT = int(os.getenv("JOB_TIMEOUT", "600"))   # سقف هر دانلود/ساخت فایل (ثانیه)؛ بعدش دانلود متوقف می‌شود
SPOTIFY_TIMEOUT = int(os.getenv("SPOTIFY_TIMEOUT", "45"))  # سقف پیدا کردن یک آهنگ اسپاتیفای
# سقف آپلود تلگرام (بدون سرور محلی Bot API): ۴۹ مگابایت
MAX_FILE_MB = float(os.getenv("MAX_FILE_MB", "49"))
LIMIT = int(MAX_FILE_MB * 1024 * 1024)
CACHE_DB = os.getenv("CACHE_DB", "cache.db")
ARIA2C = shutil.which("aria2c")

logging.basicConfig(
    level=logging.INFO,
    format="%(asctime)s %(levelname)s %(name)s: %(message)s",
)
log = logging.getLogger("simfa")

SEM = asyncio.Semaphore(MAX_PARALLEL)
PENDING: dict[str, tuple[str, str, Message]] = {}
PENDING_TS: dict[str, float] = {}
HEAVY = asyncio.Semaphore(MAX_HEAVY)
INFLIGHT: dict[str, asyncio.Future] = {}
USER_ACTIVE: dict[int, int] = {}
CHAT_LOCKS: dict[int, asyncio.Lock] = {}
DZ_POOL = ThreadPoolExecutor(max_workers=max(2, MAX_HEAVY), thread_name_prefix="deezer")
BOT_USERNAME = ""
TASKS: set[asyncio.Task] = set()


def spawn(coro) -> asyncio.Task:
    """تسک پس‌زمینه را نگه می‌دارد تا وسط کار جمع‌آوری نشود."""
    task = asyncio.create_task(coro)
    TASKS.add(task)

    def _done(t: asyncio.Task) -> None:
        TASKS.discard(t)
        if not t.cancelled() and t.exception() is not None:
            log.error("background task failed", exc_info=t.exception())

    task.add_done_callback(_done)
    return task

# ───────────────────────────── پلتفرم‌ها ─────────────────────────────
URL_RE = re.compile(r"https?://[^\s<>\"']+")

PLATFORM_HOSTS = {
    "youtube": ("youtube.com", "youtu.be", "youtube-nocookie.com"),
    "instagram": ("instagram.com", "instagr.am"),
    "tiktok": ("tiktok.com",),
    "pinterest": ("pinterest.com", "pin.it"),
    "x": ("x.com", "twitter.com", "t.co"),
    "spotify": ("spotify.com", "spotify.link"),
    "soundcloud": ("soundcloud.com", "snd.sc"),
}
PLATFORM_NAMES = {
    "youtube": "یوتیوب", "instagram": "اینستاگرام", "tiktok": "تیک‌تاک",
    "pinterest": "پینترست", "x": "ایکس", "spotify": "اسپاتیفای", "soundcloud": "ساندکلود",
}


def platform_of(url: str) -> str | None:
    host = (urlparse(url).hostname or "").lower()
    for name, domains in PLATFORM_HOSTS.items():
        for d in domains:
            if host == d or host.endswith("." + d):
                return name
    if re.search(r"(^|\.)pinterest\.[a-z.]+$", host):
        return "pinterest"
    return None


def is_story(url: str, plat: str) -> bool:
    return plat == "instagram" and "/stories/" in urlparse(url).path


def is_short_or_reel(url: str, plat: str) -> bool:
    """ویدیوی کوتاه/عمودی: شورت یوتیوب یا ریلز اینستاگرام."""
    path = urlparse(url).path.lower()
    if plat == "youtube":
        return "/shorts/" in path
    if plat == "instagram":
        return "/reel" in path
    return False


def needs_choice(url: str, plat: str) -> bool:
    """فقط لینک ویدیوی یوتیوب (نه شورت) سوال ویدیو/MP3 می‌گیرد."""
    return plat == "youtube" and not is_short_or_reel(url, plat)


def clean_url(url: str, plat: str) -> str:
    """لینک را برای کش یکسان می‌کند (حذف پارامترهای ردیابی)."""
    p = urlparse(url)
    if plat == "youtube":
        host = (p.hostname or "").lower()
        vid = parse_qs(p.query).get("v", [None])[0]
        if vid:
            return f"https://www.youtube.com/watch?v={vid}"
        parts = [x for x in p.path.split("/") if x]
        if "youtu.be" in host and parts:
            return f"https://www.youtube.com/watch?v={parts[0]}"
        if len(parts) >= 2 and parts[0] == "shorts":
            return f"https://www.youtube.com/shorts/{parts[1]}"
        if len(parts) >= 2 and parts[0] in ("live", "embed", "v"):
            return f"https://www.youtube.com/watch?v={parts[1]}"
        return f"https://{host}{p.path}"
    return f"https://{p.hostname}{p.path}".rstrip("/")


# ───────────────────────────── کش (file_id) ─────────────────────────────
_db = sqlite3.connect(CACHE_DB, check_same_thread=False)
_db.execute("CREATE TABLE IF NOT EXISTS cache (key TEXT PRIMARY KEY, data TEXT, ts REAL)")
_db.commit()


def cache_get(key: str) -> dict | None:
    row = _db.execute("SELECT data FROM cache WHERE key=?", (key,)).fetchone()
    return json.loads(row[0]) if row else None


def cache_put(key: str, data: dict) -> None:
    _db.execute("INSERT OR REPLACE INTO cache VALUES (?,?,?)", (key, json.dumps(data), time.time()))
    _db.commit()


def cache_del(key: str) -> None:
    _db.execute("DELETE FROM cache WHERE key=?", (key,))
    _db.commit()


# ───────────────────────────── لیست مجاز (ACL) ─────────────────────────────
_db.execute("CREATE TABLE IF NOT EXISTS acl (kind TEXT, id INTEGER, PRIMARY KEY(kind, id))")
for _u in SEED_USERS:
    _db.execute("INSERT OR IGNORE INTO acl VALUES ('user', ?)", (_u,))
for _c in SEED_CHATS:
    _db.execute("INSERT OR IGNORE INTO acl VALUES ('chat', ?)", (_c,))
_db.commit()


def acl_load(kind: str) -> set[int]:
    return {r[0] for r in _db.execute("SELECT id FROM acl WHERE kind=?", (kind,))}


USERS: set[int] = acl_load("user")
CHATS: set[int] = acl_load("chat")


def acl_add(kind: str, ident: int) -> None:
    _db.execute("INSERT OR IGNORE INTO acl VALUES (?,?)", (kind, ident))
    _db.commit()
    (USERS if kind == "user" else CHATS).add(ident)


def acl_remove(kind: str, ident: int) -> None:
    _db.execute("DELETE FROM acl WHERE kind=? AND id=?", (kind, ident))
    _db.commit()
    (USERS if kind == "user" else CHATS).discard(ident)


def is_allowed(user_id: int | None, chat_id: int | None) -> bool:
    return bool(user_id and (user_id == ADMIN_ID or user_id in USERS)) or (chat_id in CHATS)


# ───────────────────────────── مدل داده ─────────────────────────────
class UserError(Exception):
    """خطایی که پیامش مستقیم به کاربر نشان داده می‌شود."""


@dataclass
class Item:
    kind: str            # video | audio | photo | animation | document
    path: Path
    title: str = ""
    performer: str = ""
    duration: int = 0
    width: int = 0
    height: int = 0


@dataclass
class Result:
    items: list[Item] = field(default_factory=list)
    caption: str = ""
    vid: str = ""        # شناسه ویدیوی یوتیوب (برای دکمه MP3)
    cover: Path | None = None  # کاور آهنگ/آلبوم


VIDEO_EXT = {".mp4", ".mov", ".m4v", ".webm", ".mkv"}
IMAGE_EXT = {".jpg", ".jpeg", ".png", ".webp"}
AUDIO_EXT = {".mp3", ".m4a", ".opus", ".ogg"}


def subprocess_env() -> dict:
    """پروکسی دانلود را برای ابزارهایی که از requests/urllib استفاده می‌کنند هم اعمال می‌کند."""
    env = os.environ.copy()
    if DOWNLOAD_PROXY:
        env["HTTP_PROXY"] = env["HTTPS_PROXY"] = env["ALL_PROXY"] = DOWNLOAD_PROXY
        env["http_proxy"] = env["https_proxy"] = env["all_proxy"] = DOWNLOAD_PROXY
    return env


def natural_key(p: Path):
    return [int(t) if t.isdigit() else t.lower() for t in re.split(r"(\d+)", p.name)]


class JobCancelled(Exception):
    """دانلود به‌خاطر رسیدن به JOB_TIMEOUT لغو شد."""


_JOB = threading.local()


class CancelToken:
    """یک دانلود را با کشتن پروسه‌های فرزند و علامت‌گذاری thread متوقف می‌کند."""

    def __init__(self) -> None:
        self.event = threading.Event()
        self._procs: set[subprocess.Popen] = set()
        self._lock = threading.Lock()

    def register(self, proc: subprocess.Popen) -> bool:
        with self._lock:
            if self.event.is_set():
                return False
            self._procs.add(proc)
            return True

    def unregister(self, proc: subprocess.Popen) -> None:
        with self._lock:
            self._procs.discard(proc)

    def cancel(self) -> None:
        self.event.set()
        with self._lock:
            procs = list(self._procs)
        for proc in procs:
            kill_proc(proc)


def current_token() -> CancelToken | None:
    return getattr(_JOB, "token", None)


def check_cancel() -> None:
    tok = current_token()
    if tok and tok.event.is_set():
        raise JobCancelled("job cancelled")


def kill_proc(proc: subprocess.Popen) -> None:
    try:
        if os.name != "nt":
            os.killpg(proc.pid, signal.SIGKILL)
        else:
            subprocess.run(["taskkill", "/F", "/T", "/PID", str(proc.pid)],
                           stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=10)
    except Exception:  # noqa: BLE001
        try:
            proc.kill()
        except Exception:  # noqa: BLE001
            pass


def run_cmd(cmd: list[str], timeout: float, cwd: str | None = None) -> tuple[int, str, str]:
    """اجرای یک دستور با مهلت سخت؛ در صورت تایم‌اوت کل پروسه (و فرزندانش) کشته می‌شود."""
    kwargs: dict = dict(stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, cwd=cwd,
                        env=subprocess_env(), encoding="utf-8", errors="replace")
    if os.name != "nt":
        kwargs["start_new_session"] = True
    check_cancel()
    tok = current_token()
    proc = subprocess.Popen(cmd, **kwargs)
    if tok and not tok.register(proc):
        kill_proc(proc)
        raise JobCancelled("job cancelled")
    try:
        try:
            out, err = proc.communicate(timeout=max(1.0, timeout))
        except subprocess.TimeoutExpired:
            kill_proc(proc)
            try:
                proc.communicate(timeout=5)
            except Exception:  # noqa: BLE001
                pass
            raise TimeoutError(f"command timed out after {timeout:.0f}s")
    finally:
        if tok:
            tok.unregister(proc)
    check_cancel()
    return proc.returncode, out or "", err or ""


# ───────────────────────────── ابزار FFmpeg ─────────────────────────────
def ffprobe_duration(path: Path) -> float:
    try:
        code, out, _ = run_cmd(
            ["ffprobe", "-v", "error", "-show_entries", "format=duration",
             "-of", "default=nw=1:nk=1", str(path)], timeout=20)
        return float(out.strip()) if code == 0 and out.strip() else 0.0
    except Exception:  # noqa: BLE001
        return 0.0


def split_file(path: Path, limit: int, max_parts: int = 24) -> list[Path] | None:
    """فایل بزرگ‌تر از سقف را بدون انکود (stream copy، تقریباً بی‌فشار روی سرور) تکه‌تکه می‌کند."""
    size = path.stat().st_size
    if size <= limit:
        return [path]
    dur = ffprobe_duration(path)
    if dur <= 0:
        return None
    est = math.ceil(size / (limit * 0.85))
    if est > max_parts:
        return None
    seg = max(1.0, dur / est * 0.92)
    parts_dir = path.parent / (path.stem + "_parts")
    for _ in range(2):
        shutil.rmtree(parts_dir, ignore_errors=True)
        parts_dir.mkdir(parents=True, exist_ok=True)
        try:
            run_cmd([
                "ffmpeg", "-hide_banner", "-loglevel", "error", "-y", "-i", str(path),
                "-map", "0", "-c", "copy", "-f", "segment",
                "-segment_time", f"{seg:.2f}", "-reset_timestamps", "1",
                str(parts_dir / f"part_%03d{path.suffix}"),
            ], timeout=120)
        except Exception:  # noqa: BLE001
            log.info("split failed for %s", path, exc_info=True)
            return None
        parts = sorted((p for p in parts_dir.iterdir() if p.is_file() and p.stat().st_size > 0),
                       key=natural_key)
        if parts and all(p.stat().st_size <= limit for p in parts):
            return parts
        seg *= 0.7
    shutil.rmtree(parts_dir, ignore_errors=True)
    return None


# ───────────────────────────── دانلودرها (در thread اجرا می‌شوند) ─────────────────────────────
def _cancel_hook(_d: dict) -> None:
    check_cancel()


def _ydl_base(outdir: str) -> dict:
    o = {
        "outtmpl": f"{outdir}/%(id)s.%(ext)s",
        "quiet": True,
        "no_warnings": True,
        "noprogress": True,
        "noplaylist": True,
        "concurrent_fragment_downloads": DL_THREADS,
        "retries": 3,
        "fragment_retries": 3,
        "socket_timeout": 15,
        "nopart": True,
        "restrictfilenames": True,
        "progress_hooks": [_cancel_hook],
    }
    if COOKIES:
        o["cookiefile"] = COOKIES
    if DOWNLOAD_PROXY:
        o["proxy"] = DOWNLOAD_PROXY
    if ARIA2C:
        # چند اتصال موازی به هر فایل: بیشترین اثر روی سرعت
        o["external_downloader"] = "aria2c"
        o["external_downloader_args"] = {
            "default": ["-x", str(DL_THREADS), "-s", str(DL_THREADS), "-k", "1M",
                        "--summary-interval=0", "--file-allocation=none"]
        }
    return o


def _entries(info: dict) -> list[dict]:
    if info.get("_type") == "playlist" or info.get("entries"):
        out: list[dict] = []
        for e in info.get("entries") or []:
            if e:
                out.extend(_entries(e))
        return out
    return [info]


def _files_of(entry: dict) -> list[str]:
    return [d["filepath"] for d in (entry.get("requested_downloads") or []) if d.get("filepath")]


def _probe_duration(url: str) -> int:
    """فقط مدت‌زمان را سبک می‌خواند تا سریع تصمیم بگیریم."""
    check_cancel()
    try:
        opts = _ydl_base("/tmp")
        opts["skip_download"] = True
        opts["socket_timeout"] = 10
        with yt_dlp.YoutubeDL(opts) as ydl:
            info = ydl.extract_info(url, download=False, process=False)
        return int((info or {}).get("duration") or 0)
    except Exception:  # noqa: BLE001
        return 0


def _fmt_size(f: dict, duration: int) -> int | None:
    """حجم تخمینی یک فرمت به بایت (از filesize یا بیت‌ریت × مدت)."""
    size = f.get("filesize") or f.get("filesize_approx")
    if size:
        return int(size)
    tbr = f.get("tbr")
    if not tbr:
        br = f.get("bitrate") or f.get("abr")
        tbr = (br / 1000) if br else 0
    if tbr and duration > 0:
        return int(float(tbr) * 1000 / 8 * duration)
    return None


def _min_dim(f: dict) -> int:
    w, h = int(f.get("width") or 0), int(f.get("height") or 0)
    if w and h:
        return min(w, h)
    return h or w


def _is_mp4_video(f: dict) -> bool:
    return (f.get("vcodec") or "").startswith(("avc1", "h264")) and f.get("ext") == "mp4"


def _pick_formats(info: dict, max_h: int | None, limit: int | None,
                  prefer_small: bool = False) -> tuple[str | None, dict | None, dict | None]:
    """بهترین فرمت ویدیو با کیفیت <= max_h که (اگر limit داده شود) در سقف حجم جا شود."""
    formats = [f for f in (info.get("formats") or []) if f.get("format_id")]
    if not formats:
        if limit is not None:
            return None, None, None
        sel = f"best[height<={max_h}]/best" if max_h is not None else "best"
        return sel, None, None
    duration = int(info.get("duration") or 0)
    auds = [f for f in formats
            if (f.get("acodec") or "none") not in ("none", "")
            and (f.get("vcodec") or "none") in ("none", "")]
    auds.sort(key=lambda f: (
        f.get("ext") in ("m4a", "mp4"),
        f.get("abr") or f.get("tbr") or 0,
    ), reverse=True)
    aud = auds[0] if auds else None
    asize = _fmt_size(aud, duration) if aud else 0
    budget = int(limit * 0.93) if limit else None
    vids = [f for f in formats
            if (f.get("vcodec") or "none") not in ("none", "")
            and (max_h is None or (_min_dim(f) and _min_dim(f) <= max_h))]
    if prefer_small:
        def _small_key(f: dict) -> tuple:
            d = _min_dim(f)
            if d and d <= 480:
                return (0, -d, f.get("tbr") or 0)
            return (1, d or 10**9, f.get("tbr") or 0)
        vids.sort(key=_small_key)
    else:
        vids.sort(key=lambda f: (_min_dim(f), _is_mp4_video(f), f.get("tbr") or 0), reverse=True)
    best_any = vids[0] if vids else None
    for f in vids:
        progressive = (f.get("acodec") or "none") not in ("none", "")
        fsize = _fmt_size(f, duration)
        if fsize is None:
            continue
        need = fsize if progressive else fsize + asize
        if budget is not None and need > budget:
            continue
        if progressive or not aud:
            return f["format_id"], f, None
        return f"{f['format_id']}+{aud['format_id']}", f, aud
    if budget is not None:
        return None, None, None
    if best_any is None:
        return None, None, None
    progressive = (best_any.get("acodec") or "none") not in ("none", "")
    if progressive or not aud:
        return best_any["format_id"], best_any, None
    return f"{best_any['format_id']}+{aud['format_id']}", best_any, aud


def _transcode_to_fit(src: Path, out: Path, duration: float, limit: int,
                      width: int, height: int) -> bool:
    """ویدیو را با کیفیت ۴۸۰p و بیت‌ریت کنترل‌شده دوباره انکود می‌کند تا زیر سقف جا شود."""
    if duration <= 0:
        duration = ffprobe_duration(src)
    if duration <= 0:
        return False
    audio_kbps = 96 if duration <= 3600 else 64
    total_kbps = limit * 8 / duration / 1000
    v_kbps = int(total_kbps - audio_kbps - 8)
    if v_kbps < 80:  # حتی با کیفیت خیلی پایین هم جا نمی‌شود
        return False
    if not width or not height:
        width, height = 1280, 720
    scale = None
    if min(width, height) > 480:
        scale = "480:-2" if height > width else "-2:480"
    cmd = [
        "ffmpeg", "-hide_banner", "-loglevel", "error", "-y", "-i", str(src),
        "-map", "0:v:0", "-map", "0:a:0?",
        "-c:v", "libx264", "-preset", "veryfast", "-pix_fmt", "yuv420p",
        "-b:v", f"{v_kbps}k", "-maxrate", f"{int(v_kbps * 1.25)}k",
        "-bufsize", f"{v_kbps * 2}k",
        "-c:a", "aac", "-b:a", f"{audio_kbps}k", "-ac", "2",
        "-movflags", "+faststart", "-threads", "2",
    ]
    if scale:
        cmd += ["-vf", f"scale={scale}"]
    cmd.append(str(out))
    try:
        code, _out, err = run_cmd(cmd, timeout=max(300.0, min(3600.0, duration * 2)))
    except Exception:  # noqa: BLE001
        log.info("transcode failed for %s", src, exc_info=True)
        return False
    if code != 0 or not out.exists() or out.stat().st_size == 0:
        log.info("transcode failed (%s): %s", code, (err or "")[-300:])
        return False
    return True


def _download_video_entry(entry: dict, src_url: str, outdir: str) -> Item | None:
    """یک ویدیو در بالاترین کیفیتی که زیر سقف تلگرام جا شود (کف ۴۸۰p)؛ اگر نشد None."""
    duration = int(entry.get("duration") or 0)
    title = entry.get("title") or ""
    target = entry.get("webpage_url") or src_url
    selector, vf, af = None, None, None
    for max_h in (720, 480):
        selector, vf, af = _pick_formats(entry, max_h, LIMIT)
        if selector:
            break
    if not selector:
        # هیچ فرمت آماده‌ای از پیش زیر سقف نیست: کم‌حجم‌ترین ۴۸۰p را می‌گیریم و انکود می‌کنیم
        selector, vf, af = _pick_formats(entry, 480, None, prefer_small=True)
    if not selector:
        # بعضی سایت‌ها (مثل اینستاگرام) فقط نسخهٔ بزرگ‌تر از ۴۸۰p دارند؛ همان را انکود می‌کنیم
        selector, vf, af = _pick_formats(entry, None, None, prefer_small=True)
    if not selector:
        return None
    opts = _ydl_base(outdir)
    opts.update({
        "format": selector,
        "merge_output_format": "mp4",
        "outtmpl": f"{outdir}/%(id)s.%(ext)s",
        "postprocessor_args": {"merger": ["-movflags", "+faststart"]},
    })
    with yt_dlp.YoutubeDL(opts) as ydl:
        dl = ydl.extract_info(target, download=True)
    files = [Path(fp) for de in _entries(dl) for fp in _files_of(de)]
    p = next((x for x in files if x.exists() and x.stat().st_size > 0), None)
    if p is None:
        return None
    w = int((vf or {}).get("width") or (dl or {}).get("width") or 0)
    h = int((vf or {}).get("height") or (dl or {}).get("height") or 0)
    if not duration:
        duration = int((dl or {}).get("duration") or 0)
    if p.stat().st_size > LIMIT:
        out = p.with_name(p.stem + ".480p.mp4")
        ok = _transcode_to_fit(p, out, duration, int(LIMIT * 0.92), w, h)
        p.unlink(missing_ok=True)
        if not ok:
            return None
        p = out
        if p.stat().st_size > LIMIT:
            p.unlink(missing_ok=True)
            return None
        if not w or not h:
            w, h = 480, 270
        if w >= h:
            h = min(h, 480)
        else:
            w = min(w, 480)
    return Item("video", p, title=title, duration=duration, width=w, height=h)


def ytdlp_video(url: str, outdir: str) -> Result:
    """ویدیو: کیفیت را تا زیر ۵۰ مگ کم می‌کند ولی از ۴۸۰p پایین‌تر نمی‌رود؛ اگر نشد رد می‌کند."""
    for f in Path(outdir).glob("*"):
        if f.is_file():
            f.unlink(missing_ok=True)
    probe = _ydl_base(outdir)
    probe.update({"skip_download": True})
    with yt_dlp.YoutubeDL(probe) as ydl:
        info = ydl.extract_info(url, download=False)
    entries = _entries(info)
    res = Result()
    skipped = False
    for e in entries:
        item = _download_video_entry(e, url, outdir)
        if item is None:
            skipped = True
            continue
        res.items.append(item)
        res.caption = res.caption or (e.get("title") or "")
        if e.get("id") and "youtu" in url and not res.vid:
            res.vid = str(e["id"])
    if not res.items:
        if skipped:
            raise UserError("⛔ این ویدیو حتی با کیفیت ۴۸۰p هم بیشتر از ۵۰ مگابایت است و فرستاده نشد.")
        raise UserError("⛔ این ویدیو قابل دریافت نیست.")
    return res


def _artist_title(info: dict) -> tuple[str, str]:
    title = info.get("track") or info.get("title") or "Audio"
    artist = info.get("artist") or ", ".join(info.get("artists") or []) or ""
    if not artist:
        if " - " in title:
            artist, title = [s.strip() for s in title.split(" - ", 1)]
        else:
            artist = (info.get("uploader") or info.get("channel") or "").replace(" - Topic", "")
    return artist.strip(), title.strip()


MP3_LADDER = (320, 256, 192, 160, 128, 112, 96, 80, 64, 56, 48, 40, 32)


def pick_mp3_bitrate(duration: int, limit: int) -> int:
    """بالاترین بیت‌ریتی که یک فایل MP3 کامل را زیر سقف تلگرام جا می‌دهد."""
    if duration <= 0:
        return 320
    for kbps in MP3_LADDER:
        if duration * kbps * 1000 // 8 <= limit * 0.92:
            return kbps
    return MP3_LADDER[-1]


def ytdlp_audio(url: str, outdir: str) -> Result:
    """MP3 کامل (بدون محدودیت طول) با بالاترین کیفیت جا شده در سقف و سریع‌ترین انکود."""
    is_set = "/sets/" in url and "soundcloud" in url
    duration = 0 if is_set else _probe_duration(url)
    kbps = pick_mp3_bitrate(duration, LIMIT)
    for f in Path(outdir).glob("*"):
        if f.is_file():
            f.unlink(missing_ok=True)
    opts = _ydl_base(outdir)
    opts.update({
        "outtmpl": f"{outdir}/%(autonumber)03d_%(id)s.%(ext)s",
        "noplaylist": not is_set,
        "format": "bestaudio/best",
        "writethumbnail": True,
        "postprocessor_args": {"ffmpeg": ["-threads", "2"]},
        "postprocessors": [
            {"key": "FFmpegExtractAudio", "preferredcodec": "mp3", "preferredquality": str(kbps)},
            {"key": "FFmpegThumbnailsConvertor", "format": "jpg", "when": "before_dl"},
            {"key": "FFmpegMetadata", "add_metadata": True},
            {"key": "EmbedThumbnail"},
        ],
    })
    with yt_dlp.YoutubeDL(opts) as ydl:
        info = ydl.extract_info(url, download=True)
    entries = _entries(info)
    mp3s = sorted(Path(outdir).glob("*.mp3"), key=natural_key)
    if not mp3s:
        raise UserError("⛔ صوت این محتوا قابل دریافت نیست.")
    res = Result()
    failed_oversize = False
    for p in mp3s:
        e = next((x for x in entries if x.get("id") and str(x["id"]) in p.name), entries[0])
        artist, title = _artist_title(e)
        _tag(p, artist, title)
        if p.stat().st_size > LIMIT:
            parts = split_file(p, LIMIT)
            if not parts:
                failed_oversize = True
                continue
        else:
            parts = [p]
        for idx, part in enumerate(parts):
            part_title = title if len(parts) == 1 else f"{title} ({idx + 1}/{len(parts)})"
            res.items.append(Item("audio", part, title=part_title, performer=artist,
                                  duration=int(e.get("duration") or 0)))
    if not res.items:
        if failed_oversize:
            raise UserError("⛔ حجم فایل صوتی خیلی بیشتر از سقف تلگرام است.")
        raise UserError("⛔ صوت این محتوا قابل دریافت نیست.")
    res.cover = extract_cover(res.items[0].path)
    if len(res.items) > 1:
        res.caption = f"💿 {info.get('title') or ''}".strip()
    else:
        it = res.items[0]
        res.caption = f"🎵 {it.performer} – {it.title}".strip(" –")
    return res


def extract_cover(path: Path) -> Path | None:
    """کاورِ داخل فایل MP3 را با همان کیفیت اصلی بیرون می‌کشد."""
    try:
        pics = ID3(str(path)).getall("APIC")
        if not pics:
            return None
        out = path.with_suffix(".cover.jpg")
        out.write_bytes(pics[0].data)
        return _prepare_photo(out)
    except Exception:  # noqa: BLE001
        log.debug("cover extraction failed", exc_info=True)
        return None


def _tag(path: Path, artist: str, title: str) -> None:
    try:
        try:
            tags = EasyID3(str(path))
        except Exception:  # noqa: BLE001
            tags = EasyID3()
        tags["artist"], tags["title"] = artist, title
        tags.save(str(path))
    except Exception:  # noqa: BLE001
        log.debug("tagging failed", exc_info=True)


def gallery_dl(url: str, outdir: str) -> Result:
    """عکس/آلبوم/ویدیو از اینستاگرام، پینترست، ایکس، تیک‌تاک."""
    cmd = [sys.executable, "-m", "gallery_dl", "-D", outdir, "--no-mtime", "-q"]
    if COOKIES:
        cmd += ["--cookies", COOKIES]
    if DOWNLOAD_PROXY:
        cmd += ["--proxy", DOWNLOAD_PROXY]
    cmd.append(url)
    code, out, err = run_cmd(cmd, timeout=200)
    files = sorted((p for p in Path(outdir).iterdir() if p.is_file()), key=natural_key)
    res = Result()
    for p in files:
        ext = p.suffix.lower()
        if ext in VIDEO_EXT:
            res.items.append(Item("video", p))
        elif ext in IMAGE_EXT:
            res.items.append(Item("photo", _prepare_photo(p)))
        elif ext == ".gif":
            res.items.append(Item("animation", p))
    if not res.items:
        detail = ((err or "") + " " + (out or "")).strip()[-300:]
        log.info("gallery-dl failed for %s (code %s): %s", url, code, detail)
        msg = f"gallery-dl: nothing downloaded (code {code})"
        if detail:
            msg += f": {detail}"
        raise RuntimeError(msg)
    return res


def _prepare_photo(p: Path) -> Path:
    """تبدیل webp/png و کوچک‌کردن ابعاد بیش از حد تا تلگرام به‌عنوان عکس بپذیرد."""
    try:
        with Image.open(p) as im:
            w, h = im.size
            ok_fmt = (im.format or "").upper() in ("JPEG", "PNG")
            if ok_fmt and w + h <= 10000 and p.stat().st_size <= 10 * 1024 * 1024:
                return p
            im = im.convert("RGB")
            if w + h > 10000:
                im.thumbnail((5000, 5000))
            out = p.with_suffix(".conv.jpg")
            im.save(out, "JPEG", quality=95, optimize=True)
            return out
    except Exception:  # noqa: BLE001
        return p


# ───────────────────────────── اسپاتیفای ─────────────────────────────
def _http_get(url: str, timeout: float = 8) -> str:
    check_cancel()
    req = Request(url, headers={"User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64)"})
    handlers = []
    if DOWNLOAD_PROXY:
        handlers.append(ProxyHandler({"http": DOWNLOAD_PROXY, "https": DOWNLOAD_PROXY}))
    opener = build_opener(*handlers)
    with opener.open(req, timeout=timeout) as r:
        return r.read().decode("utf-8", "ignore")


def _http_final_url(url: str, timeout: float = 8) -> str:
    """لینک کوتاه (spotify.link) را تا آدرس نهایی دنبال می‌کند."""
    check_cancel()
    req = Request(url, headers={"User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64)"})
    handlers = []
    if DOWNLOAD_PROXY:
        handlers.append(ProxyHandler({"http": DOWNLOAD_PROXY, "https": DOWNLOAD_PROXY}))
    opener = build_opener(*handlers)
    try:
        with opener.open(req, timeout=timeout) as r:
            return r.geturl() or url
    except Exception:  # noqa: BLE001
        return url


def _norm(s: str) -> str:
    s = s.lower()
    s = re.sub(r"\((feat|ft|with|from|remaster)[^)]*\)", " ", s)
    s = re.sub(r"\[[^]]*\]", " ", s)
    s = re.sub(r"[^a-z0-9\u0600-\u06ff ]+", " ", s)
    return re.sub(r"\s+", " ", s).strip()


SPOTIFY_RE = re.compile(
    r"spotify\.com/(?:intl-[a-z-]+/)?(track|album|playlist|artist)/([A-Za-z0-9]+)")


def _spotify_kind(url: str) -> tuple[str, str]:
    """نوع لینک اسپاتیفای (track/album/playlist/artist) و شناسهٔ آن؛ لینک کوتاه هم باز می‌شود."""
    m = SPOTIFY_RE.search(url)
    if not m and "spotify.link" in url:
        m = SPOTIFY_RE.search(_http_final_url(url))
    return (m.group(1), m.group(2)) if m else ("", "")


def _spotify_meta(url: str) -> dict:
    """نام آهنگ، خواننده و مدت را از صفحهٔ عمومی اسپاتیفای می‌خواند (بدون API و کلید)."""
    kind, sid = _spotify_kind(url)
    if kind != "track":
        return {}

    def dec(x: str) -> str:
        try:
            return json.loads(f'"{x}"')
        except Exception:  # noqa: BLE001
            return x

    # مسیر ۱: صفحهٔ embed (سریع و کامل: نام + همهٔ خواننده‌ها + مدت)
    try:
        page = _http_get(f"https://open.spotify.com/embed/track/{sid}", timeout=6)
        mm = re.search(
            r'"type":"track","name":"(.*?)","uri":"spotify:track:[^"]*","id":"[^"]*",'
            r'"title":"(.*?)","artists":\[(.*?)\]', page,
        )
        if mm:
            title = dec(mm.group(2))
            artists = [dec(a) for a in re.findall(r'"name":"(.*?)"', mm.group(3))]
            dm = re.search(r'"duration":(\d+)', page[mm.end():mm.end() + 800])
            duration = int(dm.group(1)) // 1000 if dm else 0
            return {"title": title, "artist": ", ".join(artists), "duration": duration}
    except Exception:  # noqa: BLE001
        log.info("spotify embed failed for %s", url, exc_info=True)
    # مسیر ۲: صفحهٔ اصلی (og:title / og:description)
    try:
        page = _http_get(f"https://open.spotify.com/track/{sid}", timeout=6)
        tm = re.search(r'<meta property="og:title" content="([^"]+)"', page)
        dm = re.search(r'<meta property="og:description" content="([^"]+)"', page)
        title = html.unescape(tm.group(1)) if tm else ""
        artist = ""
        if dm:
            desc = html.unescape(dm.group(1))
            am = re.search(r"Spotify\.\s*(.+?)\s*·", desc)
            if am:
                artist = am.group(1).strip()
        if title:
            return {"title": title, "artist": artist, "duration": 0}
    except Exception:  # noqa: BLE001
        log.info("spotify page failed for %s", url, exc_info=True)
    # مسیر ۳: oembed
    try:
        ob = json.loads(_http_get("https://open.spotify.com/oembed?" + urlencode(
            {"url": f"https://open.spotify.com/track/{sid}"}), timeout=6))
        if ob.get("title"):
            return {"title": ob["title"], "artist": "", "duration": 0}
    except Exception:  # noqa: BLE001
        pass
    return {}


def _match_score(nt: str, na: str, tn: str, an: str, want_dur: int, got_dur: int) -> float:
    if not tn:
        return 0.0
    tsim = difflib.SequenceMatcher(None, nt, tn).ratio()
    if nt and (nt in tn or tn in nt):
        tsim = max(tsim, 0.90)
    score = tsim
    if na:
        want, got = set(na.split()), set(an.split())
        if want & got:
            asim = len(want & got) / len(want)
        else:
            asim = difflib.SequenceMatcher(None, na, an).ratio()
        if an and (na in an or an in na):
            asim = max(asim, 0.85)
        score = 0.65 * tsim + 0.35 * asim
    if want_dur and got_dur:
        diff = abs(want_dur - got_dur)
        score += 0.05 if diff <= 5 else (-0.2 if diff > 25 else 0)
    return score


def _spotify_via_ytmusic(url: str, outdir: str, deadline: float) -> Result | None:
    """بهترین مسیر: متادیتا از اسپاتیفای و دانلود صدا از یوتیوب با yt-dlp (سریع و مطمئن)."""
    if deadline - time.monotonic() < 4:
        return None
    meta = _spotify_meta(url)
    title, artist = meta.get("title") or "", meta.get("artist") or ""
    if not title:
        return None
    duration = int(meta.get("duration") or 0)
    query = f"{artist} {title}".strip()
    base = _ydl_base(outdir)
    search_opts = dict(base)
    search_opts.update({"skip_download": True, "socket_timeout": 10})
    try:
        with yt_dlp.YoutubeDL(search_opts) as ydl:
            sinfo = ydl.extract_info(f"ytsearch6:{query}", download=False)
    except Exception:  # noqa: BLE001
        log.info("ytmusic search failed for %s", url, exc_info=True)
        return None
    best, best_score = None, 0.0
    nt, na = _norm(title), _norm(artist)
    for e in _entries(sinfo):
        tn = _norm(e.get("title") or "")
        an = _norm((e.get("uploader") or e.get("channel") or "").replace(" - Topic", ""))
        sc = _match_score(nt, na, tn, an, duration, int(e.get("duration") or 0))
        if sc > best_score:
            best, best_score = e, sc
    if not best or best_score < 0.58:
        log.info("ytmusic no good match for %s (best %.2f)", url, best_score)
        return None
    link = best.get("webpage_url") or (
        f"https://www.youtube.com/watch?v={best.get('id')}" if best.get("id") else "")
    if not link:
        return None
    if not duration:
        duration = int(best.get("duration") or 0)
    kbps = pick_mp3_bitrate(duration, LIMIT)
    for f in Path(outdir).glob("*"):
        if f.is_file():
            f.unlink(missing_ok=True)
    opts = _ydl_base(outdir)
    opts.update({
        "outtmpl": f"{outdir}/%(id)s.%(ext)s",
        "format": "bestaudio/best",
        "writethumbnail": True,
        "postprocessor_args": {"ffmpeg": ["-threads", "2"]},
        "postprocessors": [
            {"key": "FFmpegExtractAudio", "preferredcodec": "mp3", "preferredquality": str(kbps)},
            {"key": "FFmpegThumbnailsConvertor", "format": "jpg", "when": "before_dl"},
            {"key": "FFmpegMetadata", "add_metadata": True},
            {"key": "EmbedThumbnail"},
        ],
    })
    try:
        with yt_dlp.YoutubeDL(opts) as ydl:
            ydl.extract_info(link, download=True)
    except Exception:  # noqa: BLE001
        log.info("ytmusic download failed for %s", url, exc_info=True)
        return None
    mp3s = sorted(Path(outdir).glob("*.mp3"), key=natural_key)
    if not mp3s:
        return None
    p = mp3s[0]
    if p.stat().st_size > LIMIT:
        return None
    _tag(p, artist, title)
    res = Result(items=[Item("audio", p, title=title, performer=artist, duration=duration)])
    res.cover = extract_cover(p)
    res.caption = f"🎵 {artist} – {title}".strip(" –")
    return res


def _deezer_find(meta: dict) -> dict | None:
    """جست‌وجوی هوشمند در دیزر: تطبیق نام/خواننده/مدت و انتخاب بهترین نتیجه."""
    title, artist = meta.get("title") or "", meta.get("artist") or ""
    if not title:
        return None
    queries = []
    if artist:
        queries.append(f'track:"{title}" artist:"{artist}"')
    queries.append(f"{artist} {title}".strip())
    data = None
    for q in queries:
        check_cancel()
        try:
            data = json.loads(_http_get(
                "https://api.deezer.com/search?" + urlencode({"q": q, "limit": 12}), timeout=6))
            if (data or {}).get("data"):
                break
        except Exception:  # noqa: BLE001
            log.info("deezer search failed", exc_info=True)
        data = None
    if not data:
        return None
    nt, na = _norm(title), _norm(artist)
    best, best_score = None, 0.0
    for tr in data.get("data") or []:
        tn = _norm(tr.get("title") or "")
        an = _norm((tr.get("artist") or {}).get("name") or "")
        if not tn:
            continue
        score = _match_score(nt, na, tn, an, int(meta.get("duration") or 0),
                             int(tr.get("duration") or 0))
        if score > best_score:
            best, best_score = tr, score
    return best if best_score >= 0.72 else None


def _deezer_download(track_id: int, outdir: str) -> None:
    """دانلود MP3 320 از دیزر با کتابخانهٔ اختیاری deezspot و کوکی ARL."""
    from deezspot.deezloader import DeeLogin  # نصب اختیاری؛ اگر نبود این مسیر رد می‌شود

    dl = DeeLogin(arl=DEEZER_ARL, email="", password="", tags_separator=", ")
    dl.download_trackdee(
        link_track=f"https://www.deezer.com/track/{track_id}",
        output_dir=outdir,
        quality_download="MP3_320",
        recursive_quality=True,
        recursive_download=True,
        not_interface=True,
    )


def _spotify_via_deezer(url: str, outdir: str, deadline: float) -> Result | None:
    """مسیر جایگزین: آهنگ اسپاتیفای را در دیزر پیدا و مستقیم دانلود می‌کند."""
    meta = _spotify_meta(url)
    if not meta.get("title"):
        return None
    track = _deezer_find(meta)
    if not track:
        return None
    sub = Path(outdir) / "deezer"
    sub.mkdir(parents=True, exist_ok=True)
    budget = max(3.0, min(15.0, deadline - time.monotonic()))
    try:
        DZ_POOL.submit(_deezer_download, int(track["id"]), str(sub)).result(timeout=budget)
    except Exception:  # noqa: BLE001
        log.info("deezer download failed for %s", url, exc_info=True)
        return None
    mp3s = sorted((p for p in sub.rglob("*.mp3") if p.stat().st_size > 0), key=natural_key)
    if not mp3s:
        return None
    res = Result()
    title = meta.get("title") or track.get("title") or "Audio"
    artist = meta.get("artist") or (track.get("artist") or {}).get("name") or ""
    for p in mp3s:
        _tag(p, artist, title)
        res.items.append(Item("audio", p, title=title, performer=artist,
                              duration=int(meta.get("duration") or track.get("duration") or 0)))
    res.cover = extract_cover(res.items[0].path)
    res.caption = f"🎵 {artist} – {title}".strip(" –")
    return res


def _spotify_via_spotdl(url: str, outdir: str, timeout: float, is_album: bool) -> Result | None:
    template = "{list-position} - {artists} - {title}.{output-ext}" if is_album \
        else "{artists} - {title}.{output-ext}"
    cmd = [
        sys.executable, "-m", "spotdl", "download", url,
        "--output", template, "--format", "mp3", "--bitrate", "320k", "--threads", "4",
        "--audio", "youtube-music", "youtube", "soundcloud",
        "--preload", "--max-retries", "2",
    ]
    if COOKIES:
        cmd += ["--cookie-file", COOKIES]
    if SPOTIFY_ID and SPOTIFY_SECRET:
        cmd += ["--client-id", SPOTIFY_ID, "--client-secret", SPOTIFY_SECRET, "--use-official-api"]
    try:
        code, out, err = run_cmd(cmd, timeout=max(5.0, timeout), cwd=outdir)
    except TimeoutError:
        log.info("spotdl timed out for %s", url)
        return None
    mp3s = sorted(Path(outdir).glob("*.mp3"), key=natural_key)
    if not mp3s:
        log.info("spotdl failed (code %s): %s", code, (err or out)[-400:])
        return None
    res = Result()
    for path in mp3s:
        artist = title = ""
        duration = 0
        try:
            audio = MP3(str(path), ID3=EasyID3)
            duration = int(audio.info.length)
            artist = ", ".join(audio.get("artist", []))
            title = (audio.get("title") or [""])[0]
        except Exception:  # noqa: BLE001
            pass
        if not title:
            stem = re.sub(r"^\d+ - ", "", path.stem)
            artist, _, title = stem.partition(" - ")
        if path.stat().st_size > LIMIT:
            parts = split_file(path, LIMIT) or [path]
        else:
            parts = [path]
        for idx, part in enumerate(parts):
            if part.stat().st_size > LIMIT:
                continue
            part_title = title if len(parts) == 1 else f"{title} ({idx + 1}/{len(parts)})"
            res.items.append(Item("audio", part, title=part_title, performer=artist, duration=duration))
    if not res.items:
        raise UserError("⛔ حجم فایل‌ها از سقف تلگرام بیشتر است.")
    res.cover = extract_cover(res.items[0].path)
    first = res.items[0]
    album_name = ""
    if is_album:
        try:
            album_name = (EasyID3(str(first.path)).get("album") or [""])[0]
        except Exception:  # noqa: BLE001
            pass
    res.caption = f"💿 {album_name}" if album_name else f"🎵 {first.performer} – {first.title}".strip(" –")
    return res


def spotify_track(url: str, outdir: str) -> Result:
    """تک‌آهنگ: یوتیوب (سریع) → دیزر (اگر ARL باشد) → spotdl. آلبوم/پلی‌لیست: spotdl."""
    kind, _sid = _spotify_kind(url)
    if kind not in ("track", "album", "playlist"):
        raise UserError("🎵 فقط لینک آهنگ، آلبوم یا پلی‌لیست اسپاتیفای پشتیبانی می‌شود.")
    is_collection = kind in ("album", "playlist")
    deadline = time.monotonic() + (180 if is_collection else SPOTIFY_TIMEOUT)
    if not is_collection:
        res = _spotify_via_ytmusic(url, outdir, deadline)
        if res:
            return res
        if DEEZER_ARL:
            res = _spotify_via_deezer(url, outdir, deadline)
            if res:
                return res
    remaining = deadline - time.monotonic()
    if remaining < 3:
        raise UserError("🎵 آهنگ پیدا نشد.")
    res = _spotify_via_spotdl(url, outdir, remaining, is_collection)
    if res:
        return res
    raise UserError("🎵 آلبوم پیدا نشد." if is_collection else "🎵 آهنگ پیدا نشد.")


def has_audio(path: Path) -> bool:
    try:
        out = subprocess.run(
            ["ffprobe", "-v", "error", "-select_streams", "a", "-show_entries",
             "stream=index", "-of", "csv=p=0", str(path)],
            capture_output=True, text=True, timeout=20).stdout
        return bool(out.strip())
    except Exception:  # noqa: BLE001
        return True


def fetch(url: str, plat: str, outdir: str) -> Result:
    res = _fetch(url, plat, outdir)
    if not res.vid:  # ویدیوی بدون صدا = گیف
        for it in res.items:
            if it.kind == "video" and (it.duration or 0) <= 180 and not has_audio(it.path):
                it.kind = "animation"
    return res


def _fetch(url: str, plat: str, outdir: str) -> Result:
    """هر پلتفرم یک زنجیره از روش‌ها دارد؛ اگر اولی نشد، بعدی."""
    check_cancel()
    if plat == "spotify":
        return spotify_track(url, outdir)
    if plat == "soundcloud":
        return ytdlp_audio(url, outdir)
    chains = {
        "youtube": [ytdlp_video],
        "instagram": [gallery_dl, ytdlp_video],   # gallery-dl آلبوم عکس/ویدیو را کامل می‌گیرد
        "pinterest": [gallery_dl, ytdlp_video],
        "tiktok": [ytdlp_video, gallery_dl],
        "x": [ytdlp_video, gallery_dl],
    }[plat]
    errors: list[str] = []
    for fn in chains:
        check_cancel()
        try:
            for f in Path(outdir).glob("*"):
                if f.is_file():
                    f.unlink(missing_ok=True)
            return fn(url, outdir)
        except (UserError, JobCancelled):
            raise
        except Exception as e:  # noqa: BLE001
            log.info("%s failed for %s: %s", fn.__name__, url, str(e)[:200])
            errors.append(f"{fn.__name__}: {str(e)[:300]}")
    raise RuntimeError(" | ".join(errors) or "failed")


# رشته‌های سبک برای فهمیدن اینکه مشکل از سمت سرور/شبکه بوده یا خودِ محتوا قابل دریافت نیست
_NETWORK_HINTS = (
    "timed out", "timeout", "connection reset", "connection aborted", "connection refused",
    "temporary failure", "name or service not known", "getaddrinfo failed", "could not connect",
    "network is unreachable", "502", "503", "504", "ssl", "tunnel connection failed", "proxy",
    "remote end closed",
)
_YT_BLOCK_HINTS = ("sign in to confirm", "not a bot", "confirm you", "http error 403", "429",
                   "too many requests", "failed to extract", "unable to extract")


def friendly_error(e: Exception, plat: str, url: str = "") -> str:
    s = str(e).lower()
    if plat == "instagram" and is_story(url, plat) and not COOKIES:
        return ("🔒 دیدن استوری — حتی از یک اکانت عمومی — در اینستاگرام فقط با ورود به حساب ممکن است.\n"
                "ادمین ربات باید فایل کوکی (COOKIES_FILE) را تنظیم کند.")
    auth_hints = ("login", "cookie", "private", "rate-limit", "rate limit",
                  "nothing downloaded", "unauthorized", "401 unauth")
    if plat in ("instagram", "x") and any(k in s for k in auth_hints):
        if plat == "instagram":
            return ("🔒 اینستاگرام برای دیدن این پست به ورود نیاز دارد.\n"
                    "ادمین ربات باید فایل کوکی (COOKIES_FILE) را از یک اکانت تنظیم یا تازه کند.")
        return ("🔒 این پست خصوصی است یا ایکس برای دانلود نیاز به ورود دارد.\n"
                "ادمین ربات باید فایل کوکی (COOKIES_FILE) را تنظیم کند.")
    if plat == "youtube" and any(k in s for k in _YT_BLOCK_HINTS):
        return "🌐 سرور موقتاً از طرف یوتیوب محدود شده (نیاز به ورود/تأیید ربات). چند لحظه بعد دوباره امتحان کن."
    if "private" in s or "sign in" in s or "login" in s:
        return "🔒 این محتوا خصوصی است و قابل دریافت نیست."
    if "unavailable" in s or "not available" in s or "404" in s:
        return "❌ این محتوا پیدا نشد یا حذف شده است."
    if "geo" in s or "country" in s:
        return "🌍 این محتوا در منطقهٔ سرور ربات در دسترس نیست."
    if any(k in s for k in _NETWORK_HINTS):
        return "🌐 سرور موقتاً به اینترنت/سایت مقصد وصل نشد (مشکل از سرور است، نه لینک). چند لحظه بعد دوباره امتحان کن."
    return "❌ این لینک قابل دریافت نیست (محتوا پشتیبانی نمی‌شود یا حذف شده). لینک دیگری امتحان کن."


# ───────────────────────────── ارسال به تلگرام ─────────────────────────────
async def tg_retry(fn, tries: int = 4):
    for i in range(tries):
        try:
            return await fn()
        except TelegramRetryAfter as e:
            await asyncio.sleep(e.retry_after + 1)
        except (TelegramNetworkError, asyncio.TimeoutError):
            if i == tries - 1:
                raise
            await asyncio.sleep(2 ** i)
    raise RuntimeError("unreachable")


def ask_keyboard(req_id: str) -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup(inline_keyboard=[[
        InlineKeyboardButton(text="🎬 ویدیو", callback_data=f"dl:video:{req_id}"),
        InlineKeyboardButton(text="🎵 MP3 (صوت)", callback_data=f"dl:audio:{req_id}"),
    ]])


def pending_add(url: str, plat: str, message: Message) -> str:
    now = time.time()
    for rid in [k for k, t in PENDING_TS.items() if now - t > 3600]:  # پاک‌سازی درخواست‌های کهنه
        PENDING.pop(rid, None)
        PENDING_TS.pop(rid, None)
    req_id = uuid.uuid4().hex[:10]
    PENDING[req_id] = (url, plat, message)
    PENDING_TS[req_id] = now
    return req_id


def mp3_keyboard(vid: str) -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup(inline_keyboard=[[
        InlineKeyboardButton(text="🎵 دریافت MP3 با کیفیت بالا", callback_data=f"mp3:{vid}")
    ]])


def make_caption(text: str) -> str:
    text = html.escape(text.strip())[:300]
    tag = f"🤖 @{BOT_USERNAME}" if BOT_USERNAME else ""
    return f"{text}\n\n{tag}".strip()


async def send_one(msg: Message, it: Item | dict, caption: str, kb) -> dict:
    """یک آیتم (فایل محلی یا file_id کش‌شده) را می‌فرستد و رکورد کش را برمی‌گرداند."""
    if isinstance(it, dict):
        kind, src, it = it["kind"], it["id"], None
    else:
        kind, src = it.kind, FSInputFile(it.path)
    if kind == "video":
        extra = {}
        if it:
            extra = dict(width=it.width or None, height=it.height or None, duration=it.duration or None)
        m = await tg_retry(lambda: msg.answer_video(src, caption=caption, supports_streaming=True,
                                                    reply_markup=kb, **extra))
        fid = m.video.file_id
    elif kind == "animation":
        extra = {}
        if it:
            extra = dict(width=it.width or None, height=it.height or None, duration=it.duration or None)
        m = await tg_retry(lambda: msg.answer_animation(src, caption=caption, reply_markup=kb, **extra))
        fid = (m.animation or m.document).file_id
    elif kind == "audio":
        extra = {}
        if it:
            extra = dict(title=it.title or None, performer=it.performer or None, duration=it.duration or None)
        m = await tg_retry(lambda: msg.answer_audio(src, caption=caption, **extra))
        fid = m.audio.file_id
    elif kind == "photo":
        m = await tg_retry(lambda: msg.answer_photo(src, caption=caption))
        fid = m.photo[-1].file_id
    else:
        m = await tg_retry(lambda: msg.answer_document(src, caption=caption))
        fid = m.document.file_id
    return {"kind": kind, "id": fid}


async def send_group(msg: Message, chunk: list, caption: str) -> list[dict]:
    """آلبوم (حداکثر ۱۰ مورد) عکس/ویدیو."""
    media, kinds = [], []
    for i, it in enumerate(chunk):
        if isinstance(it, dict):
            kind, src = it["kind"], it["id"]
        else:
            kind, src = it.kind, FSInputFile(it.path)
        cap = caption if i == 0 else None
        media.append(InputMediaVideo(media=src, caption=cap) if kind == "video"
                     else InputMediaPhoto(media=src, caption=cap))
        kinds.append(kind)
    msgs = await tg_retry(lambda: msg.answer_media_group(media))
    out = []
    for kind, m in zip(kinds, msgs):
        out.append({"kind": kind, "id": m.video.file_id if kind == "video" else m.photo[-1].file_id})
    return out


async def send_audio_group(msg: Message, chunk: list, caption: str) -> list[dict]:
    """آلبوم موزیک (حداکثر ۱۰ مورد) را یک‌جا می‌فرستد."""
    media = []
    for i, it in enumerate(chunk):
        cap = caption if i == 0 else None
        if isinstance(it, dict):
            media.append(InputMediaAudio(media=it["id"], caption=cap))
        else:
            media.append(InputMediaAudio(
                media=FSInputFile(it.path), caption=cap,
                title=it.title or None, performer=it.performer or None,
                duration=it.duration or None,
            ))
    msgs = await tg_retry(lambda: msg.answer_media_group(media))
    return [{"kind": "audio", "id": m.audio.file_id} for m in msgs]


async def deliver(msg: Message, items: list, caption: str, kb=None) -> list[dict]:
    """همهٔ آیتم‌ها را می‌فرستد: عکس/ویدیو آلبومی، موزیک هم آلبومی (در صورت تعداد بالا)، بقیه تکی."""
    records: list[dict] = []
    kind_of = lambda x: x["kind"] if isinstance(x, dict) else x.kind  # noqa: E731
    visual = [x for x in items if kind_of(x) in ("photo", "video")]
    audio = [x for x in items if kind_of(x) == "audio"]
    rest = [x for x in items if kind_of(x) not in ("photo", "video", "audio")]
    has_cover = bool(visual) and bool(audio)  # کاور آمده: کپشن فقط زیر کاور، نه زیر هر آهنگ
    audio_caption = "" if has_cover else caption

    if len(visual) == 1:
        records.append(await send_one(msg, visual[0], caption, kb))
    elif visual:
        for i in range(0, len(visual), 10):
            chunk = visual[i:i + 10]
            cap = caption if i == 0 else ""
            try:
                records += await send_group(msg, chunk, cap)
            except TelegramAPIError:
                log.warning("media group failed, sending one by one", exc_info=True)
                for x in chunk:
                    records.append(await send_one(msg, x, cap, None))

    if len(audio) == 1:
        records.append(await send_one(msg, audio[0], audio_caption, kb))
    elif audio:
        for i in range(0, len(audio), 10):
            chunk = audio[i:i + 10]
            cap = audio_caption if i == 0 else ""
            try:
                records += await send_audio_group(msg, chunk, cap)
            except TelegramAPIError:
                log.warning("audio group failed, sending one by one", exc_info=True)
                for x in chunk:
                    records.append(await send_one(msg, x, cap, None))

    for x in rest:
        records.append(await send_one(msg, x, caption, kb))
    return records


# ───────────────────────────── منطق اصلی ─────────────────────────────
def is_group_message(message: Message) -> bool:
    return message.chat.type != "private"


def chat_lock(chat_id: int) -> asyncio.Lock:
    """قفل هر چت: لینک‌های یک چت به ترتیب می‌روند، چت‌های مختلف همزمان."""
    lk = CHAT_LOCKS.get(chat_id)
    if lk is None:
        lk = CHAT_LOCKS[chat_id] = asyncio.Lock()
    return lk


async def _run_in_thread(fn, *args):
    """تابع مسدودکننده را در thread اجرا می‌کند؛ در تایم‌اوت پروسه‌ها را می‌کشد."""
    tok = CancelToken()

    def runner():
        _JOB.token = tok
        try:
            return fn(*args)
        except JobCancelled:
            return None
        finally:
            _JOB.token = None

    fut = asyncio.get_running_loop().run_in_executor(None, runner)
    fut.add_done_callback(lambda f: f.cancelled() or f.exception())
    try:
        return await asyncio.wait_for(asyncio.shield(fut), JOB_TIMEOUT)
    except asyncio.TimeoutError:
        tok.cancel()
        try:
            await asyncio.wait_for(asyncio.shield(fut), 10)
        except Exception:  # noqa: BLE001
            pass
        raise


async def _run_fetch(url: str, plat: str, tmp: str) -> Result:
    sem = HEAVY if plat in ("spotify", "soundcloud") else SEM
    async with sem:
        return await _run_in_thread(fetch, url, plat, tmp)


async def process(message: Message, url: str, plat: str) -> None:
    """درخواست لینک را داخل نوبت همان چت پردازش می‌کند."""
    async with chat_lock(message.chat.id):
        await _process_locked(message, url, plat)


async def _process_locked(message: Message, url: str, plat: str) -> None:
    group = is_group_message(message)
    key = f"{plat}:{clean_url(url, plat)}"

    cached = cache_get(key)
    if cached:  # ارسال آنی با file_id
        try:
            kb = mp3_keyboard(cached["vid"]) if cached.get("vid") else None
            await deliver(message, cached["items"], cached["caption"], kb)
            return
        except Exception:  # noqa: BLE001
            log.info("stale cache for %s", key)
            cache_del(key)

    uid = message.from_user.id if message.from_user else message.chat.id
    if USER_ACTIVE.get(uid, 0) >= MAX_PER_USER:
        if not group:
            await message.reply("⏳ چند درخواست قبلی‌ات هنوز در حال انجام است. کمی صبر کن و بعد دوباره بفرست.")
        return

    # اگر همین لینک همین الان در چت دیگری در حال دانلود است، دوباره دانلود نمی‌کنیم
    if key in INFLIGHT:
        status = None if group else await message.reply("⏳ در حال آماده‌سازی…")
        try:
            await asyncio.wait_for(asyncio.shield(INFLIGHT[key]), 1200)
        except Exception:  # noqa: BLE001
            pass
        cached = cache_get(key)
        if cached:
            kb = mp3_keyboard(cached["vid"]) if cached.get("vid") else None
            try:
                await deliver(message, cached["items"], cached["caption"], kb)
            except Exception:  # noqa: BLE001
                log.exception("deliver after inflight failed")
            if status:
                await status.delete()
        elif status:
            await status.edit_text("❌ دریافت نشد. دوباره امتحان کن.")
        return

    fut: asyncio.Future = asyncio.get_running_loop().create_future()
    INFLIGHT[key] = fut
    USER_ACTIVE[uid] = USER_ACTIVE.get(uid, 0) + 1
    status = None
    tmp = tempfile.mkdtemp(prefix="simfa_")
    try:
        if not group:
            status = await message.reply("⏳ در حال دریافت…")
            await message.bot.send_chat_action(message.chat.id, ChatAction.UPLOAD_DOCUMENT)
        res = await _run_fetch(url, plat, tmp)
        caption = make_caption(res.caption) if res.caption else make_caption("")
        items = res.items
        if res.cover:  # اول کاور (به‌صورت عکس)، بعد موزیک
            items = [Item("photo", res.cover)] + res.items
        kb = mp3_keyboard(res.vid) if res.vid else None
        records = await deliver(message, items, caption, kb)
        cache_put(key, {"items": records, "caption": caption, "vid": res.vid})
        if status:
            await status.delete()
    except asyncio.TimeoutError:
        log.info("job timed out silently for %s (%ss)", url, JOB_TIMEOUT)
        if status:
            try:
                await status.delete()
            except TelegramAPIError:
                pass
    except UserError as e:
        if status:
            await status.edit_text(str(e))
        else:
            try:
                await message.reply(str(e))
            except TelegramAPIError:
                pass
    except Exception as e:  # noqa: BLE001
        log.exception("failed %s", url)
        if status:
            try:
                await status.edit_text(friendly_error(e, plat, url))
            except TelegramAPIError:
                pass
        else:
            try:
                await message.reply(friendly_error(e, plat, url))
            except TelegramAPIError:
                pass
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
        USER_ACTIVE[uid] = max(0, USER_ACTIVE.get(uid, 1) - 1)
        INFLIGHT.pop(key, None)
        if not fut.done():
            fut.set_result(None)


async def process_audio_first(message: Message, url: str, plat: str) -> None:
    """گزینهٔ MP3: فقط فایل صوتی کامل را می‌فرستد (نه ویدیو)."""
    group = is_group_message(message)
    key = f"ytaudio:{clean_url(url, plat)}"
    async with chat_lock(message.chat.id):
        cached = cache_get(key)
        if cached:
            try:
                await deliver(message, cached["items"], cached["caption"])
                return
            except Exception:  # noqa: BLE001
                cache_del(key)
        tmp = tempfile.mkdtemp(prefix="simfa_aud_")
        status = None
        try:
            if not group:
                status = await message.reply("⏳ در حال ساخت MP3…")
            async with HEAVY:
                res = await _run_in_thread(ytdlp_audio, url, tmp)
            caption = make_caption(res.caption) if res.caption else make_caption("")
            records = await deliver(message, res.items, caption)
            cache_put(key, {"items": records, "caption": caption})
            if status:
                await status.delete()
        except asyncio.TimeoutError:
            log.info("audio job timed out silently for %s", url)
            if status:
                try:
                    await status.delete()
                except TelegramAPIError:
                    pass
        except UserError as e:
            if status:
                await status.edit_text(str(e))
            else:
                try:
                    await message.reply(str(e))
                except TelegramAPIError:
                    pass
        except Exception as e:  # noqa: BLE001
            log.exception("audio failed %s", url)
            if status:
                try:
                    await status.edit_text(friendly_error(e, plat, url))
                except TelegramAPIError:
                    pass
            else:
                try:
                    await message.reply(friendly_error(e, plat, url))
                except TelegramAPIError:
                    pass
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


async def process_mp3(call: CallbackQuery, vid: str) -> None:
    url = f"https://www.youtube.com/watch?v={vid}"
    key = f"ytmp3:{vid}"
    msg = call.message
    if msg is None:
        return
    group = is_group_message(msg)
    async with chat_lock(msg.chat.id):
        cached = cache_get(key)
        if cached:
            try:
                await deliver(msg, cached["items"], "")
                return
            except Exception:  # noqa: BLE001
                cache_del(key)
        status = None
        if not group:
            status = await msg.answer("⏳ در حال ساخت MP3…")
            await msg.bot.send_chat_action(msg.chat.id, ChatAction.UPLOAD_DOCUMENT)
        tmp = tempfile.mkdtemp(prefix="simfa_")
        try:
            async with HEAVY:
                res = await _run_in_thread(ytdlp_audio, url, tmp)
            caption = f"🤖 @{BOT_USERNAME}" if BOT_USERNAME else ""
            records = await deliver(msg, res.items, caption)
            cache_put(key, {"items": records})
            if status:
                await status.delete()
        except asyncio.TimeoutError:
            log.info("mp3 job timed out silently for %s", vid)
            if status:
                try:
                    await status.delete()
                except TelegramAPIError:
                    pass
        except UserError as e:
            if status:
                await status.edit_text(str(e))
            else:
                try:
                    await msg.reply(str(e))
                except TelegramAPIError:
                    pass
        except Exception as e:  # noqa: BLE001
            log.exception("mp3 failed %s", vid)
            if status:
                try:
                    await status.edit_text(friendly_error(e, "youtube"))
                except TelegramAPIError:
                    pass
            else:
                try:
                    await msg.reply(friendly_error(e, "youtube"))
                except TelegramAPIError:
                    pass
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


WELCOME = (
    "سلام! من <b>Simfa Down</b> هستم 👋\n\n"
    "لینک رو بفرست، محتوا رو همون لحظه تحویل بگیر:\n"
    "▫️ یوتیوب\n▫️ اینستاگرام\n▫️ تیک‌تاک\n▫️ پینترست\n▫️ ایکس (توییتر)\n"
    "▫️ اسپاتیفای (آهنگ و آلبوم)\n▫️ ساندکلود (آهنگ و آلبوم)\n\n"
    "برای لینک یوتیوب، زیر ویدیو دکمهٔ دریافت MP3 هم می‌آید 🎵\n\n"
    "⚠️ این ربات مخصوص گروه Simfa است.\n"
    "✅ شما در لیست قرار دارید، Sorta به شما خوش‌آمد می‌گه :)"
)

UNAUTHORIZED_MSG = (
    "این ربات شخصی توسط Sorta ساخته شده است و مخصوص خودِ این فرد و اعضای گروه SIMFA می‌باشد."
)


async def main() -> None:
    global BOT_USERNAME
    if hasattr(os, "nice"):  # اولویت پایین: وی‌پی‌ان و سرویس‌های دیگر سرور اولویت دارند
        try:
            os.nice(10)
        except OSError:
            pass
    kwargs: dict = {"timeout": 900}
    if PROXY:
        kwargs["proxy"] = PROXY
    session = AiohttpSession(**kwargs)
    bot = Bot(TOKEN, session=session, default=DefaultBotProperties(parse_mode=ParseMode.HTML))
    dp = Dispatcher()

    async def acl_mw(handler, event, data):
        """هر کسی که مجاز نیست کاملاً نادیده گرفته می‌شود، جز وقتی /start بزند."""
        if isinstance(event, CallbackQuery):
            chat_id = event.message.chat.id if event.message else None
            uid = event.from_user.id if event.from_user else None
            if is_allowed(uid, chat_id):
                return await handler(event, data)
            return None
        uid = event.from_user.id if event.from_user else None
        if is_allowed(uid, event.chat.id):
            return await handler(event, data)
        if (event.text or "").startswith("/start"):
            try:
                await event.answer(UNAUTHORIZED_MSG)
            except TelegramAPIError:
                pass
        return None

    dp.message.outer_middleware(acl_mw)
    dp.callback_query.outer_middleware(acl_mw)

    @dp.my_chat_member()
    async def on_added(ev: ChatMemberUpdated):
        """ربات را فقط ادمین می‌تواند به گروه اضافه کند؛ بقیه → خودکار لفت می‌دهد."""
        if ev.chat.type == "private":
            return
        if ev.new_chat_member.status in ("member", "administrator"):
            if ev.from_user.id == ADMIN_ID:
                acl_add("chat", ev.chat.id)
                log.info("group allowed: %s", ev.chat.id)
            else:
                log.info("left unauthorized chat %s", ev.chat.id)
                try:
                    await ev.bot.send_message(ev.chat.id, UNAUTHORIZED_MSG)
                except TelegramAPIError:
                    pass
                try:
                    await ev.bot.leave_chat(ev.chat.id)
                except TelegramAPIError:
                    pass

    def admin_only(m: Message) -> bool:
        return bool(m.from_user and m.from_user.id == ADMIN_ID)

    @dp.message(Command("adduser"), admin_only)
    async def adduser(m: Message, command: CommandObject):
        target = None
        if m.reply_to_message and m.reply_to_message.from_user:
            target = m.reply_to_message.from_user.id
        elif command.args and command.args.strip().lstrip("-").isdigit():
            target = int(command.args.strip())
        if not target:
            await m.answer("آیدی عددی را بنویس: /adduser 123456789\nیا روی پیام او ریپلای کن.")
            return
        acl_add("user", target)
        await m.answer(f"✅ کاربر <code>{target}</code> اضافه شد.")

    @dp.message(Command("deluser"), admin_only)
    async def deluser(m: Message, command: CommandObject):
        if command.args and command.args.strip().lstrip("-").isdigit():
            acl_remove("user", int(command.args.strip()))
            await m.answer("🗑 حذف شد.")
        else:
            await m.answer("مثال: /deluser 123456789")

    @dp.message(Command("addgroup"), admin_only)
    async def addgroup(m: Message):
        if m.chat.type == "private":
            await m.answer("این دستور را داخل خود گروه بزن.")
            return
        acl_add("chat", m.chat.id)
        await m.answer("✅ این گروه مجاز شد.")

    @dp.message(Command("delgroup"), admin_only)
    async def delgroup(m: Message):
        acl_remove("chat", m.chat.id)
        await m.answer("🗑 این گروه از لیست مجاز حذف شد.")

    @dp.message(Command("list"), admin_only)
    async def list_(m: Message):
        u = "\n".join(f"<code>{i}</code>" for i in sorted(USERS)) or "—"
        c = "\n".join(f"<code>{i}</code>" for i in sorted(CHATS)) or "—"
        await m.answer(f"👤 کاربران مجاز:\n{u}\n\n👥 گروه‌های مجاز:\n{c}")

    @dp.message(CommandStart())
    async def start(m: Message):
        await m.answer(WELCOME)

    @dp.message(Command("help"))
    async def help_(m: Message):
        await m.answer(WELCOME)

    @dp.message(F.text | F.caption)
    async def on_text(m: Message):
        text = m.text or m.caption or ""
        urls = URL_RE.findall(text)
        found = False
        for u in dict.fromkeys(urls):  # بدون تکرار، با حفظ ترتیب
            plat = platform_of(u)
            if not plat:
                continue
            found = True
            if needs_choice(u, plat):
                req_id = pending_add(u, plat, m)
                await m.reply("🎬 ویدیو یا 🎵 MP3؟", reply_markup=ask_keyboard(req_id))
            else:  # شورت یوتیوب، استوری، بقیه پلتفرم‌ها، اسپاتیفای، ساندکلود: مستقیم
                spawn(process(m, u, plat))
        if not found and not is_group_message(m) and m.text:
            await m.answer("🔗 یک لینک از یوتیوب، اینستاگرام، تیک‌تاک، پینترست، ایکس، اسپاتیفای یا ساندکلود بفرست.")

    @dp.callback_query(F.data.startswith("dl:"))
    async def on_choice(call: CallbackQuery):
        _, choice, req_id = call.data.split(":", 2)
        entry = PENDING.pop(req_id, None)
        PENDING_TS.pop(req_id, None)
        if not entry:
            await call.answer("⌛ این درخواست منقضی شده. لینک را دوباره بفرست.", show_alert=True)
            return
        url, plat, orig_message = entry
        await call.answer("⏳" if choice == "audio" else "🎬")
        try:
            await call.message.edit_reply_markup(reply_markup=None)
        except TelegramAPIError:
            pass
        if choice == "audio":
            spawn(process_audio_first(orig_message, url, plat))
        else:
            spawn(process(orig_message, url, plat))

    @dp.callback_query(F.data.startswith("mp3:"))
    async def on_mp3(call: CallbackQuery):
        await call.answer("🎵 در حال آماده‌سازی…")
        spawn(process_mp3(call, call.data.split(":", 1)[1]))

    @dp.error()
    async def on_error(event):
        log.error("unhandled: %s", event.exception, exc_info=event.exception)
        return True

    me = await bot.get_me()
    BOT_USERNAME = me.username or ""
    if not getattr(me, "can_read_all_group_messages", True):
        log.warning("group privacy mode is ON: the bot will not see normal links in groups. "
                    "Disable it in BotFather (/setprivacy) and re-add the bot to the group, "
                    "or make the bot a group admin.")
    log.info("Simfa Down started as @%s", BOT_USERNAME)
    await bot.delete_webhook(drop_pending_updates=True)
    await dp.start_polling(bot, allowed_updates=["message", "callback_query", "my_chat_member"])


if __name__ == "__main__":
    while True:  # اگر به هر دلیل پروسه افتاد، خودش دوباره بالا می‌آید
        try:
            asyncio.run(main())
        except (KeyboardInterrupt, SystemExit):
            break
        except Exception:  # noqa: BLE001
            log.exception("crashed, restarting in 5s")
            time.sleep(5)
