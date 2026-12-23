import asyncio
import datetime
import io
import json
import math
import os
import queue
import random
import re
import shutil
import socket
import ssl
import threading
import time
import urllib.parse
from pathlib import Path
from tkinter import filedialog, messagebox, ttk
import tkinter as tk

import customtkinter as ctk
from PIL import Image, ImageDraw, ImageOps, ImageTk
from telethon import TelegramClient
from telethon.errors import FloodWaitError, RPCError, SessionPasswordNeededError
from telethon.tl.functions.channels import GetFullChannelRequest
from telethon.tl.functions.users import GetFullUserRequest
from telethon.tl.types import (
    Channel,
    ChannelParticipantsAdmins,
    Chat,
    MessageMediaContact,
    MessageMediaDocument,
    MessageMediaGeo,
    MessageMediaPhoto,
    MessageMediaPoll,
    MessageMediaWebPage,
    MessageService,
    PeerChannel,
    PeerChat,
    PeerUser,
    User,
)

try:
    from python_socks.async_.asyncio import Proxy as AsyncProxy
    HAS_PYTHON_SOCKS = True
except Exception:
    HAS_PYTHON_SOCKS = False

try:
    import cryptg  # noqa: F401
    HAS_CRYPTG = True
except Exception:
    HAS_CRYPTG = False

try:
    import openpyxl
    from openpyxl.drawing.image import Image as XLImage
    from openpyxl.styles import Alignment, Border, Font, PatternFill, Side
    from openpyxl.utils import get_column_letter
    HAS_OPENPYXL = True
except Exception:
    HAS_OPENPYXL = False

# ==================== 目录分离：data(永久核心) 与 cache(可删缓存) ====================
BASE_DIR = os.path.dirname(os.path.abspath(__file__))

DATA_DIR = os.path.join(BASE_DIR, "data")
SESSIONS_DIR = os.path.join(DATA_DIR, "sessions")
ACC_AVATAR_DIR = os.path.join(DATA_DIR, "account_avatars")
CONFIG_PATH = os.path.join(DATA_DIR, "config.json")

CACHE_DIR = os.path.join(BASE_DIR, "cache")
GRP_THUMB_DIR = os.path.join(CACHE_DIR, "group_thumbs")
USER_AVATAR_DIR = os.path.join(CACHE_DIR, "user_avatars")
MEDIA_DIR = os.path.join(CACHE_DIR, "media_thumbs")
RECORDS_DIR = os.path.join(CACHE_DIR, "records")

MSG_CACHE_PATH = os.path.join(RECORDS_DIR, "last_messages.json")
MEM_CACHE_PATH = os.path.join(RECORDS_DIR, "last_members.json")
CURSORS_PATH = os.path.join(RECORDS_DIR, "cursors.json")
ISSUES_PATH = os.path.join(RECORDS_DIR, "last_issues.json")

# ==================== 配色与尺寸常量 ====================
COL_SIDE_BG = "#1B2838"
COL_SIDE_ACTIVE = "#2AABEE"
COL_SIDE_TEXT = "#CBD5E1"
COL_ACC_BG = "#EBF2F8"
COL_ACC_ROW = "#F8FBFE"
COL_ACC_SEL = "#D6ECFB"
COL_ACC_BORDER = "#2AABEE"
COL_GRP_BG = "#FFFFFF"
COL_CHAT_BG = "#D7E7CA"
COL_CHAT_TILE = "#C6DAB7"
COL_SYS_PILL = "#7DA276"
COL_QUEUE_BG = "#F4F7FA"

MEDIA_THUMB_MAX = 150
AVATAR_SIZE = 44
PREVIEW_PAGE_SIZE = 50
RESAMPLE_LANCZOS = getattr(getattr(Image, "Resampling", Image), "LANCZOS", Image.BICUBIC)


def ensure_dirs():
    for d in (
        DATA_DIR,
        SESSIONS_DIR,
        ACC_AVATAR_DIR,
        CACHE_DIR,
        GRP_THUMB_DIR,
        USER_AVATAR_DIR,
        MEDIA_DIR,
        RECORDS_DIR,
    ):
        os.makedirs(d, exist_ok=True)


def load_json_safe(path, default):
    if not os.path.exists(path):
        return default
    try:
        with open(path, "r", encoding="utf-8-sig") as f:
            return json.load(f)
    except Exception:
        return default


def save_json_safe(path, data):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    tmp = path + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(data, f, ensure_ascii=False, indent=2)
    os.replace(tmp, path)


def dir_size_bytes(path):
    total = 0
    if not os.path.exists(path):
        return 0
    for root, _, files in os.walk(path):
        for fn in files:
            try:
                total += os.path.getsize(os.path.join(root, fn))
            except Exception:
                pass
    return total


def fmt_size(num_bytes):
    if num_bytes < 1024:
        return f"{num_bytes} B"
    if num_bytes < 1024 * 1024:
        return f"{num_bytes / 1024:.1f} KB"
    return f"{num_bytes / (1024 * 1024):.1f} MB"


def fmt_duration(sec):
    try:
        sec = int(round(float(sec)))
        m, s = divmod(sec, 60)
        h, m = divmod(m, 60)
        return f"{h}:{m:02d}:{s:02d}" if h else f"{m:02d}:{s:02d}"
    except Exception:
        return ""


def normalize_tg_link(raw):
    s = (raw or "").strip()
    if not s:
        return ""
    if s.startswith("https://t.me/") or s.startswith("http://t.me/"):
        return s.split("?")[0]
    if s.startswith("t.me/"):
        return ("https://" + s).split("?")[0]
    if s.startswith("@"):
        return "https://t.me/" + s[1:].split("?")[0]
    if re.fullmatch(r"[A-Za-z0-9_]{4,}", s):
        return "https://t.me/" + s
    return s


def phone_digits(phone):
    return re.sub(r"\D", "", str(phone or ""))


def short_proxy_tag(name):
    s = (name or "").strip()
    s = s.replace("日本静态家宽", "家宽").replace("日本家宽", "家宽").replace("日本", "")
    return s[:6] if s else ""


def resolve_session_stem(acc):
    digits = phone_digits(acc.get("phone", ""))
    if digits:
        cand = os.path.join(SESSIONS_DIR, digits)
        if os.path.exists(cand + ".session"):
            return cand
    sess = str(acc.get("session") or "").strip()
    if sess:
        stem = sess[:-8] if sess.lower().endswith(".session") else sess
        if os.path.exists(stem + ".session"):
            return stem
        base = os.path.basename(stem)
        cand2 = os.path.join(SESSIONS_DIR, base)
        if os.path.exists(cand2 + ".session"):
            return cand2
    return os.path.join(SESSIONS_DIR, digits or str(acc.get("id", "acc")))


def migrate_legacy_data():
    """首次启动 v4.0 时，自动将旧版 data/ 内的缓存分流至 cache/，绝不丢弃账号与代理。"""
    ensure_dirs()
    cfg = load_json_safe(CONFIG_PATH, None)
    cfg_dirty = False
    moved_items = 0

    def _safe_move(src, dst):
        nonlocal moved_items
        if not os.path.exists(src):
            return False
        os.makedirs(os.path.dirname(dst), exist_ok=True)
        try:
            if os.path.exists(dst):
                os.remove(src)
            else:
                shutil.move(src, dst)
            moved_items += 1
            return True
        except Exception:
            return False

    _safe_move(os.path.join(DATA_DIR, "last_messages_cache.json"), MSG_CACHE_PATH)
    _safe_move(os.path.join(DATA_DIR, "last_members_cache.json"), MEM_CACHE_PATH)

    old_media = os.path.join(DATA_DIR, "media_thumbs")
    if os.path.isdir(old_media):
        for fn in os.listdir(old_media):
            _safe_move(os.path.join(old_media, fn), os.path.join(MEDIA_DIR, fn))
        try:
            if not os.listdir(old_media):
                os.rmdir(old_media)
        except Exception:
            pass

    acc_avatar_files = set()
    if isinstance(cfg, dict):
        for a in cfg.get("accounts", []):
            ap = str(a.get("avatar_thumb") or "")
            if ap:
                acc_avatar_files.add(os.path.basename(ap))

    old_thumbs = os.path.join(DATA_DIR, "thumbs")
    if os.path.isdir(old_thumbs):
        for fn in os.listdir(old_thumbs):
            src = os.path.join(old_thumbs, fn)
            if not os.path.isfile(src):
                continue
            if fn in acc_avatar_files or fn.startswith("acc_"):
                _safe_move(src, os.path.join(ACC_AVATAR_DIR, fn))
            elif fn.startswith("grp_"):
                _safe_move(src, os.path.join(GRP_THUMB_DIR, fn))
            else:
                _safe_move(src, os.path.join(USER_AVATAR_DIR, fn))
        try:
            if not os.listdir(old_thumbs):
                os.rmdir(old_thumbs)
        except Exception:
            pass

    if isinstance(cfg, dict):
        for a in cfg.get("accounts", []):
            ap = str(a.get("avatar_thumb") or "")
            if ap and ("thumbs" in ap) and not os.path.exists(ap):
                new_ap = os.path.join(ACC_AVATAR_DIR, os.path.basename(ap))
                if os.path.exists(new_ap):
                    a["avatar_thumb"] = new_ap
                    cfg_dirty = True
        if cfg_dirty:
            save_json_safe(CONFIG_PATH, cfg)

    return moved_items


# ==================== PIL 图像辅助 ====================
def make_circle_rgba_from_path(path, size=36, grayscale=False):
    im = Image.open(path).convert("RGB")
    im = ImageOps.fit(im, (size, size), method=RESAMPLE_LANCZOS)
    if grayscale:
        im = ImageOps.grayscale(im).convert("RGB")
        im = Image.eval(im, lambda v: min(255, int(v * 0.85 + 32)))
    im = im.convert("RGBA")
    mask = Image.new("L", (size * 2, size * 2), 0)
    draw = ImageDraw.Draw(mask)
    draw.ellipse((0, 0, size * 2 - 1, size * 2 - 1), fill=255)
    mask = mask.resize((size, size), RESAMPLE_LANCZOS)
    im.putalpha(mask)
    return im


def make_initial_circle_rgba(name, size=36, online=True):
    palette = ["#2AABEE", "#10B981", "#F59E0B", "#8B5CF6", "#EC4899", "#06B6D4", "#6366F1"]
    s = (name or "?").strip()
    ch = s[0].upper() if s else "?"
    col = palette[sum(ord(c) for c in s) % len(palette)] if online else "#94A3B8"
    im = Image.new("RGBA", (size * 2, size * 2), (0, 0, 0, 0))
    draw = ImageDraw.Draw(im)
    draw.ellipse((0, 0, size * 2 - 1, size * 2 - 1), fill=col)
    try:
        from PIL import ImageFont
        font = ImageFont.truetype("msyhbd.ttc", int(size * 0.92))
    except Exception:
        font = None
    bbox = draw.textbbox((0, 0), ch, font=font)
    tw, th = bbox[2] - bbox[0], bbox[3] - bbox[1]
    draw.text(((size * 2 - tw) / 2 - bbox[0], (size * 2 - th) / 2 - bbox[1]), ch, fill="#FFFFFF", font=font)
    return im.resize((size, size), RESAMPLE_LANCZOS)


def make_tiny_avatar_from_bytes(raw, out_path, size=AVATAR_SIZE):
    im = Image.open(io.BytesIO(raw)).convert("RGB")
    im = ImageOps.fit(im, (size, size), method=RESAMPLE_LANCZOS)
    os.makedirs(os.path.dirname(out_path), exist_ok=True)
    im.save(out_path, format="JPEG", quality=72, optimize=True)
    return out_path


def make_tiny_media_thumb_from_bytes(raw, out_path, max_side=MEDIA_THUMB_MAX):
    im = Image.open(io.BytesIO(raw)).convert("RGB")
    im.thumbnail((max_side, max_side), RESAMPLE_LANCZOS)
    os.makedirs(os.path.dirname(out_path), exist_ok=True)
    im.save(out_path, format="JPEG", quality=68, optimize=True)
    return out_path


def add_online_dot(rgba_img, dot_color="#22C55E"):
    im = rgba_img.copy()
    w, h = im.size
    d = max(7, w // 3)
    draw = ImageDraw.Draw(im)
    x0, y0, x1, y1 = w - d - 1, h - d - 1, w - 1, h - 1
    draw.ellipse((x0 - 1, y0 - 1, x1 + 1, y1 + 1), fill="#FFFFFF")
    draw.ellipse((x0, y0, x1, y1), fill=dot_color)
    return im


def build_wallpaper_tile(w=180, h=180):
    im = Image.new("RGB", (w, h), COL_CHAT_BG)
    draw = ImageDraw.Draw(im)
    c = COL_CHAT_TILE
    draw.rounded_rectangle((14, 18, 46, 36), radius=6, outline=c, width=2)
    draw.polygon([(102, 24), (126, 16), (118, 40)], outline=c)
    draw.ellipse((62, 74, 88, 100), outline=c, width=2)
    draw.rounded_rectangle((128, 78, 164, 106), radius=8, outline=c, width=2)
    draw.polygon([(24, 128), (44, 140), (24, 152)], outline=c)
    draw.line((88, 140, 118, 130, 108, 154, 88, 140), fill=c, width=2)
    draw.ellipse((142, 138, 156, 152), outline=c, width=2)
    draw.polygon([(74, 16), (82, 26), (74, 36), (66, 26)], outline=c)
    return im


# ==================== 代理构造与测速 ====================
def build_telethon_proxy(px):
    if not px:
        return None
    ip = str(px.get("ip") or "").strip()
    if not ip:
        return None
    port = int(px.get("port") or 1080)
    user = str(px.get("user") or "").strip() or None
    pwd = str(px.get("pwd") or "").strip() or None
    return {
        "proxy_type": "socks5",
        "addr": ip,
        "port": port,
        "username": user,
        "password": pwd,
        "rdns": True,
    }


def build_proxy_url(px):
    ip = str(px.get("ip") or "").strip()
    port = int(px.get("port") or 1080)
    user = str(px.get("user") or "").strip()
    pwd = str(px.get("pwd") or "").strip()
    if user or pwd:
        eu = urllib.parse.quote(user, safe="")
        ep = urllib.parse.quote(pwd, safe="")
        return f"socks5://{eu}:{ep}@{ip}:{port}"
    return f"socks5://{ip}:{port}"


async def _proxy_open_stream(px, dest_host, dest_port, timeout=10.0):
    if HAS_PYTHON_SOCKS:
        p = AsyncProxy.from_url(build_proxy_url(px))
        sock = await asyncio.wait_for(p.connect(dest_host=dest_host, dest_port=dest_port), timeout=timeout)
        ssl_ctx = ssl.create_default_context() if dest_port == 443 else None
        return await asyncio.open_connection(
            sock=sock,
            ssl=ssl_ctx,
            server_hostname=dest_host if ssl_ctx else None,
        )
    raise RuntimeError("未安装 python-socks")


async def _orig_test_proxy_async(px, timeout=10.0):
    """测量连接 api.telegram.org:443 的真实 TLS/HTTP RTT 与代理出口 IP。"""
    t0 = time.monotonic()
    tg_ms = None
    exit_ip = ""
    status = "异常"
    err_msg = ""
    if not HAS_PYTHON_SOCKS:
        return {"tg_ms": None, "exit_ip": "", "status": "缺python-socks", "error": "请执行 pip install python-socks[asyncio]"}
    try:
        reader, writer = await _proxy_open_stream(px, "api.telegram.org", 443, timeout=timeout)
        try:
            t1 = time.monotonic()
            writer.write(b"HEAD / HTTP/1.1\r\nHost: api.telegram.org\r\nConnection: close\r\n\r\n")
            await writer.drain()
            data = await asyncio.wait_for(reader.read(64), timeout=timeout)
            tg_ms = int(round((time.monotonic() - t1) * 1000))
            if not data:
                tg_ms = int(round((time.monotonic() - t0) * 1000))
            status = "可用"
        finally:
            writer.close()
            try:
                await writer.wait_closed()
            except Exception:
                pass
    except Exception as e:
        err_msg = type(e).__name__
        status = f"失败({err_msg})"
        return {"tg_ms": None, "exit_ip": "", "status": status, "error": str(e)[:80]}

    try:
        reader, writer = await _proxy_open_stream(px, "api.ipify.org", 443, timeout=8.0)
        try:
            writer.write(b"GET /?format=text HTTP/1.1\r\nHost: api.ipify.org\r\nConnection: close\r\n\r\n")
            await writer.drain()
            resp = await asyncio.wait_for(reader.read(2048), timeout=8.0)
            txt = resp.decode("utf-8", errors="ignore")
            body = txt.split("\r\n\r\n", 1)[-1].strip()
            m = re.search(r"\b(?:\d{1,3}\.){3}\d{1,3}\b", body)
            if m:
                exit_ip = m.group(0)
        finally:
            writer.close()
            try:
                await writer.wait_closed()
            except Exception:
                pass
    except Exception:
        exit_ip = px.get("exit_ip", "")

    return {"tg_ms": tg_ms, "exit_ip": exit_ip, "status": status, "error": err_msg}


# === v4.3 robust proxy tester ===
import asyncio as _px_asyncio
import datetime as _px_dt
import re as _px_re
import ssl as _px_ssl
import time as _px_time


async def _tg_http_req_v43(reader, writer, host, path, method="HEAD", timeout=3.0):
    req = (
        f"{method} {path} HTTP/1.1\r\n"
        f"Host: {host}\r\n"
        "Connection: keep-alive\r\n"
        "User-Agent: Mozilla/5.0\r\n\r\n"
    ).encode("ascii")
    t0 = _px_time.monotonic()
    writer.write(req)
    await _px_asyncio.wait_for(writer.drain(), timeout=timeout)
    status_line = await _px_asyncio.wait_for(reader.readline(), timeout=timeout)
    rtt_ms = int((_px_time.monotonic() - t0) * 1000)
    if not status_line:
        raise ConnectionResetError("empty HTTP status line")
    headers = {}
    while True:
        hline = await _px_asyncio.wait_for(reader.readline(), timeout=timeout)
        if not hline or hline in (b"\r\n", b"\n"):
            break
        if b":" in hline:
            k, v = hline.decode("latin1", "ignore").split(":", 1)
            headers[k.strip().lower()] = v.strip()
    return status_line.decode("latin1", "ignore").strip(), headers, rtt_ms


async def _tg_open_socks_v43(ip, port, user, pwd, dest_host, dest_port, use_tls=False, timeout=4.0):
    from python_socks import ProxyType
    from python_socks.async_.asyncio import Proxy as _APx

    pr = _APx.create(
        proxy_type=ProxyType.SOCKS5,
        host=ip,
        port=port,
        username=user or None,
        password=pwd or None,
        rdns=True,
    )
    sk = None
    writer = None
    try:
        t0 = _px_time.monotonic()
        sk = await _px_asyncio.wait_for(
            pr.connect(dest_host=dest_host, dest_port=dest_port),
            timeout=timeout,
        )
        ssl_ctx = _px_ssl.create_default_context() if use_tls else None
        reader, writer = await _px_asyncio.wait_for(
            _px_asyncio.open_connection(
                sock=sk,
                ssl=ssl_ctx,
                server_hostname=dest_host if use_tls else None,
            ),
            timeout=timeout,
        )
        sk = None
        conn_ms = int((_px_time.monotonic() - t0) * 1000)
        return reader, writer, conn_ms
    except Exception:
        if writer is not None:
            try:
                writer.close()
            except Exception:
                pass
        elif sk is not None:
            try:
                sk.close()
            except Exception:
                pass
        raise


async def _tg_close_writer_v43(writer):
    if writer is None:
        return
    try:
        writer.close()
        await _px_asyncio.wait_for(writer.wait_closed(), timeout=1.2)
    except Exception:
        pass


async def _tg_fetch_exit_ip_v43(ip, port, user, pwd):
    endpoints = [
        ("api.ipify.org", 80, "/", False),
        ("icanhazip.com", 80, "/", False),
        ("ifconfig.me", 80, "/ip", False),
        ("api.ipify.org", 443, "/", True),
    ]
    for host, dport, path, tls in endpoints[:2]:
        writer = None
        try:
            reader, writer, _ = await _tg_open_socks_v43(
                ip, port, user, pwd, host, dport, use_tls=tls, timeout=3.0
            )
            req = (
                f"GET {path} HTTP/1.1\r\n"
                f"Host: {host}\r\n"
                "Connection: close\r\n"
                "User-Agent: curl/8.0\r\n\r\n"
            ).encode("ascii")
            writer.write(req)
            await _px_asyncio.wait_for(writer.drain(), timeout=2.5)
            raw = await _px_asyncio.wait_for(reader.read(4096), timeout=2.5)
            txt = raw.decode("utf-8", "ignore")
            body = txt.split("\r\n\r\n", 1)[-1] if "\r\n\r\n" in txt else txt
            m = _px_re.search(r"\b(?:\d{1,3}\.){3}\d{1,3}\b", body)
            if m:
                return m.group(0)
        except Exception:
            continue
        finally:
            await _tg_close_writer_v43(writer)
    return ""


async def _tg_proxy_probe_v43(px, retries=2):
    ip = str(px.get("ip") or "").strip()
    port = int(px.get("port") or 1080)
    user = str(px.get("user") if "user" in px else (px.get("username") or "")).strip() or None
    pwd = str(px.get("pwd") if "pwd" in px else (px.get("password") or "")).strip() or None
    ts = _px_dt.datetime.now().strftime("%m-%d %H:%M:%S")

    tg_ms = None
    conn_ms = None
    last_err = ""
    tg_ok = False

    for attempt in range(1, retries + 1):
        writer = None
        try:
            reader, writer, conn_ms = await _tg_open_socks_v43(
                ip, port, user, pwd, "api.telegram.org", 443, use_tls=True, timeout=4.0
            )
            _, hdrs, first_rtt = await _tg_http_req_v43(
                reader, writer, "api.telegram.org", "/", "HEAD", timeout=3.0
            )
            warm_rtts = []
            if hdrs.get("connection", "").lower() != "close":
                for _ in range(1):
                    try:
                        _, _, rtt = await _tg_http_req_v43(
                            reader, writer, "api.telegram.org", "/", "HEAD", timeout=2.5
                        )
                        warm_rtts.append(rtt)
                    except Exception:
                        break
            tg_ms = min(warm_rtts) if warm_rtts else first_rtt
            tg_ok = True
            last_err = ""
            break
        except Exception as e:
            etype = type(e).__name__
            emsg = str(e).strip()
            last_err = f"{etype}:{emsg}" if (emsg and len(emsg) <= 32 and emsg != etype) else etype
            if attempt < retries:
                await _px_asyncio.sleep(0.2)
        finally:
            await _tg_close_writer_v43(writer)

    if not tg_ok:
        return {
            "ok": False,
            "tg_ms": None,
            "node_ms": None,
            "conn_ms": None,
            "exit_ip": "",
            "status": f"失败({last_err})" if last_err else "失败",
            "note": f"TG连接失败({last_err})，已重试{retries}次 | {ts}",
        }

    node_ms = None
    writer = None
    try:
        reader, writer, _ = await _tg_open_socks_v43(
            ip, port, user, pwd, "www.gstatic.com", 80, use_tls=False, timeout=3.0
        )
        _, hdrs, first_nrtt = await _tg_http_req_v43(
            reader, writer, "www.gstatic.com", "/generate_204", "GET", timeout=2.5
        )
        warm_n = []
        if hdrs.get("connection", "").lower() != "close":
            try:
                _, _, nrtt = await _tg_http_req_v43(
                    reader, writer, "www.gstatic.com", "/generate_204", "GET", timeout=2.5
                )
                warm_n.append(nrtt)
            except Exception:
                pass
        node_ms = min(warm_n) if warm_n else first_nrtt
    except Exception:
        node_ms = None
    finally:
        await _tg_close_writer_v43(writer)

    exit_ip = await _tg_fetch_exit_ip_v43(ip, port, user, pwd)
    parts = []
    if node_ms is not None:
        parts.append(f"节点RTT {node_ms}ms")
    if conn_ms is not None:
        parts.append(f"TG建连 {conn_ms}ms")
    if not exit_ip:
        parts.append("出口IP未获取(不影响连TG)")
    parts.append(ts)
    return {
        "ok": True,
        "tg_ms": tg_ms,
        "node_ms": node_ms,
        "conn_ms": conn_ms,
        "exit_ip": exit_ip,
        "status": "可用",
        "note": " | ".join(parts),
    }
# === end v4.3 helper ===

async def test_proxy_async(p, *args, **kwargs):
    res = await _tg_proxy_probe_v43(p, retries=2)
    ok = bool(res["ok"])
    p["tg_ms"] = res["tg_ms"] if ok else None
    p["exit_ip"] = res["exit_ip"] or ""
    p["status"] = res["status"]
    p["note"] = res["note"]
    return {"error": ("" if ok else res["status"]), "exit_ip": p.get("exit_ip", ""), "status": res["status"], "tg_ms": res["tg_ms"]}



# ==================== 系统消息格式化 ====================
def format_service_action(msg, lookup_name):
    act = getattr(msg, "action", None)
    if act is None:
        return "系统消息"
    actor = lookup_name(getattr(msg, "from_id", None) or getattr(msg, "sender_id", None)) or "成员"
    cls = type(act).__name__
    if cls == "MessageActionChatAddUser":
        names = [lookup_name(u) or f"用户{u}" for u in (getattr(act, "users", None) or [])]
        return f"{actor} 邀请了 {', '.join(names)}" if names else f"{actor} 加入了群组"
    if cls == "MessageActionChatJoinedByLink":
        return f"{actor} 通过邀请链接加入群组"
    if cls == "MessageActionChatJoinedByRequest":
        return f"{actor} 经审批加入群组"
    if cls == "MessageActionChatDeleteUser":
        uid = getattr(act, "user_id", None)
        target = lookup_name(uid) or f"用户{uid}"
        if uid and uid == getattr(msg, "sender_id", None):
            return f"{actor} 退出了群组"
        return f"{actor} 移除了 {target}"
    if cls == "MessageActionChatEditTitle":
        return f"{actor} 将群名改为「{getattr(act, 'title', '')}」"
    if cls == "MessageActionChatEditPhoto":
        return f"{actor} 更新了群头像"
    if cls == "MessageActionChatDeletePhoto":
        return f"{actor} 删除了群头像"
    if cls == "MessageActionPinMessage":
        return f"{actor} 置顶了一条消息"
    if cls == "MessageActionGroupCall":
        dur = getattr(act, "duration", None)
        return f"群语音通话结束（{fmt_duration(dur)}）" if dur else "群语音通话已开启"
    if cls == "MessageActionChatCreate":
        return f"{actor} 创建了群组「{getattr(act, 'title', '')}」"
    if cls == "MessageActionChannelCreate":
        return f"创建了频道/超级群「{getattr(act, 'title', '')}」"
    if cls == "MessageActionChatMigrateTo":
        return "群组已升级为超级群"
    if cls == "MessageActionChannelMigrateFrom":
        return "已承接旧群历史记录"
    return f"系统事件：{cls.replace('MessageAction', '')}"


# ==================== 主应用 ====================
class TGCollectorV4:
    def __init__(self):
        ensure_dirs()
        self.migrated_count = migrate_legacy_data()

        ctk.set_appearance_mode("light")
        ctk.set_default_color_theme("blue")

        self.root = ctk.CTk()
        self.root.title("Telegram 群记录与成员采集器 v4.2 (AK-47 极速边读边采 · 含频道评论区)")
        self.root.geometry("1420x860")
        self.root.minsize(1120, 680)
        self.root.protocol("WM_DELETE_WINDOW", self._on_close)

        self.cfg = self._load_config()
        self.ui_queue = queue.Queue()

        # 独立后台 asyncio 事件循环
        self.loop = asyncio.new_event_loop()
        self.loop_thread = threading.Thread(target=self._run_loop, daemon=True)
        self.loop_thread.start()

        # 运行态数据
        self.clients = {}              # acc_id -> TelegramClient
        self.dialogs_cache = {}        # acc_id -> list of dict
        self.group_vars = {}           # gid -> BooleanVar
        self.group_custom_rules = {}   # gid -> dict
        self.current_account_id = None
        self.acc_state = "full"        # "full" | "half"
        self.acc_full_w = int(self.cfg.get("ui_prefs", {}).get("acc_full_w") or 255)
        self._acc_img_refs = []
        self._acc_card_widgets = {}
        self._preview_img_refs = []
        self._preview_redraw_job = None
        self._sash_save_job = None

        self.collected_messages = load_json_safe(MSG_CACHE_PATH, [])
        self.collected_members = load_json_safe(MEM_CACHE_PATH, [])
        self.group_cursors = load_json_safe(CURSORS_PATH, {})
        self.last_issues = load_json_safe(ISSUES_PATH, [])
        self.filtered_messages = []
        self.current_page = 1
        self.total_pages = 1
        self.current_tab = "members" if (self.collected_members and not self.collected_messages) else "chat"
        self.current_nav = "collect"

        self.collecting = False
        self.stop_event = threading.Event()

        # Tk 控制变量（默认：极速采用户模式）
        self.mode_var = tk.StringVar(value="count")
        self.var_count = tk.StringVar(value="10000")
        today = datetime.date.today()
        self.var_date_start = tk.StringVar(value=(today - datetime.timedelta(days=30)).strftime("%Y-%m-%d"))
        self.var_date_end = tk.StringVar(value=today.strftime("%Y-%m-%d"))
        self.var_dmin = tk.StringVar(value="0.1")
        self.var_dmax = tk.StringVar(value="0.8")

        self.var_excl_admin_bot = tk.BooleanVar(value=False)
        self.var_excl_service = tk.BooleanVar(value=False)
        self.var_dedup = tk.BooleanVar(value=True)
        self.var_only_new = tk.BooleanVar(value=False)
        self.var_dl_bio = tk.BooleanVar(value=False)
        self.var_dl_avatar = tk.BooleanVar(value=False)
        self.var_dl_media = tk.BooleanVar(value=False)

        self.var_only_media = tk.BooleanVar(value=False)
        self.var_mem_cross_dedup = tk.BooleanVar(value=True)
        self.var_mem_only_uname = tk.BooleanVar(value=False)
        self.var_mem_hide_del = tk.BooleanVar(value=True)
        self.log_expanded = True

        self._wall_tile = build_wallpaper_tile()
        self._wall_photo = ImageTk.PhotoImage(self._wall_tile)

        self._setup_styles()
        self._build_layout()
        self._render_account_cards()
        self._refresh_proxy_tree()
        self._update_cache_label()
        self._update_issue_btn()
        self._refresh_filtered_messages(reset_page=True)
        self._render_members_tree()
        self._switch_nav("collect")
        self._switch_tab(self.current_tab)

        if self.migrated_count > 0:
            self.log(f"已自动将 {self.migrated_count} 个旧缓存文件迁入 cache/ 文件夹，账号与代理完整保留。")
        self.log(
            f"v4.2 就绪 | 加速组件 cryptg: {'已启用' if HAS_CRYPTG else '未安装'} | "
            f"python-socks: {'已就绪' if HAS_PYTHON_SOCKS else '未安装'} | openpyxl: {'已就绪' if HAS_OPENPYXL else '未安装'}"
        )

        self.root.after(60, self._drain_ui_queue)
        self.root.after(250, self._restore_sashes)

    def _load_config(self):
        cfg = load_json_safe(CONFIG_PATH, {})
        if not isinstance(cfg, dict):
            cfg = {}
        cfg.setdefault("api_id", 0)
        cfg.setdefault("api_hash", "")
        cfg.setdefault("proxies", [])
        cfg.setdefault("accounts", [])
        cfg.setdefault("ui_prefs", {})
        return cfg

    def _save_config(self):
        save_json_safe(CONFIG_PATH, self.cfg)

    def _run_loop(self):
        asyncio.set_event_loop(self.loop)
        self.loop.run_forever()

    def run_coro(self, coro):
        return asyncio.run_coroutine_threadsafe(coro, self.loop)

    def ui(self, fn, *args, **kwargs):
        self.ui_queue.put((fn, args, kwargs))

    def _drain_ui_queue(self):
        try:
            for _ in range(80):
                fn, args, kwargs = self.ui_queue.get_nowait()
                try:
                    fn(*args, **kwargs)
                except Exception:
                    pass
        except queue.Empty:
            pass
        if self.root.winfo_exists():
            self.root.after(60, self._drain_ui_queue)

    def _setup_styles(self):
        style = ttk.Style(self.root)
        try:
            style.theme_use("clam")
        except Exception:
            pass
        style.configure(
            "V4.Treeview",
            font=("Microsoft YaHei UI", 11),
            rowheight=32,
            background="#FFFFFF",
            fieldbackground="#FFFFFF",
            foreground="#0F172A",
            borderwidth=0,
        )
        style.configure(
            "V4.Treeview.Heading",
            font=("Microsoft YaHei UI", 11, "bold"),
            background="#EEF3F8",
            foreground="#1E293B",
            relief="flat",
            padding=(6, 7),
        )
        style.map("V4.Treeview", background=[("selected", "#D6ECFB")], foreground=[("selected", "#0F172A")])

    # ==================== 整体界面构建 ====================
    def _build_layout(self):
        root_frame = tk.Frame(self.root, bg="#CBD5E1")
        root_frame.pack(fill="both", expand=True)

        # 外层横向可拖分隔：左侧菜单栏 | 右侧主内容
        self.outer_paned = tk.PanedWindow(
            root_frame, orient=tk.HORIZONTAL, sashwidth=7, sashpad=1,
            sashrelief="raised", bg="#94A3B8", bd=0,
        )
        self.outer_paned.pack(fill="both", expand=True)
        self.outer_paned.bind("<ButtonRelease-1>", self._schedule_save_sashes)

        # 左侧深蓝导航栏（可用鼠标拖宽窄）
        self.side_bar = tk.Frame(self.outer_paned, bg=COL_SIDE_BG)
        self.outer_paned.add(self.side_bar, minsize=56, width=78, stretch="never")

        self.btn_acc_toggle = ctk.CTkButton(
            self.side_bar, text="<<", width=42, height=30, corner_radius=6,
            fg_color="#2B3D52", hover_color="#3B516A", font=("Microsoft YaHei UI", 11, "bold"),
            command=self._toggle_acc_panel,
        )
        self.btn_acc_toggle.pack(fill="x", padx=6, pady=(10, 12))

        self.nav_btns = {}
        for key, label in (("proxy", "代理"), ("collect", "采集"), ("settings", "设置")):
            b = ctk.CTkButton(
                self.side_bar, text=label, width=46, height=42, corner_radius=8,
                fg_color="transparent", hover_color="#283A4E", text_color=COL_SIDE_TEXT,
                font=("Microsoft YaHei UI", 12, "bold"),
                command=lambda k=key: self._switch_nav(k),
            )
            b.pack(fill="x", padx=5, pady=4)
            self.nav_btns[key] = b

        self.lbl_side_stats = tk.Label(
            self.side_bar, text="代:0\n在:0", bg=COL_SIDE_BG, fg="#94A3B8",
            font=("Microsoft YaHei UI", 10), justify="center",
        )
        self.lbl_side_stats.pack(side="bottom", pady=12)

        # 右侧主容器
        self.main_area = tk.Frame(self.outer_paned, bg="#F8FAFC")
        self.outer_paned.add(self.main_area, minsize=680, stretch="always")

        self.page_collect = tk.Frame(self.main_area, bg="#F8FAFC")
        self.page_proxy = tk.Frame(self.main_area, bg="#F8FAFC")
        self.page_settings = tk.Frame(self.main_area, bg="#F8FAFC")

        self._build_collect_page()
        self._build_proxy_page()
        self._build_settings_page()

        self.root.bind_all("<MouseWheel>", self._global_mousewheel)

    def _switch_nav(self, key):
        self.current_nav = key
        for k, b in self.nav_btns.items():
            if k == key:
                b.configure(fg_color=COL_SIDE_ACTIVE, text_color="#FFFFFF")
            else:
                b.configure(fg_color="transparent", text_color=COL_SIDE_TEXT)
        for p in (self.page_collect, self.page_proxy, self.page_settings):
            p.pack_forget()
        if key == "collect":
            self.page_collect.pack(fill="both", expand=True)
        elif key == "proxy":
            self.page_proxy.pack(fill="both", expand=True)
            self._refresh_proxy_tree()
        else:
            self.page_settings.pack(fill="both", expand=True)
            self._refresh_settings_page()

    # -------------------- 采集主页面 --------------------
    def _build_collect_page(self):
        # 账号栏 | 群组列表 | 工作区 全部支持鼠标自由拖宽窄
        self.h_paned = tk.PanedWindow(
            self.page_collect, orient=tk.HORIZONTAL, sashwidth=7, sashpad=1,
            sashrelief="raised", bg="#94A3B8", bd=0,
        )
        self.h_paned.pack(fill="both", expand=True)
        self.h_paned.bind("<ButtonRelease-1>", self._on_h_sash_release)

        # 1. 高密度账号栏（grid 布局 + grid_remove 根治折叠展开错位）
        self.acc_panel = tk.Frame(self.h_paned, bg=COL_ACC_BG)
        self.acc_panel.rowconfigure(2, weight=1)
        self.acc_panel.columnconfigure(0, weight=1)
        self.h_paned.add(self.acc_panel, minsize=60, width=255, stretch="never")

        self.acc_head = tk.Frame(self.acc_panel, bg=COL_ACC_BG)
        self.acc_head.grid(row=0, column=0, sticky="ew", padx=6, pady=(6, 3))
        self.lbl_acc_title = tk.Label(
            self.acc_head, text="账号列表 (0)", bg=COL_ACC_BG, fg="#0F172A",
            font=("Microsoft YaHei UI", 11, "bold"),
        )
        self.lbl_acc_title.pack(side="left")

        self.acc_btn_bar = tk.Frame(self.acc_panel, bg=COL_ACC_BG)
        self.acc_btn_bar.grid(row=1, column=0, sticky="ew", padx=5, pady=(0, 4))
        for txt, col, hov, cmd in (
            ("+登录", "#2AABEE", "#1E96D1", self._open_login_dialog),
            ("连接", "#10B981", "#059669", self._connect_selected_account),
            ("断开", "#64748B", "#475569", self._disconnect_selected_account),
            ("删除", "#EF4444", "#DC2626", self._delete_selected_account),
        ):
            w = 58 if txt == "+登录" else 48
            ctk.CTkButton(
                self.acc_btn_bar, text=txt, width=w, height=28, corner_radius=5,
                fg_color=col, hover_color=hov, font=("Microsoft YaHei UI", 10, "bold"),
                command=cmd,
            ).pack(side="left", padx=2)

        self.acc_scroll = ctk.CTkScrollableFrame(
            self.acc_panel, width=32, fg_color=COL_ACC_BG, corner_radius=0,
            scrollbar_button_color="#B8CADB", scrollbar_button_hover_color="#8FA8BF",
        )
        self.acc_scroll.grid(row=2, column=0, sticky="nsew", padx=2, pady=(0, 4))

        # 2. 群列表区（按钮右对齐优先，永不被挤掉）
        self.grp_panel = tk.Frame(self.h_paned, bg=COL_GRP_BG)
        self.h_paned.add(self.grp_panel, minsize=210, width=275, stretch="never")

        g_top = tk.Frame(self.grp_panel, bg=COL_GRP_BG)
        g_top.pack(fill="x", padx=6, pady=(6, 4))
        tk.Label(g_top, text="群组列表 (仅点方框)", bg=COL_GRP_BG, fg="#0F172A", font=("Microsoft YaHei UI", 11, "bold")).pack(side="left")
        ctk.CTkButton(
            g_top, text="刷新", width=48, height=26, corner_radius=5,
            fg_color="#E2E8F0", hover_color="#CBD5E1", text_color="#0F172A",
            font=("Microsoft YaHei UI", 10), command=self._reload_dialogs_clicked,
        ).pack(side="right")

        g_bar = tk.Frame(self.grp_panel, bg=COL_GRP_BG)
        g_bar.pack(fill="x", padx=6, pady=(0, 4))
        ctk.CTkButton(
            g_bar, text="清空", width=44, height=26, corner_radius=5,
            fg_color="#E2E8F0", hover_color="#CBD5E1", text_color="#0F172A",
            font=("Microsoft YaHei UI", 10), command=lambda: self._batch_toggle_groups(False),
        ).pack(side="right", padx=(2, 0))
        ctk.CTkButton(
            g_bar, text="全选", width=44, height=26, corner_radius=5,
            fg_color="#E2E8F0", hover_color="#CBD5E1", text_color="#0F172A",
            font=("Microsoft YaHei UI", 10), command=lambda: self._batch_toggle_groups(True),
        ).pack(side="right", padx=(4, 0))
        self.ent_group_filter = ctk.CTkEntry(
            g_bar, width=80, placeholder_text="搜群名/链接...", height=28, font=("Microsoft YaHei UI", 11),
        )
        self.ent_group_filter.pack(side="left", fill="x", expand=True)
        self.ent_group_filter.bind("<KeyRelease>", lambda e: self._render_group_checkboxes())

        self.grp_scroll = ctk.CTkScrollableFrame(
            self.grp_panel, width=32, fg_color=COL_GRP_BG, corner_radius=0,
            scrollbar_button_color="#CBD5E1", scrollbar_button_hover_color="#94A3B8",
        )
        self.grp_scroll.pack(fill="both", expand=True, padx=2, pady=(0, 4))

        # 3. 右侧工作区
        self.work_panel = tk.Frame(self.h_paned, bg="#F8FAFC")
        self.h_paned.add(self.work_panel, minsize=520, stretch="always")

        self._build_top_controls(self.work_panel)

        # 纵向可拖分隔：待采集队列 | 下方预览与汇总
        self.v_paned = tk.PanedWindow(
            self.work_panel, orient=tk.VERTICAL, sashwidth=7, sashpad=1,
            sashrelief="raised", bg="#94A3B8", bd=0,
        )
        self.v_paned.pack(fill="both", expand=True, padx=6, pady=(2, 2))
        self.v_paned.bind("<ButtonRelease-1>", self._schedule_save_sashes)

        # 上窗格：待采集队列
        self.queue_wrap = tk.Frame(self.v_paned, bg=COL_QUEUE_BG, highlightbackground="#CBD5E1", highlightthickness=1)
        self.v_paned.add(self.queue_wrap, minsize=62, height=106, stretch="never")

        q_head = tk.Frame(self.queue_wrap, bg="#EDF2F7")
        q_head.pack(fill="x")
        self.lbl_queue_title = tk.Label(
            q_head, text="待采集队列 (0)", bg="#EDF2F7", fg="#0F172A",
            font=("Microsoft YaHei UI", 11, "bold"), padx=6, pady=3,
        )
        self.lbl_queue_title.pack(side="left")
        tk.Label(
            q_head, text="拖动横条调高度 · 可逐群单独设置",
            bg="#EDF2F7", fg="#64748B", font=("Microsoft YaHei UI", 10), padx=6,
        ).pack(side="right")

        self.queue_scroll = ctk.CTkScrollableFrame(self.queue_wrap, width=32, fg_color=COL_QUEUE_BG, corner_radius=0)
        self.queue_scroll.pack(fill="both", expand=True, padx=2, pady=2)

        # 下窗格：标签页 + 预览/汇总
        self.view_wrap = tk.Frame(self.v_paned, bg="#FFFFFF")
        self.v_paned.add(self.view_wrap, minsize=220, stretch="always")

        self._build_view_tabs(self.view_wrap)
        self._build_bottom_status_and_log(self.work_panel)

    def _build_top_controls(self, parent):
        ctrl = tk.Frame(parent, bg="#FFFFFF", highlightbackground="#DCE5EF", highlightthickness=1)
        ctrl.pack(fill="x", padx=6, pady=(6, 2))

        # 第 1 行：范围单选 + 延迟
        r1 = tk.Frame(ctrl, bg="#FFFFFF")
        r1.pack(fill="x", padx=6, pady=(5, 2))

        ctk.CTkRadioButton(
            r1, text="按数量:", variable=self.mode_var, value="count",
            font=("Microsoft YaHei UI", 11, "bold"), radiobutton_width=16, radiobutton_height=16,
            width=78,
        ).pack(side="left")
        ctk.CTkEntry(r1, textvariable=self.var_count, width=72, height=28, font=("Microsoft YaHei UI", 11)).pack(side="left", padx=(0, 10))

        ctk.CTkRadioButton(
            r1, text="按日期:", variable=self.mode_var, value="date",
            font=("Microsoft YaHei UI", 11), radiobutton_width=16, radiobutton_height=16,
            width=76,
        ).pack(side="left")
        ctk.CTkEntry(r1, textvariable=self.var_date_start, width=96, height=28, font=("Microsoft YaHei UI", 11)).pack(side="left")
        tk.Label(r1, text="至", bg="#FFFFFF", fg="#475569", font=("Microsoft YaHei UI", 10)).pack(side="left", padx=3)
        ctk.CTkEntry(r1, textvariable=self.var_date_end, width=96, height=28, font=("Microsoft YaHei UI", 11)).pack(side="left", padx=(0, 10))

        ctk.CTkRadioButton(
            r1, text="全部历史", variable=self.mode_var, value="all",
            font=("Microsoft YaHei UI", 11), radiobutton_width=16, radiobutton_height=16,
            width=84,
        ).pack(side="left", padx=(0, 10))

        tk.Label(r1, text="简介延迟(s):", bg="#FFFFFF", fg="#475569", font=("Microsoft YaHei UI", 10)).pack(side="left")
        ctk.CTkEntry(r1, textvariable=self.var_dmin, width=42, height=28, font=("Microsoft YaHei UI", 11)).pack(side="left", padx=2)
        tk.Label(r1, text="~", bg="#FFFFFF", fg="#475569", font=("Microsoft YaHei UI", 10)).pack(side="left")
        ctk.CTkEntry(r1, textvariable=self.var_dmax, width=42, height=28, font=("Microsoft YaHei UI", 11)).pack(side="left", padx=(2, 4))

        # 第 2 行：轻量开关 + 启停按钮（右侧优先不裁剪）
        r2 = tk.Frame(ctrl, bg="#FFFFFF")
        r2.pack(fill="x", padx=6, pady=(3, 2))

        self.btn_stop = ctk.CTkButton(
            r2, text="停止", width=56, height=28, corner_radius=5,
            fg_color="#EF4444", hover_color="#DC2626", font=("Microsoft YaHei UI", 11, "bold"),
            state="disabled", command=self._stop_collect,
        )
        self.btn_stop.pack(side="right", padx=(4, 0))

        self.btn_start = ctk.CTkButton(
            r2, text="开始边读边采", width=116, height=28, corner_radius=5,
            fg_color="#2AABEE", hover_color="#1E96D1", font=("Microsoft YaHei UI", 11, "bold"),
            command=self._start_collect,
        )
        self.btn_start.pack(side="right", padx=(8, 0))

        for txt, var, tip_col in (
            ("去重(每人最新)", self.var_dedup, "#0F172A"),
            ("只补新消息", self.var_only_new, "#0369A1"),
            ("排管理/机器", self.var_excl_admin_bot, "#334155"),
            ("排系统消息", self.var_excl_service, "#334155"),
            ("抓简介", self.var_dl_bio, "#B45309"),
            ("抓头像", self.var_dl_avatar, "#B45309"),
            ("抓图缩略", self.var_dl_media, "#B45309"),
        ):
            ctk.CTkCheckBox(
                r2, text=txt, variable=var, checkbox_width=16, checkbox_height=16,
                text_color=tip_col, font=("Microsoft YaHei UI", 11),
                width=20,
            ).pack(side="left", padx=(0, 10))

        # 第 3 行：报告/缓存清理/导出（独立成行，小窗也不裁剪）
        r3 = tk.Frame(ctrl, bg="#F8FAFC")
        r3.pack(fill="x", padx=6, pady=(3, 5))

        self.btn_issue_report = ctk.CTkButton(
            r3, text="问题报告(0)", width=96, height=26, corner_radius=5,
            fg_color="#E2E8F0", hover_color="#CBD5E1", text_color="#334155",
            font=("Microsoft YaHei UI", 10, "bold"), command=self._show_issue_report,
        )
        self.btn_issue_report.pack(side="left", padx=(0, 6))

        self.btn_clear_cache = ctk.CTkButton(
            r3, text="清理缓存", width=74, height=26, corner_radius=5,
            fg_color="#FEF3C7", hover_color="#FDE68A", text_color="#92400E",
            font=("Microsoft YaHei UI", 10, "bold"), command=self._clear_cache_clicked,
        )
        self.btn_clear_cache.pack(side="left", padx=(0, 6))

        self.lbl_cache_size = tk.Label(
            r3, text="缓存: 0.0 MB", bg="#F8FAFC", fg="#475569", font=("Microsoft YaHei UI", 10),
        )
        self.lbl_cache_size.pack(side="left", padx=(0, 10))

        ctk.CTkButton(
            r3, text="清空结果", width=72, height=26, corner_radius=5,
            fg_color="#E2E8F0", hover_color="#CBD5E1", text_color="#0F172A",
            font=("Microsoft YaHei UI", 10), command=self._clear_results,
        ).pack(side="left")

        ctk.CTkButton(
            r3, text="双表含图(.xlsx)", width=112, height=26, corner_radius=5,
            fg_color="#059669", hover_color="#047857", font=("Microsoft YaHei UI", 10, "bold"),
            command=lambda: self._export_xlsx(include_images=True),
        ).pack(side="right", padx=(4, 0))
        ctk.CTkButton(
            r3, text="极速纯表(.xlsx)", width=112, height=26, corner_radius=5,
            fg_color="#0D9488", hover_color="#0F766E", font=("Microsoft YaHei UI", 10, "bold"),
            command=lambda: self._export_xlsx(include_images=False),
        ).pack(side="right", padx=(4, 0))
        ctk.CTkButton(
            r3, text="复制当前表", width=86, height=26, corner_radius=5,
            fg_color="#E2E8F0", hover_color="#CBD5E1", text_color="#0F172A",
            font=("Microsoft YaHei UI", 10), command=self._copy_current_table,
        ).pack(side="right", padx=(4, 0))

    def _build_view_tabs(self, parent):
        bar = tk.Frame(parent, bg="#F1F5F9", highlightbackground="#DCE5EF", highlightthickness=1)
        bar.pack(fill="x")

        self.btn_tab_chat = ctk.CTkButton(
            bar, text="聊天记录预览", width=118, height=28, corner_radius=5,
            font=("Microsoft YaHei UI", 11, "bold"), command=lambda: self._switch_tab("chat"),
        )
        self.btn_tab_chat.pack(side="left", padx=(6, 4), pady=4)

        self.btn_tab_mem = ctk.CTkButton(
            bar, text="群成员汇总表 (0)", width=152, height=28, corner_radius=5,
            font=("Microsoft YaHei UI", 11, "bold"), command=lambda: self._switch_tab("members"),
        )
        self.btn_tab_mem.pack(side="left", padx=(0, 8), pady=4)

        self.ent_view_search = ctk.CTkEntry(bar, placeholder_text="搜发言人/用户名/内容...", width=170, height=28, font=("Microsoft YaHei UI", 11))
        self.ent_view_search.pack(side="left", padx=(0, 8))
        self.ent_view_search.bind("<KeyRelease>", self._on_view_filter_changed)

        # 聊天页专属控件
        self.chat_tools = tk.Frame(bar, bg="#F1F5F9")
        ctk.CTkCheckBox(
            self.chat_tools, text="只看媒体", variable=self.var_only_media,
            checkbox_width=16, checkbox_height=16, font=("Microsoft YaHei UI", 11),
            command=lambda: self._refresh_filtered_messages(reset_page=True),
        ).pack(side="left", padx=(0, 8))

        self.lbl_page = tk.Label(self.chat_tools, text="0/0 (共0条)", bg="#F1F5F9", fg="#334155", font=("Microsoft YaHei UI", 10))
        ctk.CTkButton(self.chat_tools, text="末页", width=44, height=24, fg_color="#E2E8F0", text_color="#0F172A", hover_color="#CBD5E1", font=("Microsoft YaHei UI", 10), command=lambda: self._goto_page(self.total_pages)).pack(side="right", padx=2)
        ctk.CTkButton(self.chat_tools, text=">", width=28, height=24, fg_color="#E2E8F0", text_color="#0F172A", hover_color="#CBD5E1", font=("Microsoft YaHei UI", 10), command=lambda: self._goto_page(self.current_page + 1)).pack(side="right", padx=2)
        self.lbl_page.pack(side="right", padx=4)
        ctk.CTkButton(self.chat_tools, text="<", width=28, height=24, fg_color="#E2E8F0", text_color="#0F172A", hover_color="#CBD5E1", font=("Microsoft YaHei UI", 10), command=lambda: self._goto_page(self.current_page - 1)).pack(side="right", padx=2)
        ctk.CTkButton(self.chat_tools, text="首页", width=44, height=24, fg_color="#E2E8F0", text_color="#0F172A", hover_color="#CBD5E1", font=("Microsoft YaHei UI", 10), command=lambda: self._goto_page(1)).pack(side="right", padx=2)

        # 成员页专属控件
        self.mem_tools = tk.Frame(bar, bg="#F1F5F9")
        for txt, var in (
            ("跨群总去重", self.var_mem_cross_dedup),
            ("仅留有@用户名", self.var_mem_only_uname),
            ("隐藏已注销", self.var_mem_hide_del),
        ):
            ctk.CTkCheckBox(
                self.mem_tools, text=txt, variable=var,
                checkbox_width=16, checkbox_height=16, font=("Microsoft YaHei UI", 11),
                command=self._render_members_tree,
            ).pack(side="left", padx=(0, 10))

        # 预览内容容器
        self.content_holder = tk.Frame(parent, bg="#FFFFFF")
        self.content_holder.pack(fill="both", expand=True)

        # 聊天预览 Canvas
        self.chat_frame = tk.Frame(self.content_holder, bg=COL_CHAT_BG)
        self.preview_canvas = tk.Canvas(self.chat_frame, bg=COL_CHAT_BG, highlightthickness=0, bd=0)
        self.preview_vsb = ttk.Scrollbar(self.chat_frame, orient="vertical", command=self.preview_canvas.yview)
        self.preview_canvas.configure(yscrollcommand=self.preview_vsb.set)
        self.preview_canvas.grid(row=0, column=0, sticky="nsew")
        self.preview_vsb.grid(row=0, column=1, sticky="ns")
        self.chat_frame.rowconfigure(0, weight=1)
        self.chat_frame.columnconfigure(0, weight=1)
        self.preview_canvas.bind("<Configure>", self._schedule_preview_redraw)

        # 群成员汇总表（全列上下严格居中 + stretch=False 同步调整宽窄）
        self.mem_frame = tk.Frame(self.content_holder, bg="#FFFFFF")
        self.mem_cols = ("group_name", "username", "name", "has_avatar", "bio", "last_time", "group_link")
        self.mem_tree = ttk.Treeview(
            self.mem_frame, columns=self.mem_cols, show="headings",
            style="V4.Treeview", selectmode="extended",
        )
        col_specs = [
            ("group_name", "群名称", 165),
            ("username", "用户名", 150),
            ("name", "姓名", 160),
            ("has_avatar", "头像", 68),
            ("bio", "个人简介", 300),
            ("last_time", "最后发言时间", 175),
            ("group_link", "群链接", 220),
        ]
        for cid, label, width in col_specs:
            self.mem_tree.heading(cid, text=label, anchor="center")
            self.mem_tree.column(cid, width=width, minwidth=50, anchor="center", stretch=False)

        m_vsb = ttk.Scrollbar(self.mem_frame, orient="vertical", command=self.mem_tree.yview)
        m_hsb = ttk.Scrollbar(self.mem_frame, orient="horizontal", command=self.mem_tree.xview)
        self.mem_tree.configure(yscrollcommand=m_vsb.set, xscrollcommand=m_hsb.set)
        self.mem_tree.grid(row=0, column=0, sticky="nsew")
        m_vsb.grid(row=0, column=1, sticky="ns")
        m_hsb.grid(row=1, column=0, sticky="ew")
        self.mem_frame.rowconfigure(0, weight=1)
        self.mem_frame.columnconfigure(0, weight=1)

    def _build_bottom_status_and_log(self, parent):
        st_bar = tk.Frame(parent, bg="#EEF2F6", highlightbackground="#CBD5E1", highlightthickness=1)
        st_bar.pack(fill="x", padx=6, pady=(2, 2))

        self.progress = ctk.CTkProgressBar(st_bar, width=190, height=13, progress_color="#2AABEE")
        self.progress.set(0.0)
        self.progress.pack(side="left", padx=(6, 8), pady=5)

        self.lbl_status = tk.Label(
            st_bar, text="0.0% | 就绪", bg="#EEF2F6", fg="#0F172A",
            font=("Microsoft YaHei UI", 10), anchor="w",
        )
        self.lbl_status.pack(side="left", fill="x", expand=True)

        self.btn_log_toggle = ctk.CTkButton(
            st_bar, text="收起日志", width=74, height=24, corner_radius=4,
            fg_color="#CBD5E1", hover_color="#94A3B8", text_color="#0F172A",
            font=("Microsoft YaHei UI", 10), command=self._toggle_log_box,
        )
        self.btn_log_toggle.pack(side="right", padx=6, pady=3)

        self.log_frame = tk.Frame(parent, bg="#0F172A", height=135)
        self.log_frame.pack(fill="x", padx=6, pady=(0, 6))
        self.log_frame.pack_propagate(False)

        self.txt_log = tk.Text(
            self.log_frame, bg="#0F172A", fg="#E2E8F0", font=("Consolas", 10),
            bd=0, relief="flat", wrap="word", state="disabled",
        )
        l_vsb = ttk.Scrollbar(self.log_frame, orient="vertical", command=self.txt_log.yview)
        self.txt_log.configure(yscrollcommand=l_vsb.set)
        self.txt_log.pack(side="left", fill="both", expand=True, padx=(6, 0), pady=4)
        l_vsb.pack(side="right", fill="y", pady=4)

    def _build_proxy_page(self):
        head = tk.Frame(self.page_proxy, bg="#FFFFFF", highlightbackground="#DCE5EF", highlightthickness=1)
        head.pack(fill="x", padx=10, pady=(10, 6))
        tk.Label(head, text="静态家宽代理池 (SOCKS5)", bg="#FFFFFF", fg="#0F172A", font=("Microsoft YaHei UI", 13, "bold")).pack(side="left", padx=12, pady=10)

        for txt, col, hov, cmd in (
            ("批量导入", "#2AABEE", "#1E96D1", self._open_batch_import_proxy),
            ("新增单条", "#3B82F6", "#2563EB", self._open_add_proxy_dialog),
            ("测速全部", "#10B981", "#059669", self._test_all_proxies),
            ("删除选中", "#EF4444", "#DC2626", self._delete_selected_proxy),
        ):
            ctk.CTkButton(
                head, text=txt, width=82, height=28, corner_radius=6,
                fg_color=col, hover_color=hov, font=("Microsoft YaHei UI", 11, "bold"),
                command=cmd,
            ).pack(side="right", padx=(0, 8), pady=8)

        body = tk.Frame(self.page_proxy, bg="#FFFFFF")
        body.pack(fill="both", expand=True, padx=10, pady=(0, 10))

        cols = ("name", "ip", "port", "max_acc", "bound", "tg_ms", "exit_ip", "status", "note")
        self.proxy_tree = ttk.Treeview(body, columns=cols, show="headings", style="V4.Treeview")
        specs = [
            ("name", "名称", 110),
            ("ip", "IP地址", 145),
            ("port", "端口", 70),
            ("max_acc", "上限", 55),
            ("bound", "已绑账号", 75),
            ("tg_ms", "TG延迟(ms)", 105),
            ("exit_ip", "出口IP", 135),
            ("status", "状态", 195),
            ("note", "备注", 360),
        ]
        for cid, label, w in specs:
            self.proxy_tree.heading(cid, text=label, anchor="center")
            self.proxy_tree.column(cid, width=w, minwidth=50, anchor="center", stretch=False)
        p_vsb = ttk.Scrollbar(body, orient="vertical", command=self.proxy_tree.yview)
        p_hsb = ttk.Scrollbar(body, orient="horizontal", command=self.proxy_tree.xview)
        self.proxy_tree.configure(yscrollcommand=p_vsb.set, xscrollcommand=p_hsb.set)
        self.proxy_tree.grid(row=0, column=0, sticky="nsew")
        p_vsb.grid(row=0, column=1, sticky="ns")
        p_hsb.grid(row=1, column=0, sticky="ew")
        body.rowconfigure(0, weight=1)
        body.columnconfigure(0, weight=1)

    # -------------------- 设置页 --------------------
    def _build_settings_page(self):
        box = tk.Frame(self.page_settings, bg="#FFFFFF", highlightbackground="#DCE5EF", highlightthickness=1)
        box.pack(fill="x", padx=16, pady=16)

        tk.Label(box, text="Telegram API 设置", bg="#FFFFFF", fg="#0F172A", font=("Microsoft YaHei UI", 13, "bold")).grid(row=0, column=0, columnspan=2, sticky="w", padx=16, pady=(14, 10))
        tk.Label(box, text="API ID:", bg="#FFFFFF", fg="#334155", font=("Microsoft YaHei UI", 11)).grid(row=1, column=0, sticky="e", padx=12, pady=6)
        self.ent_api_id = ctk.CTkEntry(box, width=260, height=30)
        self.ent_api_id.grid(row=1, column=1, sticky="w", padx=6, pady=6)

        tk.Label(box, text="API Hash:", bg="#FFFFFF", fg="#334155", font=("Microsoft YaHei UI", 11)).grid(row=2, column=0, sticky="e", padx=12, pady=6)
        self.ent_api_hash = ctk.CTkEntry(box, width=380, height=30)
        self.ent_api_hash.grid(row=2, column=1, sticky="w", padx=6, pady=6)

        ctk.CTkButton(
            box, text="保存 API 配置", width=130, height=32, fg_color="#2AABEE", hover_color="#1E96D1",
            font=("Microsoft YaHei UI", 11, "bold"), command=self._save_api_settings,
        ).grid(row=3, column=1, sticky="w", padx=6, pady=(8, 16))

        info = tk.Frame(self.page_settings, bg="#FFFFFF", highlightbackground="#DCE5EF", highlightthickness=1)
        info.pack(fill="x", padx=16, pady=(0, 16))
        tk.Label(info, text="数据与缓存分区管理", bg="#FFFFFF", fg="#0F172A", font=("Microsoft YaHei UI", 13, "bold")).pack(anchor="w", padx=16, pady=(14, 6))
        self.lbl_settings_paths = tk.Label(
            info, text="", bg="#FFFFFF", fg="#334155", font=("Microsoft YaHei UI", 10), justify="left",
        )
        self.lbl_settings_paths.pack(anchor="w", padx=16, pady=4)

        bbar = tk.Frame(info, bg="#FFFFFF")
        bbar.pack(anchor="w", padx=16, pady=(8, 14))
        ctk.CTkButton(bbar, text="打开 data 永久区", width=130, height=30, fg_color="#334155", command=lambda: os.startfile(DATA_DIR)).pack(side="left", padx=(0, 8))
        ctk.CTkButton(bbar, text="打开 cache 缓存区", width=135, height=30, fg_color="#64748B", command=lambda: os.startfile(CACHE_DIR)).pack(side="left", padx=(0, 8))
        ctk.CTkButton(bbar, text="一键清理 cache 缓存", width=150, height=30, fg_color="#F59E0B", hover_color="#D97706", text_color="#FFFFFF", command=self._clear_cache_clicked).pack(side="left")

    def _refresh_settings_page(self):
        self.ent_api_id.delete(0, "end")
        self.ent_api_id.insert(0, str(self.cfg.get("api_id") or ""))
        self.ent_api_hash.delete(0, "end")
        self.ent_api_hash.insert(0, str(self.cfg.get("api_hash") or ""))
        ds = fmt_size(dir_size_bytes(DATA_DIR))
        cs = fmt_size(dir_size_bytes(CACHE_DIR))
        self.lbl_settings_paths.configure(
            text=(
                f"• 永久核心区 data/ ({ds})：保存 config.json(API/代理/账号)、sessions/(登录凭证)、account_avatars/(你的账号头像) — 绝对不要删\n"
                f"• 可删缓存区 cache/ ({cs})：保存 group_thumbs/、user_avatars/、media_thumbs/、records/(采集结果/游标/问题报告) — 可随时清空\n"
                f"• 加速组件 cryptg：{'已安装（抓图加速生效）' if HAS_CRYPTG else '未安装（抓图时可选装 pip install telethon[cryptg]）'}"
            )
        )

    def _save_api_settings(self):
        try:
            aid = int(self.ent_api_id.get().strip())
        except Exception:
            messagebox.showerror("格式错误", "API ID 必须是纯数字。")
            return
        ahash = self.ent_api_hash.get().strip()
        if not ahash:
            messagebox.showerror("格式错误", "API Hash 不能为空。")
            return
        self.cfg["api_id"] = aid
        self.cfg["api_hash"] = ahash
        self._save_config()
        self.log("API 配置已保存到 data/config.json。")
        messagebox.showinfo("已保存", "API ID 和 API Hash 已保存。")

    # ==================== 界面辅助：状态、日志、分隔条、滚轮 ====================
    def _set_status(self, pct, text):
        p = max(0.0, min(1.0, float(pct)))
        self.progress.set(p)
        self.lbl_status.configure(text=f"{p * 100:.1f}% | {text}")

    def log(self, msg):
        ts = datetime.datetime.now().strftime("%H:%M:%S")
        line = f"[{ts}] {msg}\n"
        self.txt_log.configure(state="normal")
        self.txt_log.insert("end", line)
        # 控制日志最大行数避免长期运行占内存
        if int(self.txt_log.index("end-1c").split(".")[0]) > 1500:
            self.txt_log.delete("1.0", "200.0")
        self.txt_log.see("end")
        self.txt_log.configure(state="disabled")

    def _toggle_log_box(self):
        if self.log_expanded:
            self.log_frame.pack_forget()
            self.btn_log_toggle.configure(text="展开日志")
            self.log_expanded = False
        else:
            self.log_frame.pack(fill="x", padx=6, pady=(0, 6))
            self.btn_log_toggle.configure(text="收起日志")
            self.log_expanded = True

    def _update_cache_label(self):
        sz = fmt_size(dir_size_bytes(CACHE_DIR))
        self.lbl_cache_size.configure(text=f"缓存: {sz}")

    def _update_issue_btn(self):
        n = len(self.last_issues)
        self.btn_issue_report.configure(
            text=f"问题报告({n})",
            fg_color="#F59E0B" if n > 0 else "#E2E8F0",
            hover_color="#D97706" if n > 0 else "#CBD5E1",
            text_color="#FFFFFF" if n > 0 else "#334155",
        )

    def _clear_cache_clicked(self):
        if self.collecting:
            messagebox.showwarning("正在采集中", "请先停止当前采集任务，再清理缓存。")
            return
        sz = fmt_size(dir_size_bytes(CACHE_DIR))
        if not messagebox.askyesno("清理 cache 缓存", f"确定清空 cache/ 缓存文件夹吗？（当前占用 {sz}）\n\n仅删除群头像、成员头像、聊天缩略图及上次采集记录。\ndata/ 里的账号、登录凭证和 5 条代理绝对不会被影响。"):
            return
        for sub in (GRP_THUMB_DIR, USER_AVATAR_DIR, MEDIA_DIR, RECORDS_DIR):
            shutil.rmtree(sub, ignore_errors=True)
            os.makedirs(sub, exist_ok=True)
        self.collected_messages = []
        self.collected_members = []
        self.group_cursors = {}
        self.last_issues = []
        self._refresh_filtered_messages(reset_page=True)
        self._render_members_tree()
        self._update_cache_label()
        self._update_issue_btn()
        if self.current_nav == "settings":
            self._refresh_settings_page()
        self.log(f"已清空 cache/ 缓存（释放约 {sz}），账号与代理完整保留。")

    def _restore_sashes(self):
        prefs = self.cfg.get("ui_prefs", {})
        try:
            self.root.update_idletasks()
            sx = prefs.get("side_sash_x")
            side_x = sx if (isinstance(sx, int) and 56 <= sx <= 220) else 78
            self.outer_paned.sash_place(0, side_x, 0)

            afw = prefs.get("acc_full_w")
            if isinstance(afw, int) and 210 <= afw <= 480:
                self.acc_full_w = afw

            ax = prefs.get("acc_sash_x")
            acc_x = ax if (isinstance(ax, int) and 58 <= ax <= 480) else int(self.acc_full_w)
            self.h_paned.sash_place(0, acc_x, 0)

            gx = prefs.get("grp_sash_x")
            grp_w = gx if (isinstance(gx, int) and 210 <= gx <= 560) else 275
            self.h_paned.sash_place(1, acc_x + 7 + grp_w, 0)

            if acc_x < 110 and self.acc_state == "full":
                self._set_acc_mode("half", adjust_sash=False)

            gy = prefs.get("queue_sash_y")
            if isinstance(gy, int) and 62 <= gy <= 460:
                self.v_paned.sash_place(0, 0, gy)
        except Exception:
            pass

    def _schedule_save_sashes(self, _event=None):
        if self._sash_save_job is not None:
            try:
                self.root.after_cancel(self._sash_save_job)
            except Exception:
                pass
        self._sash_save_job = self.root.after(400, self._save_sashes_now)

    def _save_sashes_now(self):
        self._sash_save_job = None
        prefs = self.cfg.setdefault("ui_prefs", {})
        try:
            prefs["side_sash_x"] = int(self.outer_paned.sash_coord(0)[0])
            ax = int(self.h_paned.sash_coord(0)[0])
            s1 = int(self.h_paned.sash_coord(1)[0])
            prefs["acc_sash_x"] = ax
            prefs["acc_full_w"] = int(self.acc_full_w)
            prefs["grp_sash_x"] = max(210, s1 - ax - 7)
            prefs["queue_sash_y"] = int(self.v_paned.sash_coord(0)[1])
            self._save_config()
        except Exception:
            pass

    def _is_descendant(self, widget, ancestor):
        w = widget
        while w is not None:
            if w is ancestor:
                return True
            w = getattr(w, "master", None)
        return False

    def _scroll_canvas_px(self, canvas, event):
        try:
            sr = canvas.cget("scrollregion")
            if sr:
                parts = [float(x) for x in str(sr).split()]
                if len(parts) == 4:
                    y0, y1 = parts[1], parts[3]
                else:
                    return
            else:
                bb = canvas.bbox("all")
                if not bb:
                    return
                y0, y1 = bb[1], bb[3]
            total_h = y1 - y0
            vis_h = max(1, canvas.winfo_height())
            if total_h <= vis_h:
                return
            cur_px = canvas.yview()[0] * total_h
            step = int(-event.delta / 120) * 68 if abs(event.delta) >= 120 else (-48 if event.delta > 0 else 48)
            new_px = max(0.0, min(total_h - vis_h, cur_px + step))
            canvas.yview_moveto(new_px / total_h)
        except Exception:
            pass

    def _global_mousewheel(self, event):
        try:
            w = self.root.winfo_containing(event.x_root, event.y_root)
        except Exception:
            return None
        if w is None:
            return None
        cur = w
        while cur is not None:
            if isinstance(cur, (ttk.Treeview, tk.Text)):
                return None
            cur = getattr(cur, "master", None)
        for container in (self.grp_scroll, self.acc_scroll, self.queue_scroll):
            cvs = getattr(container, "_parent_canvas", None)
            pframe = getattr(container, "_parent_frame", container)
            if cvs is not None and (w is cvs or self._is_descendant(w, pframe) or self._is_descendant(w, container)):
                self._scroll_canvas_px(cvs, event)
                return "break"
        if w is self.preview_canvas or self._is_descendant(w, self.preview_canvas):
            self._scroll_canvas_px(self.preview_canvas, event)
            return "break"
        return None

    # ==================== 高密度极简账号列表（零闪烁） ====================
    def _is_account_online(self, aid):
        c = self.clients.get(aid)
        return bool(c and c.is_connected())

    def _get_proxy_by_id(self, pid):
        for p in self.cfg.get("proxies", []):
            if str(p.get("id")) == str(pid):
                return p
        return None

    def _update_side_stats(self):
        total_p = len(self.cfg.get("proxies", []))
        online_c = sum(1 for aid in self.clients if self._is_account_online(aid))
        self.lbl_side_stats.configure(text=f"代:{total_p}\n在:{online_c}")
        self.lbl_acc_title.configure(text=f"账号列表 ({len(self.cfg.get('accounts', []))})")

    def _set_acc_mode(self, mode, adjust_sash=True):
        if mode == "half":
            grp_w = 275
            if adjust_sash:
                try:
                    cur0 = int(self.h_paned.sash_coord(0)[0])
                    cur1 = int(self.h_paned.sash_coord(1)[0])
                    if cur0 >= 120:
                        self.acc_full_w = cur0
                    grp_w = max(210, cur1 - cur0 - 7)
                except Exception:
                    pass
            self.acc_state = "half"
            self.acc_head.grid_remove()
            self.acc_btn_bar.grid_remove()
            self.btn_acc_toggle.configure(text=">>")
            self._render_account_cards()
            if adjust_sash:
                def _apply_half():
                    try:
                        self.root.update_idletasks()
                        self.h_paned.sash_place(0, 62, 0)
                        self.h_paned.sash_place(1, 62 + 7 + grp_w, 0)
                        self._schedule_save_sashes()
                    except Exception:
                        pass
                self.root.after(20, _apply_half)
        else:
            grp_w = 275
            if adjust_sash:
                try:
                    cur0 = int(self.h_paned.sash_coord(0)[0])
                    cur1 = int(self.h_paned.sash_coord(1)[0])
                    grp_w = max(210, cur1 - cur0 - 7)
                except Exception:
                    pass
            target_w = max(220, min(480, int(self.acc_full_w or 255)))
            self.acc_state = "full"
            self.acc_head.grid()
            self.acc_btn_bar.grid()
            self.btn_acc_toggle.configure(text="<<")
            self._render_account_cards()
            if adjust_sash:
                def _apply_full():
                    try:
                        self.root.update_idletasks()
                        self.h_paned.sash_place(0, target_w, 0)
                        self.h_paned.sash_place(1, target_w + 7 + grp_w, 0)
                        self._schedule_save_sashes()
                    except Exception:
                        pass
                self.root.after(20, _apply_full)

    def _toggle_acc_panel(self):
        if self.current_nav != "collect":
            self._switch_nav("collect")
        self._set_acc_mode("full" if self.acc_state == "half" else "half", adjust_sash=True)

    def _on_h_sash_release(self, _event=None):
        try:
            acc_w = int(self.h_paned.sash_coord(0)[0])
            if self.acc_state == "full" and acc_w < 110:
                self._set_acc_mode("half", adjust_sash=False)
            elif self.acc_state == "half" and acc_w >= 130:
                self.acc_full_w = acc_w
                self._set_acc_mode("full", adjust_sash=False)
            elif self.acc_state == "full" and acc_w >= 130:
                self.acc_full_w = acc_w
        except Exception:
            pass
        self._schedule_save_sashes()

    def _render_account_cards(self):
        for w in self.acc_scroll.winfo_children():
            w.destroy()
        self._acc_img_refs = []
        self._acc_card_widgets = {}
        half = (self.acc_state == "half")
        accounts = self.cfg.get("accounts", [])
        if not accounts:
            if not half:
                tk.Label(self.acc_scroll, text="点击「+登录」添加账号", bg=COL_ACC_BG, fg="#64748B", font=("Microsoft YaHei UI", 10)).pack(pady=18)
            self._update_side_stats()
            return

        for a in accounts:
            aid = a["id"]
            online = self._is_account_online(aid)
            selected = (aid == self.current_account_id)
            bg = COL_ACC_SEL if selected else COL_ACC_ROW
            bcol = COL_ACC_BORDER if selected else "#DDE6F0"

            av_size = 38 if half else 32
            av_path = a.get("avatar_thumb", "")
            if av_path and os.path.exists(av_path):
                try:
                    pil_av = make_circle_rgba_from_path(av_path, size=av_size, grayscale=(not online))
                except Exception:
                    pil_av = make_initial_circle_rgba(a.get("name") or a.get("phone"), size=av_size, online=online)
            else:
                pil_av = make_initial_circle_rgba(a.get("name") or a.get("phone"), size=av_size, online=online)
            if online:
                pil_av = add_online_dot(pil_av)

            photo = ImageTk.PhotoImage(pil_av)
            self._acc_img_refs.append(photo)

            row = tk.Frame(self.acc_scroll, bg=bg, highlightbackground=bcol, highlightthickness=1, height=48)
            row.pack(fill="x", padx=2, pady=2)
            row.pack_propagate(False)
            self._acc_card_widgets[aid] = row

            def _bind_click(w, _aid=aid):
                w.bind("<Button-1>", lambda e, x=_aid: self._select_account(x))
                w.bind("<Double-Button-1>", lambda e, x=_aid: (self._select_account(x), self._connect_selected_account()))

            if half:
                lbl_img = tk.Label(row, image=photo, bg=bg, cursor="hand2")
                lbl_img.pack(expand=True)
                _bind_click(row)
                _bind_click(lbl_img)
            else:
                accent = tk.Frame(row, bg="#2AABEE" if selected else bg, width=4)
                accent.pack(side="left", fill="y")
                accent.tag_accent = True

                lbl_img = tk.Label(row, image=photo, bg=bg, cursor="hand2")
                lbl_img.pack(side="left", padx=(5, 6))

                txt_box = tk.Frame(row, bg=bg, cursor="hand2")
                txt_box.pack(side="left", fill="both", expand=True, padx=(0, 5), pady=3)

                l_top = tk.Frame(txt_box, bg=bg)
                l_top.pack(fill="x")
                px = self._get_proxy_by_id(a.get("proxy_id"))
                tag = short_proxy_tag(px.get("name", "")) if px else "直连"
                l_tag = tk.Label(
                    l_top, text=tag, bg=bg, fg="#059669" if online else "#94A3B8",
                    font=("Microsoft YaHei UI", 10), anchor="e", cursor="hand2",
                )
                l_tag.pack(side="right", padx=(4, 0))

                nm = (a.get("name") or a.get("phone") or "").strip()
                l_name = tk.Label(
                    l_top, text=nm, bg=bg, fg="#0B5CAD" if online else "#334155",
                    font=("Microsoft YaHei UI", 11, "bold"), anchor="w", cursor="hand2",
                )
                l_name.pack(side="left", fill="x", expand=True)

                ph = str(a.get("phone") or "")
                un = str(a.get("username") or "").lstrip("@")
                sub = f"{ph} @{un}" if un else ph
                l_sub = tk.Label(
                    txt_box, text=sub, bg=bg, fg="#64748B",
                    font=("Microsoft YaHei UI", 10), anchor="w", cursor="hand2",
                )
                l_sub.pack(fill="x")

                for w in (row, accent, lbl_img, txt_box, l_top, l_name, l_tag, l_sub):
                    _bind_click(w)

        self._update_side_stats()

    def _set_card_bg(self, card, bg, bcol, selected):
        card.configure(bg=bg, highlightbackground=bcol)
        stack = list(card.winfo_children())
        while stack:
            ch = stack.pop()
            if getattr(ch, "tag_accent", False):
                ch.configure(bg="#2AABEE" if selected else bg)
            else:
                try:
                    ch.configure(bg=bg)
                except Exception:
                    pass
            stack.extend(ch.winfo_children())

    def _select_account(self, aid):
        if aid == self.current_account_id:
            return
        old_id = self.current_account_id
        self.current_account_id = aid
        if old_id in self._acc_card_widgets and self._acc_card_widgets[old_id].winfo_exists():
            self._set_card_bg(self._acc_card_widgets[old_id], COL_ACC_ROW, "#DDE6F0", False)
        if aid in self._acc_card_widgets and self._acc_card_widgets[aid].winfo_exists():
            self._set_card_bg(self._acc_card_widgets[aid], COL_ACC_SEL, COL_ACC_BORDER, True)
        else:
            self._render_account_cards()
        old_g = self.dialogs_cache.get(old_id, []) if old_id else []
        new_g = self.dialogs_cache.get(aid, [])
        if old_g or new_g:
            self._render_group_checkboxes()

    # ==================== 账号登录 / 连接 / 断开 / 删除 ====================
    def _pick_auto_proxy(self):
        bound_cnt = {}
        for a in self.cfg.get("accounts", []):
            pid = str(a.get("proxy_id") or "")
            if pid:
                bound_cnt[pid] = bound_cnt.get(pid, 0) + 1
        for p in self.cfg.get("proxies", []):
            if p.get("enabled", True) and p.get("in_pool", True):
                if bound_cnt.get(str(p.get("id")), 0) < int(p.get("max_accounts", 5)):
                    return p
        return None

    def _open_login_dialog(self):
        api_id = int(self.cfg.get("api_id") or 0)
        api_hash = str(self.cfg.get("api_hash") or "").strip()
        if not api_id or not api_hash:
            messagebox.showwarning("缺少 API", "请先在左侧「设置」里填写并保存 API ID 和 API Hash。")
            return

        dlg = ctk.CTkToplevel(self.root)
        dlg.title("登录 Telegram 账号")
        dlg.geometry("420x320")
        dlg.grab_set()

        tk.Label(dlg, text="选择代理（建议静态家宽）:", font=("Microsoft YaHei UI", 10)).pack(anchor="w", padx=20, pady=(14, 2))
        px_opts = ["自动分配代理池", "直连(不使用代理)"] + [f"{p['id']}|{p.get('name','代理')} ({p.get('ip')})" for p in self.cfg.get("proxies", [])]
        var_px = tk.StringVar(value=px_opts[0])
        ctk.CTkOptionMenu(dlg, variable=var_px, values=px_opts, width=360).pack(padx=20, pady=(0, 8))

        tk.Label(dlg, text="手机号（含国家区号，如 +17692690725）:", font=("Microsoft YaHei UI", 10)).pack(anchor="w", padx=20, pady=(4, 2))
        ent_phone = ctk.CTkEntry(dlg, width=360, height=30)
        ent_phone.pack(padx=20, pady=(0, 8))

        tk.Label(dlg, text="验证码（收到后填写）:", font=("Microsoft YaHei UI", 10)).pack(anchor="w", padx=20, pady=(4, 2))
        ent_code = ctk.CTkEntry(dlg, width=360, height=30)
        ent_code.pack(padx=20, pady=(0, 8))

        tk.Label(dlg, text="两步验证密码（无则留空）:", font=("Microsoft YaHei UI", 10)).pack(anchor="w", padx=20, pady=(4, 2))
        ent_pwd = ctk.CTkEntry(dlg, width=360, height=30, show="*")
        ent_pwd.pack(padx=20, pady=(0, 8))

        lbl_dlg = tk.Label(dlg, text="", fg="#0369A1", font=("Microsoft YaHei UI", 9))
        lbl_dlg.pack(pady=2)
        state = {"client": None, "phone": "", "proxy_id": ""}

        def _resolve_chosen_px():
            sel = var_px.get()
            if sel == "自动分配代理池":
                return self._pick_auto_proxy()
            if sel == "直连(不使用代理)":
                return None
            pid = sel.split("|", 1)[0]
            return self._get_proxy_by_id(pid)

        def _send_code():
            ph = ent_phone.get().strip()
            if not ph:
                lbl_dlg.configure(text="请输入手机号", fg="#DC2626")
                return
            px = _resolve_chosen_px()
            state["phone"] = ph
            state["proxy_id"] = str(px["id"]) if px else ""
            stem = os.path.join(SESSIONS_DIR, phone_digits(ph))
            lbl_dlg.configure(text="正在连接并发送验证码…", fg="#0369A1")

            async def _go():
                try:
                    c = TelegramClient(stem, api_id, api_hash, proxy=build_telethon_proxy(px), entity_cache_limit=2000)
                    await asyncio.wait_for(c.connect(), timeout=20)
                    state["client"] = c
                    if await c.is_user_authorized():
                        me = await c.get_me()
                        await self._finish_login(c, me, ph, state["proxy_id"], dlg)
                        return
                    await asyncio.wait_for(c.send_code_request(ph), timeout=20)
                    self.ui(lbl_dlg.configure, text="验证码已发送，请填写后点「确认登录」", fg="#059669")
                except Exception as e:
                    self.ui(lbl_dlg.configure, text=f"发送失败: {type(e).__name__}: {str(e)[:40]}", fg="#DC2626")

            self.run_coro(_go())

        def _do_sign_in():
            c = state["client"]
            if not c:
                lbl_dlg.configure(text="请先点「发送验证码」", fg="#DC2626")
                return
            code = ent_code.get().strip()
            pwd = ent_pwd.get().strip()
            lbl_dlg.configure(text="正在验证登录…", fg="#0369A1")

            async def _go():
                try:
                    try:
                        await asyncio.wait_for(c.sign_in(state["phone"], code), timeout=20)
                    except SessionPasswordNeededError:
                        if not pwd:
                            self.ui(lbl_dlg.configure, text="该号开启了两步验证，请输入密码后再点登录", fg="#B45309")
                            return
                        await asyncio.wait_for(c.sign_in(password=pwd), timeout=20)
                    me = await c.get_me()
                    await self._finish_login(c, me, state["phone"], state["proxy_id"], dlg)
                except Exception as e:
                    self.ui(lbl_dlg.configure, text=f"登录失败: {type(e).__name__}: {str(e)[:40]}", fg="#DC2626")

            self.run_coro(_go())

        btn_row = tk.Frame(dlg)
        btn_row.pack(pady=8)
        ctk.CTkButton(btn_row, text="发送验证码", width=120, fg_color="#2AABEE", command=_send_code).pack(side="left", padx=8)
        ctk.CTkButton(btn_row, text="确认登录", width=120, fg_color="#10B981", command=_do_sign_in).pack(side="left", padx=8)

    async def _finish_login(self, client, me, phone, proxy_id, dlg):
        aid = str(me.id)
        name = f"{me.first_name or ''} {me.last_name or ''}".strip() or phone
        av_path = os.path.join(ACC_AVATAR_DIR, f"acc_{aid}.jpg")
        try:
            buf = io.BytesIO()
            await asyncio.wait_for(client.download_profile_photo(me, file=buf, download_big=False), timeout=15)
            if buf.getvalue():
                make_tiny_avatar_from_bytes(buf.getvalue(), av_path, AVATAR_SIZE)
            else:
                av_path = ""
        except Exception:
            av_path = ""

        stem = os.path.join(SESSIONS_DIR, phone_digits(phone))
        rec = {
            "id": aid,
            "phone": phone,
            "name": name,
            "username": me.username or "",
            "avatar_thumb": av_path,
            "proxy_id": proxy_id,
            "session": stem,
        }
        accounts = [a for a in self.cfg.get("accounts", []) if str(a.get("id")) != aid]
        accounts.append(rec)
        self.cfg["accounts"] = accounts
        self._save_config()

        self.clients[aid] = client
        self.current_account_id = aid
        self.ui(dlg.destroy)
        self.ui(self._render_account_cards)
        self.ui(self.log, f"登录成功：{name} ({phone})")
        await self._async_load_dialogs(aid, client)

    def _connect_selected_account(self):
        aid = self.current_account_id
        if not aid:
            messagebox.showinfo("提示", "请先点击左侧账号列表里的一个账号。")
            return
        acc = next((a for a in self.cfg.get("accounts", []) if a["id"] == aid), None)
        if not acc:
            return
        if self._is_account_online(aid):
            self.log(f"{acc.get('phone')} 已在线，正在刷新群列表…")
            self.run_coro(self._async_load_dialogs(aid, self.clients[aid]))
            return

        api_id = int(self.cfg.get("api_id") or 0)
        api_hash = str(self.cfg.get("api_hash") or "").strip()
        if not api_id or not api_hash:
            messagebox.showwarning("缺少 API", "请先在「设置」里填写 API ID 与 API Hash。")
            return
        px = self._get_proxy_by_id(acc.get("proxy_id"))
        stem = resolve_session_stem(acc)
        self.log(f"正在连接 {acc.get('phone')}（代理：{px.get('name') if px else '直连'}）…")

        async def _go():
            try:
                c = TelegramClient(stem, api_id, api_hash, proxy=build_telethon_proxy(px), entity_cache_limit=2000)
                await asyncio.wait_for(c.connect(), timeout=22)
                if not await asyncio.wait_for(c.is_user_authorized(), timeout=15):
                    await c.disconnect()
                    self.ui(self.log, f"会话已失效，请重新「+登录」：{acc.get('phone')}")
                    return
                me = await asyncio.wait_for(c.get_me(), timeout=15)
                acc["name"] = f"{me.first_name or ''} {me.last_name or ''}".strip() or acc.get("name") or acc.get("phone")
                acc["username"] = me.username or ""
                if not acc.get("avatar_thumb") or not os.path.exists(acc.get("avatar_thumb", "")):
                    av_p = os.path.join(ACC_AVATAR_DIR, f"acc_{aid}.jpg")
                    try:
                        buf = io.BytesIO()
                        await asyncio.wait_for(c.download_profile_photo(me, file=buf, download_big=False), timeout=12)
                        if buf.getvalue():
                            acc["avatar_thumb"] = make_tiny_avatar_from_bytes(buf.getvalue(), av_p, AVATAR_SIZE)
                    except Exception:
                        pass
                self._save_config()
                self.clients[aid] = c
                self.ui(self._render_account_cards)
                self.ui(self.log, f"已连接：{acc['name']} ({acc.get('phone')})")
                await self._async_load_dialogs(aid, c)
            except Exception as e:
                self.ui(self.log, f"连接失败：{type(e).__name__}: {str(e)[:80]}")

        self.run_coro(_go())

    def _disconnect_selected_account(self):
        aid = self.current_account_id
        c = self.clients.pop(aid, None) if aid else None
        if not c:
            return

        async def _go():
            try:
                await c.disconnect()
            except Exception:
                pass
            self.ui(self._render_account_cards)
            self.ui(self.log, "账号已断开连接。")

        self.run_coro(_go())

    def _delete_selected_account(self):
        aid = self.current_account_id
        if not aid:
            return
        acc = next((a for a in self.cfg.get("accounts", []) if a["id"] == aid), None)
        if not acc:
            return
        if not messagebox.askyesno("确认删除", f"确定从软件移除账号 {acc.get('phone')} 吗？（不会删除 Telegram 账号本身）"):
            return
        c = self.clients.pop(aid, None)
        if c:
            self.run_coro(c.disconnect())
        self.dialogs_cache.pop(aid, None)
        self.cfg["accounts"] = [a for a in self.cfg.get("accounts", []) if a["id"] != aid]
        self._save_config()
        self.current_account_id = None
        self._render_account_cards()
        self._render_group_checkboxes()
        self._refresh_queue_panel()
        self.log(f"已移除账号：{acc.get('phone')}")

    # ==================== 群列表与队列（仅点方框勾选） ====================
    def _reload_dialogs_clicked(self):
        aid = self.current_account_id
        if not aid or not self._is_account_online(aid):
            messagebox.showinfo("未连接", "请先选中并连接一个账号。")
            return
        self.run_coro(self._async_load_dialogs(aid, self.clients[aid]))

    async def _async_load_dialogs(self, aid, client):
        self.ui(self.log, "正在加载群组/频道列表…")
        items = []
        try:
            async for d in client.iter_dialogs():
                ent = d.entity
                if not isinstance(ent, (Channel, Chat)):
                    continue
                is_ch = isinstance(ent, Channel) and not getattr(ent, "megagroup", False)
                uname = getattr(ent, "username", "") or ""
                link = f"https://t.me/{uname}" if uname else ""
                gid = str(d.id)
                items.append({
                    "id": gid,
                    "title": d.name or gid,
                    "kind": "频道" if is_ch else "群",
                    "username": uname,
                    "link": link,
                    "entity": ent,
                })
        except Exception as e:
            self.ui(self.log, f"加载群列表失败：{type(e).__name__}: {e}")
            return
        self.dialogs_cache[aid] = items
        self.ui(self._render_group_checkboxes)
        self.ui(self.log, f"已加载 {len(items)} 个群组/频道。")

    def _render_group_checkboxes(self):
        for w in self.grp_scroll.winfo_children():
            w.destroy()
        if not self.current_account_id:
            return
        kw = self.ent_group_filter.get().strip().lower()
        norm_kw = normalize_tg_link(kw).lower() if kw else ""
        for item in self.dialogs_cache.get(self.current_account_id, []):
            title_l = item["title"].lower()
            link_l = item["link"].lower()
            if kw and (kw not in title_l) and (kw not in link_l) and (norm_kw not in link_l):
                continue
            gid = item["id"]
            if gid not in self.group_vars:
                self.group_vars[gid] = tk.BooleanVar(value=False)
            checked = self.group_vars[gid].get()
            row_bg = "#E6F4FC" if checked else COL_GRP_BG
            row = ctk.CTkFrame(self.grp_scroll, fg_color=row_bg, corner_radius=5)
            row.pack(fill="x", padx=2, pady=1)

            # 仅点击小方框才会勾选/取消；点文字不触发勾选
            cb = ctk.CTkCheckBox(
                row, text="", width=22, variable=self.group_vars[gid],
                checkbox_width=17, checkbox_height=17,
                command=lambda r=row, v=self.group_vars[gid]: (
                    r.configure(fg_color="#E6F4FC" if v.get() else COL_GRP_BG),
                    self._refresh_queue_panel(),
                ),
            )
            cb.pack(side="left", padx=(5, 2), pady=4)

            txt = f"[{item['kind']}] {item['title']}"
            lbl = ctk.CTkLabel(
                row, text=txt,
                font=("Microsoft YaHei UI", 12), text_color="#0F172A", anchor="w",
            )
            lbl.pack(side="left", fill="x", expand=True, padx=(0, 4), pady=4)

    def _batch_toggle_groups(self, flag):
        if not self.current_account_id:
            return
        kw = self.ent_group_filter.get().strip().lower()
        for item in self.dialogs_cache.get(self.current_account_id, []):
            if kw and kw not in item["title"].lower():
                continue
            gid = item["id"]
            if gid not in self.group_vars:
                self.group_vars[gid] = tk.BooleanVar(value=flag)
            else:
                self.group_vars[gid].set(flag)
        self._render_group_checkboxes()
        self._refresh_queue_panel()

    def _get_checked_items(self):
        if not self.current_account_id:
            return []
        out = []
        for item in self.dialogs_cache.get(self.current_account_id, []):
            v = self.group_vars.get(item["id"])
            if v and v.get():
                out.append(item)
        return out

    def _refresh_queue_panel(self):
        for w in self.queue_scroll.winfo_children():
            w.destroy()
        items = self._get_checked_items()
        self.lbl_queue_title.configure(text=f"待采集队列 ({len(items)})")
        if not items:
            tk.Label(self.queue_scroll, text="请在左侧群组列表勾选目标方框", bg=COL_QUEUE_BG, fg="#94A3B8", font=("Microsoft YaHei UI", 9)).pack(pady=10)
            return
        for item in items:
            gid = item["id"]
            custom = self.group_custom_rules.get(gid)
            tag = "已单独设置" if custom else "同步默认"
            cur_id = self.group_cursors.get(gid, {}).get("last_max_id")
            if cur_id:
                tag += f" · 上次至#{cur_id}"
            row = tk.Frame(self.queue_scroll, bg="#FFFFFF", highlightbackground="#E2E8F0", highlightthickness=1)
            row.pack(fill="x", padx=3, pady=1)
            tk.Label(row, text=f"[{item['kind']}] {item['title']}", bg="#FFFFFF", fg="#0F172A", font=("Microsoft YaHei UI", 11, "bold"), anchor="w").pack(side="left", padx=6, pady=4)
            tk.Label(row, text=tag, bg="#FFFFFF", fg="#0369A1" if custom else "#64748B", font=("Microsoft YaHei UI", 10)).pack(side="left", padx=6)
            ctk.CTkButton(
                row, text="单独设置", width=72, height=24, corner_radius=4,
                fg_color="#E2E8F0", hover_color="#CBD5E1", text_color="#0F172A",
                font=("Microsoft YaHei UI", 10), command=lambda it=item: self._open_group_rule_dialog(it),
            ).pack(side="right", padx=6, pady=3)

    def _open_group_rule_dialog(self, item):
        gid = item["id"]
        cur = dict(self.group_custom_rules.get(gid) or self._read_global_rule())
        dlg = ctk.CTkToplevel(self.root)
        dlg.title(f"单独设置：{item['title'][:20]}")
        dlg.geometry("390x370")
        dlg.grab_set()

        v_mode = tk.StringVar(value=cur["mode"])
        v_cnt = tk.StringVar(value=str(cur["limit_count"]))
        v_ds = tk.StringVar(value=cur["date_start_str"])
        v_de = tk.StringVar(value=cur["date_end_str"])
        v_dedup = tk.BooleanVar(value=cur["dedup"])
        v_only_new = tk.BooleanVar(value=cur["only_new"])
        v_admin = tk.BooleanVar(value=cur["excl_admin_bot"])
        v_sys = tk.BooleanVar(value=cur["excl_service"])
        v_bio = tk.BooleanVar(value=cur["dl_bio"])
        v_av = tk.BooleanVar(value=cur["dl_avatar"])
        v_md = tk.BooleanVar(value=cur["dl_media"])

        f1 = tk.Frame(dlg)
        f1.pack(fill="x", padx=16, pady=(12, 6))
        ctk.CTkRadioButton(f1, text="按数量", variable=v_mode, value="count", width=70).pack(side="left")
        ctk.CTkEntry(f1, textvariable=v_cnt, width=70, height=24).pack(side="left", padx=(0, 12))
        ctk.CTkRadioButton(f1, text="按日期", variable=v_mode, value="date", width=70).pack(side="left")
        ctk.CTkRadioButton(f1, text="全部", variable=v_mode, value="all", width=60).pack(side="left")

        f2 = tk.Frame(dlg)
        f2.pack(fill="x", padx=16, pady=4)
        ctk.CTkEntry(f2, textvariable=v_ds, width=100, height=24).pack(side="left")
        tk.Label(f2, text=" 至 ").pack(side="left")
        ctk.CTkEntry(f2, textvariable=v_de, width=100, height=24).pack(side="left")

        f3 = tk.Frame(dlg)
        f3.pack(fill="x", padx=16, pady=8)
        for t, v in (
            ("去重(每人最新)", v_dedup), ("只补新消息(按游标)", v_only_new),
            ("排除管理/机器人", v_admin), ("排除系统消息", v_sys),
            ("抓个人简介", v_bio), ("抓用户头像", v_av), ("抓图片缩略图", v_md),
        ):
            ctk.CTkCheckBox(f3, text=t, variable=v, checkbox_width=16, checkbox_height=16).pack(anchor="w", pady=2)

        def _save():
            self.group_custom_rules[gid] = self._build_rule_dict(
                v_mode.get(), v_cnt.get(), v_ds.get(), v_de.get(),
                v_admin.get(), v_sys.get(), v_dedup.get(), v_only_new.get(),
                v_bio.get(), v_av.get(), v_md.get(),
            )
            dlg.destroy()
            self._refresh_queue_panel()

        def _reset():
            self.group_custom_rules.pop(gid, None)
            dlg.destroy()
            self._refresh_queue_panel()

        fb = tk.Frame(dlg)
        fb.pack(pady=10)
        ctk.CTkButton(fb, text="保存本群设置", width=110, fg_color="#2AABEE", command=_save).pack(side="left", padx=6)
        ctk.CTkButton(fb, text="恢复同步默认", width=110, fg_color="#64748B", command=_reset).pack(side="left", padx=6)

    # ==================== 采集核心：AK-47 极速边读边采 ====================
    def _build_rule_dict(self, mode, cnt_str, ds_str, de_str, admin, sysmsg, dedup, only_new, bio, avatar, media):
        try:
            limit_cnt = max(1, int(str(cnt_str).strip()))
        except Exception:
            limit_cnt = 10000
        local_tz = datetime.datetime.now().astimezone().tzinfo
        try:
            sd = datetime.datetime.strptime(ds_str.strip(), "%Y-%m-%d").replace(tzinfo=local_tz).astimezone(datetime.timezone.utc)
        except Exception:
            sd = (datetime.datetime.now(datetime.timezone.utc) - datetime.timedelta(days=30))
        try:
            ed = (datetime.datetime.strptime(de_str.strip(), "%Y-%m-%d") + datetime.timedelta(days=1)).replace(tzinfo=local_tz).astimezone(datetime.timezone.utc)
        except Exception:
            ed = datetime.datetime.now(datetime.timezone.utc) + datetime.timedelta(days=1)
        return {
            "mode": mode,
            "limit_count": limit_cnt,
            "date_start_str": ds_str.strip(),
            "date_end_str": de_str.strip(),
            "start_dt_utc": sd,
            "end_dt_excl_utc": ed,
            "excl_admin_bot": bool(admin),
            "excl_service": bool(sysmsg),
            "dedup": bool(dedup),
            "only_new": bool(only_new),
            "dl_bio": bool(bio),
            "dl_avatar": bool(avatar),
            "dl_media": bool(media),
        }

    def _read_global_rule(self):
        return self._build_rule_dict(
            self.mode_var.get(), self.var_count.get(), self.var_date_start.get(), self.var_date_end.get(),
            self.var_excl_admin_bot.get(), self.var_excl_service.get(), self.var_dedup.get(),
            self.var_only_new.get(), self.var_dl_bio.get(), self.var_dl_avatar.get(), self.var_dl_media.get(),
        )

    def _start_collect(self):
        if self.collecting:
            return
        aid = self.current_account_id
        if not aid or not self._is_account_online(aid):
            messagebox.showwarning("未连接", "请先选中并连接一个账号。")
            return
        items = self._get_checked_items()
        if not items:
            messagebox.showwarning("未选群组", "请在左侧群组列表里勾选至少一个群的方框。")
            return
        try:
            d_min = max(0.0, float(self.var_dmin.get().strip()))
            d_max = max(d_min, float(self.var_dmax.get().strip()))
        except Exception:
            d_min, d_max = 0.1, 0.8

        g_rule = self._read_global_rule()
        tasks = [(it, dict(self.group_custom_rules.get(it["id"]) or g_rule)) for it in items]

        self.collecting = True
        self.stop_event.clear()
        self.last_issues = []
        self._update_issue_btn()
        self.btn_start.configure(state="disabled")
        self.btn_stop.configure(state="normal")
        self._set_status(0.0, f"启动采集：共 {len(tasks)} 个群…")

        self.run_coro(self._async_collect_multi(self.clients[aid], tasks, d_min, d_max))

    def _stop_collect(self):
        if not self.collecting:
            return
        self.stop_event.set()
        self.log("已发送停止指令，正在安全收尾并保存已采数据…")
        self._set_status(self.progress.get(), "正在安全收尾并保存…")

    async def _sleep_cancelable(self, seconds, countdown_label=None):
        """可中断睡眠；如传入 countdown_label，每秒在状态栏显示真实倒计时。"""
        rem = max(0.0, float(seconds))
        last_sec_shown = -1
        while rem > 0 and not self.stop_event.is_set():
            if countdown_label is not None:
                cur_s = int(math.ceil(rem))
                if cur_s != last_sec_shown:
                    last_sec_shown = cur_s
                    self.ui(self._set_status, self.progress.get(), f"{countdown_label}：剩余 {cur_s}s")
            step = min(0.15, rem)
            await asyncio.sleep(step)
            rem -= step
        return not self.stop_event.is_set()

    def _record_issue(self, group_title, target, step, err_text, action_taken):
        entry = {
            "time": datetime.datetime.now().strftime("%H:%M:%S"),
            "group": group_title,
            "target": target,
            "step": step,
            "error": err_text,
            "action": action_taken,
        }
        self.last_issues.append(entry)
        self.ui(self._update_issue_btn)
        self.ui(self.log, f"[问题提示] {group_title} | {step} | {target} -> {err_text}（处理：{action_taken}）")

    def _show_issue_report(self):
        dlg = ctk.CTkToplevel(self.root)
        dlg.title(f"采集问题汇总报告（共 {len(self.last_issues)} 项）")
        dlg.geometry("760x420")
        dlg.grab_set()
        txt = tk.Text(dlg, font=("Microsoft YaHei UI", 10), wrap="word", bg="#F8FAFC")
        vsb = ttk.Scrollbar(dlg, orient="vertical", command=txt.yview)
        txt.configure(yscrollcommand=vsb.set)
        txt.pack(side="left", fill="both", expand=True, padx=(10, 0), pady=10)
        vsb.pack(side="right", fill="y", padx=(0, 10), pady=10)

        if not self.last_issues:
            txt.insert("end", "本次采集过程一切顺利，没有记录到任何超时、限流或读取异常。")
        else:
            counts = {}
            for it in self.last_issues:
                counts[it["step"]] = counts.get(it["step"], 0) + 1
            summary = " | ".join(f"{k}: {v}次" for k, v in counts.items())
            txt.insert("end", f"总计：{len(self.last_issues)} 项（{summary}）\n" + "=" * 68 + "\n\n")
            for idx, it in enumerate(self.last_issues, 1):
                txt.insert(
                    "end",
                    f"{idx}. [{it['time']}] 群：{it['group']} | 步骤：{it['step']} | 对象：{it['target']}\n"
                    f"   原因：{it['error']}\n"
                    f"   处理：{it['action']}\n\n",
                )
        txt.configure(state="disabled")

    def _describe_media(self, msg):
        media = getattr(msg, "media", None)
        if not media:
            return "文字"
        if isinstance(media, MessageMediaPhoto):
            return "图片"
        if isinstance(media, MessageMediaDocument):
            if getattr(msg, "sticker", None):
                return "贴纸"
            if getattr(msg, "gif", None):
                return "GIF动图"
            if getattr(msg, "video", None):
                dur = fmt_duration(getattr(getattr(msg, "file", None), "duration", 0))
                return f"视频 {dur}".strip()
            if getattr(msg, "voice", None):
                dur = fmt_duration(getattr(getattr(msg, "file", None), "duration", 0))
                return f"语音 {dur}".strip()
            if getattr(msg, "audio", None):
                return "音频"
            fn = getattr(getattr(msg, "file", None), "name", "") or ""
            return f"文件 {fn}".strip()
        if isinstance(media, MessageMediaWebPage):
            wp = getattr(media, "webpage", None)
            title = getattr(wp, "title", None) or ""
            return f"链接 {title[:20]}".strip() if title else "链接"
        if isinstance(media, MessageMediaPoll):
            return "投票"
        if isinstance(media, MessageMediaGeo):
            return "位置"
        if isinstance(media, MessageMediaContact):
            return "联系人"
        return type(media).__name__.replace("MessageMedia", "")

    async def _download_avatar_cached(self, client, entity, save_path, g_title, target_name):
        if os.path.exists(save_path):
            return save_path
        try:
            buf = io.BytesIO()
            await asyncio.wait_for(client.download_profile_photo(entity, file=buf, download_big=False), timeout=15)
            raw = buf.getvalue()
            if not raw:
                return ""
            return make_tiny_avatar_from_bytes(raw, save_path, AVATAR_SIZE)
        except FloodWaitError as e:
            wait_s = math.ceil(e.seconds * 1.1) + 1
            self._record_issue(g_title, target_name, "限流FloodWait", f"头像限流 {wait_s}s", "等待倒计时后跳过本次头像")
            await self._sleep_cancelable(wait_s, countdown_label=f"限流冷却(切勿换IP)")
            return ""
        except Exception as e:
            self._record_issue(g_title, target_name, "抓头像超时/失败", type(e).__name__, "已跳过，继续采集")
            return ""

    async def _download_media_thumb_cached(self, client, msg, peer_key, g_title):
        media = getattr(msg, "media", None)
        if not media:
            return ""
        out_path = os.path.join(MEDIA_DIR, f"m_{peer_key}_{msg.id}.jpg")
        if os.path.exists(out_path):
            return out_path
        try_thumbs = []
        if isinstance(media, MessageMediaPhoto):
            try_thumbs = [1, 0, -1]
        elif isinstance(media, MessageMediaDocument):
            doc = getattr(media, "document", None)
            if doc and getattr(doc, "thumbs", None):
                mt = str(getattr(getattr(msg, "file", None), "mime_type", ""))
                if msg.video or msg.gif or msg.sticker or mt.startswith("image/"):
                    try_thumbs = [1, 0]
        if not try_thumbs:
            return ""
        for t_idx in try_thumbs:
            try:
                buf = io.BytesIO()
                await asyncio.wait_for(client.download_media(msg, file=buf, thumb=t_idx), timeout=15)
                raw = buf.getvalue()
                if raw:
                    return make_tiny_media_thumb_from_bytes(raw, out_path, MEDIA_THUMB_MAX)
            except FloodWaitError as e:
                wait_s = math.ceil(e.seconds * 1.1) + 1
                self._record_issue(g_title, f"消息#{msg.id}", "限流FloodWait", f"媒体限流 {wait_s}s", "等待倒计时后跳过此图")
                await self._sleep_cancelable(wait_s, countdown_label="限流冷却(切勿换IP)")
                return ""
            except Exception as e:
                if t_idx == try_thumbs[-1]:
                    self._record_issue(g_title, f"消息#{msg.id}", "抓图缩略失败", type(e).__name__, "已跳过，继续采集")
        return ""

    async def _stream_collect_source(
        self, client, entity, peer_key, label, is_primary_source,
        g_id, g_title, g_thumb, g_link, rule, admin_ids,
        seen_user_ids, seen_msg_ids, msg_snip_map, entity_name_cache,
        group_msg_rows, group_members_map, state,
        resolve_user, lookup_name_sync, commit_snapshot, calc_prog,
        cursor_key=None,
    ):
        offset_id = 0
        offset_date = rule["end_dt_excl_utc"] if rule["mode"] == "date" else None
        min_id = 0
        if is_primary_source and rule["only_new"]:
            ck = cursor_key or g_id
            min_id = int(self.group_cursors.get(ck, {}).get("last_max_id") or 0)
            if min_id > 0:
                self.ui(self.log, f"[{label}] 增量续采已开启：只拉取消息ID > #{min_id} 的新消息。")

        empty_streak = 0
        buffer_waits = (2.0, 3.5, 5.0)
        batch_no = 0
        last_ui_ts = 0.0
        last_disk_ts = time.monotonic()

        while not self.stop_event.is_set():
            req_limit = 100
            if rule["mode"] == "count":
                rem = rule["limit_count"] - state["raw_scanned"]
                if rem <= 0:
                    break
                req_limit = min(100, rem)
            elif rule["mode"] == "date" and state["reached_start_date"]:
                break

            batch = None
            for attempt in range(1, 7):
                if self.stop_event.is_set():
                    break
                try:
                    if not client.is_connected():
                        self.ui(self.log, f"[{label}] 连接断开，正在重连…")
                        await asyncio.wait_for(client.connect(), timeout=20)
                    kwargs = {"limit": req_limit, "offset_id": offset_id}
                    if min_id > 0:
                        kwargs["min_id"] = min_id
                    if offset_id == 0 and offset_date is not None:
                        kwargs["offset_date"] = offset_date
                    self.ui(self._set_status, calc_prog(), f"[{label}] 请求第{batch_no + 1}批(offset={offset_id})…")
                    self.ui(self.log, f"[{label}] 正在拉取第 {batch_no + 1} 批消息(目标 {req_limit} 条)…")
                    batch = await asyncio.wait_for(client.get_messages(entity, **kwargs), timeout=30)
                    break
                except FloodWaitError as e:
                    wait_s = math.ceil(e.seconds * 1.1) + 1
                    self._record_issue(g_title, f"第{batch_no + 1}批", "限流FloodWait", f"须等待 {wait_s}s", "严守倒计时，完成后继续（切勿中途切换IP）")
                    if not await self._sleep_cancelable(wait_s, countdown_label=f"[{label}] 限流冷却(切勿换IP)"):
                        return
                except Exception as e:
                    if attempt >= 6:
                        self._record_issue(g_title, f"第{batch_no + 1}批", "拉取消息失败", f"连续6次失败({type(e).__name__})", "保留已采数据并结束本源")
                        return
                    wait_s = min(10.0, round(1.5 * attempt + random.uniform(0.3, 0.9), 1))
                    self._record_issue(g_title, f"第{batch_no + 1}批", "网络波动重试", f"第{attempt}/6次 {type(e).__name__}", f"缓冲 {wait_s}s 后重试")
                    if not await self._sleep_cancelable(wait_s, countdown_label=f"[{label}] 网络重试缓冲"):
                        return

            if self.stop_event.is_set() or batch is None:
                return

            if len(batch) == 0:
                if min_id > 0 and batch_no == 0:
                    self.ui(self.log, f"[{label}] 没有比 #{min_id} 更新的消息。")
                    break
                if empty_streak >= len(buffer_waits):
                    self.ui(self.log, f"[{label}] 连续 {len(buffer_waits)} 次缓冲确认无更早消息，已到底或尾部已删完。")
                    break
                wait_s = buffer_waits[empty_streak]
                empty_streak += 1
                self.ui(self.log, f"[{label}] 返回空批（可能到底或缓冲较慢），等待 {wait_s}s 第 {empty_streak}/{len(buffer_waits)} 次确认…")
                if not await self._sleep_cancelable(wait_s, countdown_label=f"[{label}] 空批缓冲确认"):
                    return
                continue

            empty_streak = 0
            batch_no += 1
            valid_ids = []
            new_in_batch = 0
            batch_reached_start = False
            b_total = len(batch)
            b_idx = 0
            last_hb = 0.0

            for msg in batch:
                if self.stop_event.is_set():
                    break
                b_idx += 1
                mid = getattr(msg, "id", 0)
                if not mid:
                    continue
                valid_ids.append(mid)
                if is_primary_source and mid > state["max_msg_id"]:
                    state["max_msg_id"] = mid

                mk = (peer_key, mid)
                if mk in seen_msg_ids:
                    continue
                seen_msg_ids.add(mk)
                new_in_batch += 1

                # 零额外请求读取消息自带 sender 对象
                snd_obj = getattr(msg, "sender", None)
                if isinstance(snd_obj, User):
                    entity_name_cache[snd_obj.id] = f"{snd_obj.first_name or ''} {snd_obj.last_name or ''}".strip() or f"用户{snd_obj.id}"
                elif snd_obj is not None and getattr(snd_obj, "title", None):
                    entity_name_cache[snd_obj.id] = snd_obj.title

                mdt = msg.date
                if mdt and mdt.tzinfo is None:
                    mdt = mdt.replace(tzinfo=datetime.timezone.utc)
                if mdt and (state["earliest_dt"] is None or mdt < state["earliest_dt"]):
                    state["earliest_dt"] = mdt

                if rule["mode"] == "date" and mdt:
                    if mdt >= rule["end_dt_excl_utc"]:
                        continue
                    if mdt < rule["start_dt_utc"]:
                        batch_reached_start = True
                        continue

                state["raw_scanned"] += 1
                is_sys = isinstance(msg, MessageService)

                now_hb = time.monotonic()
                if b_idx == 1 or (now_hb - last_hb >= 0.8):
                    last_hb = now_hb
                    cap = f"/{rule['limit_count']}" if rule["mode"] == "count" else ""
                    self.ui(
                        self._set_status,
                        calc_prog(),
                        f"[{label}] 第{batch_no}批 {b_idx}/{b_total} · 已扫 {state['raw_scanned']}{cap} · 成员 {len(group_members_map)}人",
                    )

                snip_sender = lookup_name_sync(msg.from_id or msg.sender_id) or ("系统消息" if is_sys else "原消息")
                snip_txt = ((getattr(msg, "message", "") or self._describe_media(msg)) if not is_sys else "系统消息").replace("\n", " ")[:20]
                msg_snip_map[mk] = (snip_sender, snip_txt)

                if is_sys and rule["excl_service"]:
                    state["skipped"] += 1
                    continue

                sid = msg.sender_id
                if not is_sys:
                    if rule["dedup"] and sid is not None and sid in seen_user_ids:
                        state["skipped"] += 1
                        continue
                    if rule["excl_admin_bot"]:
                        if sid is None or sid < 0 or sid in admin_ids:
                            if sid is not None:
                                seen_user_ids.add(sid)
                            state["skipped"] += 1
                            continue

                uinfo = None
                if sid is not None:
                    uinfo = await resolve_user(
                        msg.from_id or sid, sender_hint=snd_obj, rule=rule, g_title=g_title, is_sys=is_sys,
                    )
                    if rule["excl_admin_bot"] and not is_sys and uinfo and (uinfo.get("is_bot") or uinfo.get("is_anon") or uinfo.get("deleted")):
                        seen_user_ids.add(sid)
                        state["skipped"] += 1
                        continue
                elif not is_sys:
                    uinfo = {"id": 0, "name": g_title, "username": "", "bio": "", "avatar_thumb": g_thumb, "is_bot": False, "is_anon": True, "deleted": False}

                if self.stop_event.is_set():
                    break

                dt_s = mdt.astimezone().strftime("%Y-%m-%d %H:%M:%S") if mdt else ""

                if is_sys:
                    text_content = format_service_action(msg, lookup_name_sync)
                    m_type = "系统消息"
                    media_thumb = ""
                else:
                    if sid is not None:
                        seen_user_ids.add(sid)
                    # 纯媒体消息即使没有正文也照常保留发言人
                    text_content = (msg.message or "").strip()
                    m_type = self._describe_media(msg)
                    media_thumb = ""
                    if rule["dl_media"] and getattr(msg, "media", None):
                        self.ui(self._set_status, calc_prog(), f"[{label}] 第{batch_no}批 {b_idx}/{b_total} · 抓{m_type}缩略图…")
                        media_thumb = await self._download_media_thumb_cached(client, msg, peer_key, g_title)

                notes = [m_type]
                rto = getattr(msg, "reply_to", None)
                reply_key = (peer_key, rto.reply_to_msg_id) if (rto and getattr(rto, "reply_to_msg_id", None)) else None
                fwd = getattr(msg, "fwd_from", None)
                fwd_from = ""
                if fwd:
                    fwd_from = getattr(fwd, "from_name", "") or lookup_name_sync(getattr(fwd, "from_id", None)) or "其他频道/用户"
                    notes.append(f"转发自 {fwd_from}")

                sender_name = (uinfo["name"] if uinfo else "系统消息") if not is_sys else "系统消息"
                raw_uname = (uinfo.get("username", "") if (uinfo and not is_sys) else "")
                sp_avatar = (uinfo.get("avatar_thumb", "") if (uinfo and not is_sys) else "")

                group_msg_rows.append({
                    "group_id": g_id,
                    "is_first_in_group": False,
                    "group_name": g_title,
                    "group_thumb": g_thumb,
                    "group_link": g_link,
                    "msg_time": dt_s,
                    "is_service": is_sys,
                    "sender_avatar": sp_avatar,
                    "sender_name": sender_name,
                    "username": f"@{raw_uname}" if raw_uname else "",
                    "raw_username": raw_uname,
                    "text": text_content,
                    "reply_snip": "",
                    "fwd_from": fwd_from,
                    "media_thumb": media_thumb,
                    "media_type": m_type,
                    "note": " | ".join(notes),
                    "_reply_key": reply_key,
                })
                state["kept"] += 1

                if not is_sys and uinfo and uinfo.get("id", 0) > 0 and not uinfo.get("is_anon"):
                    uid_k = uinfo["id"]
                    if uid_k not in group_members_map:
                        group_members_map[uid_k] = {
                            "user_id": uid_k,
                            "group_id": g_id,
                            "group_name": g_title,
                            "group_thumb": g_thumb,
                            "group_link": g_link,
                            "username": f"@{raw_uname}" if raw_uname else "",
                            "raw_username": raw_uname,
                            "name": uinfo["name"],
                            "avatar_thumb": uinfo.get("avatar_thumb", ""),
                            "bio": uinfo.get("bio", ""),
                            "deleted": bool(uinfo.get("deleted", False)),
                            "last_time": dt_s,
                        }

            # 立刻丢弃厚重的原始消息对象
            batch = None

            # 节流落盘（每 5 秒写一次磁盘，避免大群频繁重写拖慢速度）
            now_m = time.monotonic()
            save_now = (batch_no == 1) or ((now_m - last_disk_ts) >= 5.0)
            if save_now:
                last_disk_ts = now_m
            commit_snapshot(final=False, save_disk=save_now)

            if (not state["ui_shown"] and group_members_map) or (now_m - last_ui_ts >= 1.8):
                state["ui_shown"] = True
                last_ui_ts = now_m
                self.ui(self._refresh_filtered_messages, reset_page=False)
                self.ui(self._render_members_tree)
                self.ui(self._update_cache_label)

            es = state["earliest_dt"].astimezone().strftime("%Y-%m-%d %H:%M") if state["earliest_dt"] else "-"
            cap_txt = f"/{rule['limit_count']}" if rule["mode"] == "count" else ""
            self.ui(
                self.log,
                f"[{label}] 第{batch_no}批完成 | 已扫 {state['raw_scanned']}{cap_txt} | 最早 {es} | 成员 {len(group_members_map)}人 | 跳过 {state['skipped']}",
            )

            if self.stop_event.is_set():
                break
            if new_in_batch == 0 or not valid_ids:
                self.ui(self.log, f"[{label}] 本批无新消息，结束读取。")
                break
            new_offset = min(valid_ids)
            if offset_id != 0 and new_offset >= offset_id:
                self.ui(self.log, f"[{label}] 游标不再前进，结束读取。")
                break
            offset_id = new_offset

            if batch_reached_start:
                state["reached_start_date"] = True
                break
            if rule["mode"] == "count" and state["raw_scanned"] >= rule["limit_count"]:
                break
            if offset_id <= 1:
                self.ui(self.log, f"[{label}] 已读到群最早消息(#1)。")
                break
            if not await self._sleep_cancelable(round(random.uniform(0.08, 0.22), 2)):
                break

    async def _collect_channel_comments_by_post(
        self, client, channel_ent, g_id, g_title, g_thumb, g_link, rule, admin_ids,
        seen_user_ids, seen_msg_ids, msg_snip_map, entity_name_cache,
        group_msg_rows, group_members_map, state,
        resolve_user, lookup_name_sync, commit_snapshot, calc_prog,
    ):
        """兜底模式：当关联讨论群无法直接读取（如私密讨论群）时，逐帖拉取评论区消息。"""
        label = f"{g_title}(逐帖评论)"
        peer_key = f"r_{g_id.replace('-', 'n')}"
        post_offset_id = 0
        post_offset_date = rule["end_dt_excl_utc"] if rule["mode"] == "date" else None
        post_scanned = 0
        posts_with_comments = 0
        empty_post_streak = 0
        last_ui_ts = 0.0
        last_disk_ts = time.monotonic()

        while not self.stop_event.is_set():
            if rule["mode"] == "count" and state["raw_scanned"] >= rule["limit_count"]:
                break
            if rule["mode"] == "date" and state["reached_start_date"]:
                break

            posts = None
            for attempt in range(1, 5):
                if self.stop_event.is_set():
                    return
                try:
                    if not client.is_connected():
                        await asyncio.wait_for(client.connect(), timeout=20)
                    kwargs = {"limit": 20, "offset_id": post_offset_id}
                    if post_offset_id == 0 and post_offset_date is not None:
                        kwargs["offset_date"] = post_offset_date
                    self.ui(self._set_status, calc_prog(), f"[{label}] 拉取频道帖子列表(offset={post_offset_id})…")
                    posts = await asyncio.wait_for(client.get_messages(channel_ent, **kwargs), timeout=30)
                    break
                except FloodWaitError as e:
                    wait_s = math.ceil(e.seconds * 1.1) + 1
                    self._record_issue(g_title, "频道帖子列表", "限流FloodWait", f"须等待 {wait_s}s", "等待倒计时后继续（切勿换IP）")
                    if not await self._sleep_cancelable(wait_s, countdown_label=f"[{label}] 限流冷却(切勿换IP)"):
                        return
                except Exception as e:
                    if attempt >= 4:
                        self._record_issue(g_title, "频道帖子列表", "读取帖子失败", type(e).__name__, "结束本频道补采并保留已采数据")
                        return
                    await self._sleep_cancelable(round(1.5 * attempt, 1), countdown_label=f"[{label}] 重试缓冲")

            if self.stop_event.is_set():
                return
            if not posts:
                empty_post_streak += 1
                if empty_post_streak >= 2:
                    break
                await self._sleep_cancelable(2.0)
                continue
            empty_post_streak = 0

            valid_pids = []
            for post in posts:
                if self.stop_event.is_set():
                    break
                pid = getattr(post, "id", 0)
                if not pid:
                    continue
                valid_pids.append(pid)
                post_scanned += 1

                pdt = getattr(post, "date", None)
                if pdt and pdt.tzinfo is None:
                    pdt = pdt.replace(tzinfo=datetime.timezone.utc)
                if rule["mode"] == "date" and pdt:
                    if pdt >= rule["end_dt_excl_utc"]:
                        continue
                    if pdt < rule["start_dt_utc"]:
                        state["reached_start_date"] = True
                        break

                rep = getattr(post, "replies", None)
                rep_cnt = int(getattr(rep, "replies", 0) or 0) if rep else 0
                if not rep or not getattr(rep, "comments", False) or rep_cnt <= 0:
                    continue

                posts_with_comments += 1
                post_snip = (getattr(post, "message", "") or "").replace("\n", " ").strip()[:24]
                r_offset_id = 0
                r_batch_no = 0
                while not self.stop_event.is_set():
                    if rule["mode"] == "count" and state["raw_scanned"] >= rule["limit_count"]:
                        break
                    r_limit = 100
                    if rule["mode"] == "count":
                        r_limit = min(100, rule["limit_count"] - state["raw_scanned"])
                    rbatch = None
                    for r_att in range(1, 4):
                        if self.stop_event.is_set():
                            break
                        try:
                            self.ui(self._set_status, calc_prog(), f"[{label}] 读帖#{pid}评论(已扫{state['raw_scanned']}条)…")
                            rbatch = await asyncio.wait_for(
                                client.get_messages(channel_ent, reply_to=pid, limit=r_limit, offset_id=r_offset_id),
                                timeout=25,
                            )
                            break
                        except FloodWaitError as e:
                            wait_s = math.ceil(e.seconds * 1.1) + 1
                            self._record_issue(g_title, f"帖#{pid}", "限流FloodWait", f"评论限流 {wait_s}s", "严守倒计时后继续")
                            if not await self._sleep_cancelable(wait_s, countdown_label=f"[{label}] 限流冷却(切勿换IP)"):
                                return
                        except Exception as e:
                            if r_att >= 3:
                                self._record_issue(g_title, f"帖#{pid}", "读取评论失败", type(e).__name__, "跳过该帖继续")
                                break
                            await self._sleep_cancelable(1.5, countdown_label=f"[{label}] 评论重试")

                    if self.stop_event.is_set() or not rbatch:
                        break
                    r_batch_no += 1
                    r_valid_ids = []
                    new_r = 0
                    for msg in rbatch:
                        if self.stop_event.is_set():
                            break
                        mid = getattr(msg, "id", 0)
                        if not mid:
                            continue
                        r_valid_ids.append(mid)
                        mk = (peer_key, mid)
                        if mk in seen_msg_ids:
                            continue
                        seen_msg_ids.add(mk)
                        new_r += 1

                        snd_obj = getattr(msg, "sender", None)
                        if isinstance(snd_obj, User):
                            entity_name_cache[snd_obj.id] = f"{snd_obj.first_name or ''} {snd_obj.last_name or ''}".strip() or f"用户{snd_obj.id}"
                        elif snd_obj is not None and getattr(snd_obj, "title", None):
                            entity_name_cache[snd_obj.id] = snd_obj.title

                        mdt = getattr(msg, "date", None)
                        if mdt and mdt.tzinfo is None:
                            mdt = mdt.replace(tzinfo=datetime.timezone.utc)
                        if mdt and (state["earliest_dt"] is None or mdt < state["earliest_dt"]):
                            state["earliest_dt"] = mdt
                        if rule["mode"] == "date" and mdt:
                            if mdt >= rule["end_dt_excl_utc"] or mdt < rule["start_dt_utc"]:
                                continue

                        state["raw_scanned"] += 1
                        is_sys = isinstance(msg, MessageService)
                        if is_sys and rule["excl_service"]:
                            state["skipped"] += 1
                            continue

                        sid = msg.sender_id
                        if not is_sys:
                            if rule["dedup"] and sid is not None and sid in seen_user_ids:
                                state["skipped"] += 1
                                continue
                            if rule["excl_admin_bot"]:
                                if sid is None or sid < 0 or sid in admin_ids:
                                    if sid is not None:
                                        seen_user_ids.add(sid)
                                    state["skipped"] += 1
                                    continue

                        uinfo = None
                        if sid is not None:
                            uinfo = await resolve_user(msg.from_id or sid, sender_hint=snd_obj, rule=rule, g_title=g_title, is_sys=is_sys)
                            if rule["excl_admin_bot"] and not is_sys and uinfo and (uinfo.get("is_bot") or uinfo.get("is_anon") or uinfo.get("deleted")):
                                seen_user_ids.add(sid)
                                state["skipped"] += 1
                                continue
                        elif not is_sys:
                            uinfo = {"id": 0, "name": g_title, "username": "", "bio": "", "avatar_thumb": g_thumb, "is_bot": False, "is_anon": True, "deleted": False}

                        dt_s = mdt.astimezone().strftime("%Y-%m-%d %H:%M:%S") if mdt else ""
                        if is_sys:
                            text_content = format_service_action(msg, lookup_name_sync)
                            m_type = "系统消息"
                            media_thumb = ""
                        else:
                            if sid is not None:
                                seen_user_ids.add(sid)
                            text_content = (msg.message or "").strip()
                            m_type = self._describe_media(msg)
                            media_thumb = ""
                            if rule["dl_media"] and getattr(msg, "media", None):
                                media_thumb = await self._download_media_thumb_cached(client, msg, peer_key, g_title)

                        notes = [m_type, f"帖#{pid}评论"]
                        sender_name = (uinfo["name"] if uinfo else "系统消息") if not is_sys else "系统消息"
                        raw_uname = (uinfo.get("username", "") if (uinfo and not is_sys) else "")
                        sp_avatar = (uinfo.get("avatar_thumb", "") if (uinfo and not is_sys) else "")

                        group_msg_rows.append({
                            "group_id": g_id,
                            "is_first_in_group": False,
                            "group_name": g_title,
                            "group_thumb": g_thumb,
                            "group_link": g_link,
                            "msg_time": dt_s,
                            "is_service": is_sys,
                            "sender_avatar": sp_avatar,
                            "sender_name": sender_name,
                            "username": f"@{raw_uname}" if raw_uname else "",
                            "raw_username": raw_uname,
                            "text": text_content,
                            "reply_snip": f"帖子#{pid}: {post_snip}" if post_snip else f"帖子#{pid}",
                            "fwd_from": "",
                            "media_thumb": media_thumb,
                            "media_type": m_type,
                            "note": " | ".join(notes),
                            "_reply_key": None,
                        })
                        state["kept"] += 1

                        if not is_sys and uinfo and uinfo.get("id", 0) > 0 and not uinfo.get("is_anon"):
                            uid_k = uinfo["id"]
                            if uid_k not in group_members_map:
                                group_members_map[uid_k] = {
                                    "user_id": uid_k,
                                    "group_id": g_id,
                                    "group_name": g_title,
                                    "group_thumb": g_thumb,
                                    "group_link": g_link,
                                    "username": f"@{raw_uname}" if raw_uname else "",
                                    "raw_username": raw_uname,
                                    "name": uinfo["name"],
                                    "avatar_thumb": uinfo.get("avatar_thumb", ""),
                                    "bio": uinfo.get("bio", ""),
                                    "deleted": bool(uinfo.get("deleted", False)),
                                    "last_time": dt_s,
                                }

                    now_m = time.monotonic()
                    save_now = (r_batch_no == 1) or ((now_m - last_disk_ts) >= 5.0)
                    if save_now:
                        last_disk_ts = now_m
                    commit_snapshot(final=False, save_disk=save_now)
                    if (not state["ui_shown"] and group_members_map) or (now_m - last_ui_ts >= 1.8):
                        state["ui_shown"] = True
                        last_ui_ts = now_m
                        self.ui(self._refresh_filtered_messages, reset_page=False)
                        self.ui(self._render_members_tree)
                        self.ui(self._update_cache_label)

                    if new_r == 0 or not r_valid_ids or len(rbatch) < r_limit:
                        break
                    r_offset_id = min(r_valid_ids)
                    if r_offset_id <= 1:
                        break
                    if not await self._sleep_cancelable(round(random.uniform(0.12, 0.28), 2)):
                        break

                self.ui(
                    self.log,
                    f"[{label}] 帖#{pid}(约{rep_cnt}评) 完成 | 已扫评论 {state['raw_scanned']} | 去重成员 {len(group_members_map)}人",
                )
                if not await self._sleep_cancelable(round(random.uniform(0.15, 0.35), 2)):
                    break

            if not valid_pids:
                break
            new_poff = min(valid_pids)
            if post_offset_id != 0 and new_poff >= post_offset_id:
                break
            post_offset_id = new_poff
            if post_offset_id <= 1:
                break
            if rule["mode"] == "all" and post_scanned >= 5000:
                self.ui(self.log, f"[{label}] 已扫满 5000 条频道主帖，安全停止。")
                break
        self.ui(self.log, f"[{label}] 共扫描 {post_scanned} 条主帖（含评论 {posts_with_comments} 条）。")

    async def _async_collect_multi(self, client, tasks, d_min, d_max):
        total_groups = len(tasks)
        user_detail_cache = {}
        entity_name_cache = {}
        prev_msgs = []
        prev_mems = []

        async def resolve_user(uid_or_peer, sender_hint, rule, g_title, is_sys):
            if uid_or_peer is None:
                return None
            if isinstance(uid_or_peer, PeerUser):
                uid = uid_or_peer.user_id
            elif isinstance(uid_or_peer, (PeerChannel, PeerChat)):
                return {"id": -1, "name": "匿名/频道", "username": "", "bio": "", "avatar_thumb": "", "is_bot": False, "is_anon": True, "deleted": False}
            elif isinstance(uid_or_peer, int):
                uid = uid_or_peer
            else:
                return None

            if uid < 0:
                return {"id": uid, "name": "匿名/频道", "username": "", "bio": "", "avatar_thumb": "", "is_bot": False, "is_anon": True, "deleted": False}

            cached = user_detail_cache.get(uid)
            need_bio = rule["dl_bio"] and not is_sys
            need_av = rule["dl_avatar"] and not is_sys

            # 若缓存里已有且不缺请求的额外字段，直接秒回
            if cached and (not need_bio or cached.get("_bio_done")) and (not need_av or cached.get("_av_done")):
                return cached

            ent = sender_hint if (isinstance(sender_hint, User) and sender_hint.id == uid) else None
            if ent is None and cached is None:
                try:
                    ent = await asyncio.wait_for(client.get_entity(uid), timeout=10)
                except Exception as e:
                    info = {"id": uid, "name": f"用户{uid}", "username": "", "bio": "", "avatar_thumb": "", "is_bot": False, "is_anon": False, "deleted": False, "_bio_done": True, "_av_done": True}
                    user_detail_cache[uid] = info
                    entity_name_cache[uid] = info["name"]
                    self._record_issue(g_title, f"ID:{uid}", "查询成员信息失败", type(e).__name__, "使用默认编号继续")
                    return info

            if cached is not None:
                info = cached
            elif isinstance(ent, User):
                is_del = bool(getattr(ent, "deleted", False))
                is_bot = bool(getattr(ent, "bot", False))
                nm = f"{ent.first_name or ''} {ent.last_name or ''}".strip() or ("已注销账号" if is_del else f"用户{uid}")
                info = {
                    "id": uid, "name": nm, "username": ent.username or "",
                    "bio": "", "avatar_thumb": "", "is_bot": is_bot, "is_anon": False,
                    "deleted": is_del, "_bio_done": is_del or is_bot, "_av_done": is_del,
                }
            else:
                nm = getattr(ent, "title", None) or "频道/群组"
                info = {"id": uid, "name": nm, "username": getattr(ent, "username", "") or "", "bio": "", "avatar_thumb": "", "is_bot": False, "is_anon": True, "deleted": False, "_bio_done": True, "_av_done": True}

            if ent is None and (need_bio or need_av) and not info["deleted"] and not info["is_anon"]:
                try:
                    ent = await asyncio.wait_for(client.get_entity(uid), timeout=10)
                except Exception:
                    ent = None

            skip_extra = (rule["excl_admin_bot"] and (info["is_bot"] or info["deleted"]))
            if isinstance(ent, User) and not skip_extra and not info["deleted"]:
                if need_bio and not info["_bio_done"]:
                    info["_bio_done"] = True
                    delay = round(random.uniform(d_min, d_max), 2)
                    if delay > 0:
                        self.ui(self.log, f"[{g_title}] 采集 {info['name']} 简介，延迟 {delay}s…")
                        if not await self._sleep_cancelable(delay, countdown_label=f"简介延迟 {info['name'][:10]}"):
                            return info
                    try:
                        full = await asyncio.wait_for(client(GetFullUserRequest(ent)), timeout=15)
                        info["bio"] = (getattr(full.full_user, "about", None) or "").replace("\r", " ").replace("\n", " ").strip()
                    except FloodWaitError as e:
                        wait_s = math.ceil(e.seconds * 1.1) + 1
                        self._record_issue(g_title, info["name"], "限流FloodWait", f"简介限流 {wait_s}s", "严守倒计时后跳过此人简介")
                        await self._sleep_cancelable(wait_s, countdown_label="限流冷却(切勿换IP)")
                    except Exception as e:
                        self._record_issue(g_title, info["name"], "抓简介超时/失败", type(e).__name__, "已跳过简介，继续采集")

                if need_av and not info["_av_done"]:
                    info["_av_done"] = True
                    av_p = os.path.join(USER_AVATAR_DIR, f"u_{uid}.jpg")
                    info["avatar_thumb"] = await self._download_avatar_cached(client, ent, av_p, g_title, info["name"])

            user_detail_cache[uid] = info
            entity_name_cache[uid] = info["name"]
            return info

        def lookup_name_sync(ref):
            if ref is None:
                return ""
            if isinstance(ref, PeerUser):
                ref = ref.user_id
            elif isinstance(ref, (PeerChannel, PeerChat)):
                return "群组/频道"
            if isinstance(ref, int):
                if ref in entity_name_cache:
                    return entity_name_cache[ref]
                if ref in user_detail_cache:
                    return user_detail_cache[ref]["name"]
            return ""

        try:
            for g_idx, (item, rule) in enumerate(tasks, start=1):
                if self.stop_event.is_set():
                    break
                entity = item["entity"]
                g_id = item["id"]
                g_title = item["title"]
                g_link = item["link"]
                g_key = g_id.replace("-", "n")

                mode_txt = {"count": f"按数量 {rule['limit_count']}", "date": f"按日期 {rule['date_start_str']}~{rule['date_end_str']}", "all": "全部历史"}.get(rule["mode"], rule["mode"])
                extra_txt = "极速(仅消息自带发送者)" if not (rule["dl_bio"] or rule["dl_avatar"] or rule["dl_media"]) else f"简介={rule['dl_bio']} 头像={rule['dl_avatar']} 缩略图={rule['dl_media']}"
                self.ui(self.log, f"=== 开始第 {g_idx}/{total_groups} 群：{g_title} | {mode_txt} | {extra_txt} ===")
                self.ui(self._set_status, (g_idx - 1) / total_groups, f"[{g_title}] 动作1/3：检查群头像…")

                g_thumb = await self._download_avatar_cached(client, entity, os.path.join(GRP_THUMB_DIR, f"grp_{g_key}.jpg"), g_title, "群头像")

                is_broadcast = isinstance(entity, Channel) and not getattr(entity, "megagroup", False)
                target_ent = entity
                target_peer_key = f"c_{g_key}"
                target_label = g_title
                cursor_key = g_id
                comment_mode_linked = False
                comment_fallback_needed = False

                if is_broadcast:
                    self.ui(self._set_status, (g_idx - 1) / total_groups, f"[{g_title}] 检测到频道，正在探测评论区关联讨论群…")
                    self.ui(self.log, f"[{g_title}] 检测到这是【频道】，正在探测关联讨论群组(评论区)…")
                    try:
                        full_ch = await asyncio.wait_for(client(GetFullChannelRequest(entity)), timeout=15)
                        linked_id = getattr(full_ch.full_chat, "linked_chat_id", None)
                        if linked_id:
                            linked_ent = None
                            for ch_obj in (getattr(full_ch, "chats", None) or []):
                                if getattr(ch_obj, "id", None) == linked_id:
                                    linked_ent = ch_obj
                                    break
                            if linked_ent is None:
                                linked_ent = await asyncio.wait_for(client.get_entity(PeerChannel(linked_id)), timeout=15)
                            try:
                                await asyncio.wait_for(client.get_messages(linked_ent, limit=1), timeout=15)
                                target_ent = linked_ent
                                target_peer_key = f"d_{linked_id}"
                                target_label = f"{g_title}(评论区)"
                                cursor_key = f"d_{linked_id}"
                                comment_mode_linked = True
                                self.ui(self.log, f"[{g_title}] 已直连关联讨论群组(ID:{linked_id})，高速采集全部评论与评论者！")
                            except Exception as e_read:
                                comment_fallback_needed = True
                                self.ui(self.log, f"[{g_title}] 讨论群无法直接读取({type(e_read).__name__})，自动切换为「逐帖读评论」兜底模式！")
                        else:
                            self.ui(self.log, f"[{g_title}] 该频道未开启评论区（无关联讨论群），按普通频道读取。")
                    except Exception as e_full:
                        comment_fallback_needed = True
                        self._record_issue(g_title, "探测讨论群", "获取频道详情失败", type(e_full).__name__, "尝试逐帖读取评论区")

                admin_ids = set()
                if rule["excl_admin_bot"]:
                    self.ui(self._set_status, (g_idx - 1) / total_groups, f"[{g_title}] 动作2/3：拉取管理员名单(超时15s)…")
                    self.ui(self.log, f"[{g_title}] 动作2/3：拉取管理员名单(超时15s自动跳过)…")
                    async def _get_admins():
                        ids = set()
                        async for u in client.iter_participants(target_ent, filter=ChannelParticipantsAdmins()):
                            ids.add(u.id)
                        return ids
                    try:
                        admin_ids = await asyncio.wait_for(_get_admins(), timeout=15)
                        self.ui(self.log, f"[{g_title}] 已识别管理员 {len(admin_ids)} 人。")
                    except Exception as e:
                        self._record_issue(g_title, "管理员名单", "拉取管理员超时/失败", type(e).__name__, "已跳过，继续采集")

                self.ui(self.log, f"[{target_label}] 动作3/3：开始边读边采…")

                seen_user_ids = set()
                seen_msg_ids = set()
                msg_snip_map = {}
                group_msg_rows = []
                group_members_map = {}
                state = {
                    "raw_scanned": 0, "skipped": 0, "kept": 0,
                    "earliest_dt": None, "reached_start_date": False,
                    "ui_shown": False,
                    "max_msg_id": 0 if comment_fallback_needed else int(self.group_cursors.get(cursor_key, {}).get("last_max_id") or 0),
                }

                def calc_prog():
                    if rule["mode"] == "count":
                        gp = min(1.0, state["raw_scanned"] / max(1, rule["limit_count"]))
                    elif rule["mode"] == "date":
                        span = max(1.0, (rule["end_dt_excl_utc"] - rule["start_dt_utc"]).total_seconds())
                        if state["earliest_dt"]:
                            gp = min(1.0, max(0.0, (rule["end_dt_excl_utc"] - state["earliest_dt"]).total_seconds()) / span)
                        else:
                            gp = 0.0
                    else:
                        gp = min(0.95, 1.0 - 1.0 / (1.0 + state["raw_scanned"] / 5000.0))
                    return ((g_idx - 1) + gp) / total_groups

                def commit_snapshot(final=False, save_disk=True):
                    ordered = list(reversed(group_msg_rows))
                    clean_rows = []
                    for ri, r in enumerate(ordered):
                        row = r if final else r.copy()
                        row["is_first_in_group"] = (ri == 0)
                        rkey = row.pop("_reply_key", None)
                        if rkey:
                            if rkey in msg_snip_map:
                                rs, rt = msg_snip_map[rkey]
                                row["reply_snip"] = f"{rs}: {rt}"
                                tag_r = f"回复 {rs}"
                                if tag_r not in row.get("note", ""):
                                    row["note"] = f"{row['note']} | {tag_r}" if row.get("note") else tag_r
                            elif not row.get("reply_snip"):
                                row["reply_snip"] = f"消息 #{rkey[1]}"
                        clean_rows.append(row)
                    self.collected_messages = prev_msgs + clean_rows
                    mlist = list(group_members_map.values())
                    mlist.sort(key=lambda x: x.get("last_time", ""), reverse=True)
                    for mi, mm in enumerate(mlist):
                        mm["is_first_in_group"] = (mi == 0)
                    self.collected_members = prev_mems + mlist
                    if save_disk:
                        save_json_safe(MSG_CACHE_PATH, self.collected_messages)
                        save_json_safe(MEM_CACHE_PATH, self.collected_members)

                try:
                    if comment_fallback_needed:
                        await self._collect_channel_comments_by_post(
                            client, entity, g_id, g_title, g_thumb, g_link, rule, admin_ids,
                            seen_user_ids, seen_msg_ids, msg_snip_map, entity_name_cache,
                            group_msg_rows, group_members_map, state,
                            resolve_user, lookup_name_sync, commit_snapshot, calc_prog,
                        )
                    else:
                        await self._stream_collect_source(
                            client, target_ent, target_peer_key, target_label, True,
                            g_id, g_title, g_thumb, g_link, rule, admin_ids,
                            seen_user_ids, seen_msg_ids, msg_snip_map, entity_name_cache,
                            group_msg_rows, group_members_map, state,
                            resolve_user, lookup_name_sync, commit_snapshot, calc_prog,
                            cursor_key=cursor_key,
                        )

                    need_old = (
                        not self.stop_event.is_set()
                        and not is_broadcast
                        and not rule["only_new"]
                        and isinstance(entity, Channel)
                        and (
                            rule["mode"] == "all"
                            or (rule["mode"] == "count" and state["raw_scanned"] < rule["limit_count"])
                            or (rule["mode"] == "date" and not state["reached_start_date"])
                        )
                    )
                    if need_old:
                        try:
                            full_ch = await asyncio.wait_for(client(GetFullChannelRequest(entity)), timeout=15)
                            mig_id = getattr(full_ch.full_chat, "migrated_from_chat_id", None)
                            if mig_id:
                                self.ui(self.log, f"[{g_title}] 检测到旧群历史(ID:{mig_id})，继续使用剩余额度补采…")
                                old_ent = await asyncio.wait_for(client.get_entity(PeerChat(mig_id)), timeout=15)
                                await self._stream_collect_source(
                                    client, old_ent, f"o_{mig_id}", f"{g_title}(旧群)", False,
                                    g_id, g_title, g_thumb, g_link, rule, admin_ids,
                                    seen_user_ids, seen_msg_ids, msg_snip_map, entity_name_cache,
                                    group_msg_rows, group_members_map, state,
                                    resolve_user, lookup_name_sync, commit_snapshot, calc_prog,
                                    cursor_key=cursor_key,
                                )
                        except Exception as e:
                            self._record_issue(g_title, "旧群迁移历史", "补采旧群跳过", type(e).__name__, "已忽略，不影响已采数据")
                finally:
                    commit_snapshot(final=True, save_disk=True)
                    prev_msgs = list(self.collected_messages)
                    prev_mems = list(self.collected_members)
                    if not comment_fallback_needed and state["max_msg_id"] > 0:
                        self.group_cursors[cursor_key] = {
                            "title": target_label,
                            "last_max_id": state["max_msg_id"],
                            "updated_at": datetime.datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
                        }
                        save_json_safe(CURSORS_PATH, self.group_cursors)

                es = state["earliest_dt"].astimezone().strftime("%Y-%m-%d %H:%M") if state["earliest_dt"] else "-"
                self.ui(
                    self.log,
                    f"[{g_title}] 完成！扫描 {state['raw_scanned']} 条(最早 {es}) | 跳过 {state['skipped']} | 保留 {state['kept']} | 去重成员 {len(group_members_map)} 人",
                )
                self.ui(self._refresh_filtered_messages, reset_page=False)
                self.ui(self._render_members_tree)
                self.ui(self._refresh_queue_panel)

            save_json_safe(ISSUES_PATH, self.last_issues)
            final_pct = self.progress.get() if self.stop_event.is_set() else 1.0
            n_iss = len(self.last_issues)
            tail_txt = f"任务结束：保留 {len(self.collected_messages)} 条消息、{len(self.collected_members)} 位成员记录 | 问题 {n_iss} 项"
            self.ui(self._set_status, final_pct, tail_txt)
            self.ui(self.log, tail_txt + ("（点顶部「问题报告」查看详情）" if n_iss else "（全程无异常）"))
        except Exception as e:
            self._record_issue("全局任务", "主流程", "未知异常", f"{type(e).__name__}: {e}", "已停止并保存当前数据")
            self.ui(self._set_status, self.progress.get(), f"异常终止：{type(e).__name__}")
        finally:
            self.collecting = False
            self.ui(self.btn_start.configure, state="normal")
            self.ui(self.btn_stop.configure, state="disabled")
            self.ui(self._refresh_filtered_messages, reset_page=False)
            self.ui(self._render_members_tree)
            self.ui(self._update_cache_label)
            self.ui(self._update_issue_btn)

    # ==================== 预览、汇总筛选、分页 ====================
    def _switch_tab(self, tab):
        self.current_tab = tab
        if tab == "chat":
            self.btn_tab_chat.configure(fg_color="#10B981", hover_color="#059669", text_color="#FFFFFF")
            self.btn_tab_mem.configure(fg_color="#E2E8F0", hover_color="#CBD5E1", text_color="#0F172A")
            self.mem_tools.pack_forget()
            self.chat_tools.pack(side="left", fill="x", expand=True)
            self.mem_frame.pack_forget()
            self.chat_frame.pack(fill="both", expand=True)
            self._schedule_preview_redraw()
        else:
            self.btn_tab_mem.configure(fg_color="#1E293B", hover_color="#0F172A", text_color="#FFFFFF")
            self.btn_tab_chat.configure(fg_color="#E2E8F0", hover_color="#CBD5E1", text_color="#0F172A")
            self.chat_tools.pack_forget()
            self.mem_tools.pack(side="left", fill="x", expand=True)
            self.chat_frame.pack_forget()
            self.mem_frame.pack(fill="both", expand=True)
            self._render_members_tree()

    def _on_view_filter_changed(self, _event=None):
        if self.current_tab == "chat":
            self._refresh_filtered_messages(reset_page=True)
        else:
            self._render_members_tree()

    def _clear_results(self):
        if self.collecting:
            messagebox.showwarning("正在采集中", "请先停止当前任务。")
            return
        self.collected_messages = []
        self.collected_members = []
        save_json_safe(MSG_CACHE_PATH, [])
        save_json_safe(MEM_CACHE_PATH, [])
        self._refresh_filtered_messages(reset_page=True)
        self._render_members_tree()
        self.log("已清空当前界面结果（不影响账号、代理与缓存图片）。")

    def _refresh_filtered_messages(self, reset_page=False):
        kw = self.ent_view_search.get().strip().lower()
        only_media = self.var_only_media.get()
        rows = []
        for r in self.collected_messages:
            if only_media and (r.get("is_service") or r.get("media_type", "文字") == "文字"):
                continue
            if kw:
                hay = f"{r.get('group_name','')} {r.get('sender_name','')} {r.get('username','')} {r.get('text','')} {r.get('note','')}".lower()
                if kw not in hay:
                    continue
            rows.append(r)
        self.filtered_messages = rows
        self.total_pages = max(1, math.ceil(len(rows) / PREVIEW_PAGE_SIZE))
        if reset_page or self.current_page > self.total_pages:
            self.current_page = 1
        self.lbl_page.configure(text=f"{self.current_page}/{self.total_pages} (共{len(rows)}条)")
        if self.current_tab == "chat":
            self._schedule_preview_redraw()

    def _goto_page(self, p):
        p = max(1, min(self.total_pages, p))
        self.current_page = p
        self.lbl_page.configure(text=f"{self.current_page}/{self.total_pages} (共{len(self.filtered_messages)}条)")
        self._schedule_preview_redraw()
        self.preview_canvas.yview_moveto(0.0)

    def _get_display_members(self):
        kw = self.ent_view_search.get().strip().lower()
        cross = self.var_mem_cross_dedup.get()
        only_u = self.var_mem_only_uname.get()
        hide_del = self.var_mem_hide_del.get()

        raw_list = []
        for m in self.collected_members:
            if hide_del and (m.get("deleted") or m.get("name") == "已注销账号"):
                continue
            if only_u and not m.get("raw_username"):
                continue
            if kw:
                hay = f"{m.get('group_name','')} {m.get('username','')} {m.get('name','')} {m.get('bio','')}".lower()
                if kw not in hay:
                    continue
            raw_list.append(m)

        if not cross:
            raw_list.sort(key=lambda x: x.get("last_time", ""), reverse=True)
            return raw_list

        merged = {}
        for m in raw_list:
            key = m.get("user_id") or m.get("raw_username") or m.get("name")
            gname = m.get("group_name", "")
            if key not in merged:
                cp = dict(m)
                cp["_groups"] = [gname] if gname else []
                merged[key] = cp
            else:
                ex = merged[key]
                if gname and gname not in ex["_groups"]:
                    ex["_groups"].append(gname)
                if m.get("last_time", "") > ex.get("last_time", ""):
                    ex["last_time"] = m["last_time"]
                if not ex.get("bio") and m.get("bio"):
                    ex["bio"] = m["bio"]
                if not ex.get("avatar_thumb") and m.get("avatar_thumb"):
                    ex["avatar_thumb"] = m["avatar_thumb"]

        out = list(merged.values())
        for x in out:
            gs = x.pop("_groups", [])
            if len(gs) > 1:
                x["group_name"] = f"{gs[0]} 等{len(gs)}群"
        out.sort(key=lambda x: x.get("last_time", ""), reverse=True)
        return out

    def _render_members_tree(self):
        rows = self._get_display_members()
        self.btn_tab_mem.configure(text=f"群成员汇总表 ({len(rows)})")
        for iid in self.mem_tree.get_children():
            self.mem_tree.delete(iid)
        for m in rows:
            has_av = "有" if (m.get("avatar_thumb") and os.path.exists(m.get("avatar_thumb", ""))) else "-"
            self.mem_tree.insert(
                "", "end",
                values=(
                    m.get("group_name", ""),
                    m.get("username", "") or "-",
                    m.get("name", ""),
                    has_av,
                    m.get("bio", "") or "-",
                    m.get("last_time", ""),
                    m.get("group_link", "") or "-",
                ),
            )

    def _schedule_preview_redraw(self, _event=None):
        if self._preview_redraw_job is not None:
            try:
                self.root.after_cancel(self._preview_redraw_job)
            except Exception:
                pass
        self._preview_redraw_job = self.root.after(40, self._redraw_preview_canvas)

    def _redraw_preview_canvas(self):
        self._preview_redraw_job = None
        cvs = self.preview_canvas
        cvs.delete("all")
        self._preview_img_refs = []

        cw = max(460, cvs.winfo_width())
        ch = max(300, cvs.winfo_height())

        start = (self.current_page - 1) * PREVIEW_PAGE_SIZE
        page_rows = self.filtered_messages[start: start + PREVIEW_PAGE_SIZE]
        if not page_rows:
            for tx in range(0, cw + 180, 180):
                for ty in range(0, ch + 180, 180):
                    cvs.create_image(tx, ty, image=self._wall_photo, anchor="nw")
            cvs.create_text(
                cw // 2, ch // 2,
                text="暂无聊天记录 — 连接账号、勾选群方框后点击「开始边读边采」",
                fill="#334155", font=("Microsoft YaHei UI", 13, "bold"),
            )
            cvs.configure(scrollregion=(0, 0, cw, ch))
            return

        # 预估高度以便铺壁纸（动态滚动）
        y = 14
        max_bubble_w = min(640, cw - 120)
        pending = []

        for r in page_rows:
            if r.get("is_service"):
                txt = f"{r.get('text','')}  ({r.get('msg_time','')[11:16]})"
                pending.append(("sys", y, txt))
                y += 38
                continue

            head_h = 20
            reply_h = 18 if r.get("reply_snip") else 0
            body_txt = r.get("text", "")
            lines = max(1, math.ceil(len(body_txt) / 28)) if body_txt else 0
            text_h = (lines * 21 + 8) if lines else 0
            m_thumb = r.get("media_thumb", "")
            img_obj = None
            img_h = 0
            if m_thumb and os.path.exists(m_thumb):
                try:
                    pil_m = Image.open(m_thumb)
                    pil_m.thumbnail((180, 150), RESAMPLE_LANCZOS)
                    img_obj = ImageTk.PhotoImage(pil_m)
                    self._preview_img_refs.append(img_obj)
                    img_h = pil_m.height + 8
                except Exception:
                    img_obj = None
            bh = head_h + reply_h + text_h + img_h + 22
            pending.append(("msg", y, bh, r, img_obj))
            y += bh + 10

        total_h = max(ch, y + 16)
        for tx in range(0, cw + 180, 180):
            for ty in range(0, total_h + 180, 180):
                cvs.create_image(tx, ty, image=self._wall_photo, anchor="nw")

        for item in pending:
            if item[0] == "sys":
                _, sy, txt = item
                tw = min(cw - 40, max(120, len(txt) * 11 + 26))
                x0 = (cw - tw) // 2
                cvs.create_rectangle(x0, sy, x0 + tw, sy + 28, fill=COL_SYS_PILL, outline="")
                cvs.create_text(cw // 2, sy + 14, text=txt, fill="#FFFFFF", font=("Microsoft YaHei UI", 10))
            else:
                _, sy, bh, r, img_obj = item
                av_p = r.get("sender_avatar", "")
                if av_p and os.path.exists(av_p):
                    try:
                        pil_a = make_circle_rgba_from_path(av_p, size=38)
                    except Exception:
                        pil_a = make_initial_circle_rgba(r.get("sender_name"), size=38, online=True)
                else:
                    pil_a = make_initial_circle_rgba(r.get("sender_name"), size=34, online=True)
                aph = ImageTk.PhotoImage(pil_a)
                self._preview_img_refs.append(aph)
                cvs.create_image(14, sy + 2, image=aph, anchor="nw")

                bx0, bx1 = 60, 60 + max_bubble_w
                cvs.create_rectangle(bx0, sy, bx1, sy + bh, fill="#FFFFFF", outline="#DCE5D4", width=1)
                cy = sy + 6
                title = f"{r.get('sender_name','')} {r.get('username','')}".strip()
                cvs.create_text(bx0 + 10, cy, text=title, fill="#1E88E5", font=("Microsoft YaHei UI", 11, "bold"), anchor="nw")
                cvs.create_text(bx1 - 10, cy, text=r.get("msg_time", ""), fill="#94A3B8", font=("Microsoft YaHei UI", 10), anchor="ne")
                cy += 22
                if r.get("reply_snip"):
                    cvs.create_rectangle(bx0 + 10, cy, bx0 + 13, cy + 14, fill="#2AABEE", outline="")
                    cvs.create_text(bx0 + 18, cy + 1, text=f"回复 {r['reply_snip'][:40]}", fill="#64748B", font=("Microsoft YaHei UI", 10), anchor="nw")
                    cy += 20
                if img_obj is not None:
                    cvs.create_image(bx0 + 10, cy, image=img_obj, anchor="nw")
                    cy += img_obj.height() + 6
                if r.get("text"):
                    cvs.create_text(
                        bx0 + 10, cy, text=r["text"], fill="#0F172A",
                        font=("Microsoft YaHei UI", 11), width=max_bubble_w - 22, anchor="nw",
                    )
                else:
                    cvs.create_text(bx0 + 10, cy, text=f"[{r.get('note','媒体')}]", fill="#64748B", font=("Microsoft YaHei UI", 11), anchor="nw")

        cvs.configure(scrollregion=(0, 0, cw, total_h))

    # ==================== 复制 & 导出（极速纯表 / 双表含图） ====================
    def _copy_current_table(self):
        lines = []
        if self.current_tab == "members":
            lines.append("\t".join(["群名称", "用户名", "姓名", "头像", "个人简介", "最后发言时间", "群链接"]))
            for m in self._get_display_members():
                av = "有" if (m.get("avatar_thumb") and os.path.exists(m.get("avatar_thumb", ""))) else ""
                lines.append("\t".join([
                    str(m.get("group_name", "")), str(m.get("username", "")), str(m.get("name", "")),
                    av, str(m.get("bio", "")), str(m.get("last_time", "")), str(m.get("group_link", "")),
                ]))
        else:
            lines.append("\t".join(["群名称", "群链接", "发送时间", "发言人姓名", "用户名", "消息内容", "消息类型/备注"]))
            for r in self.filtered_messages:
                lines.append("\t".join([
                    str(r.get("group_name", "")), str(r.get("group_link", "")), str(r.get("msg_time", "")),
                    str(r.get("sender_name", "")), str(r.get("username", "")),
                    str(r.get("text", "")).replace("\n", " "), str(r.get("note", "")),
                ]))
        self.root.clipboard_clear()
        self.root.clipboard_append("\n".join(lines))
        self.log(f"已复制 {len(lines) - 1} 行到剪贴板，可直接粘贴进 WPS 表格。")

    def _export_xlsx(self, include_images=True):
        if not HAS_OPENPYXL:
            messagebox.showerror("缺少依赖", "未安装 openpyxl，请先执行：pip install openpyxl")
            return
        members = self._get_display_members()
        messages = self.filtered_messages if self.filtered_messages else self.collected_messages
        if not members and not messages:
            messagebox.showinfo("无数据", "当前没有可导出的记录。")
            return
        tag = "双表含图" if include_images else "极速纯表"
        default_name = f"TG采集_{tag}_{datetime.datetime.now().strftime('%Y%m%d_%H%M%S')}.xlsx"
        path = filedialog.asksaveasfilename(defaultextension=".xlsx", initialfile=default_name, filetypes=[("Excel 文件", "*.xlsx")])
        if not path:
            return

        try:
            if not include_images:
                # openpyxl 官方推荐大数据 write_only 模式 + 空值传 None，WPS 秒开
                wb = openpyxl.Workbook(write_only=True)
                ws_m = wb.create_sheet("群成员汇总")
                ws_m.append(["群名称", "群链接", "用户名", "姓名", "个人简介", "最后发言时间"])
                for m in members:
                    ws_m.append([
                        m.get("group_name") or None,
                        m.get("group_link") or None,
                        m.get("username") or None,
                        m.get("name") or None,
                        m.get("bio") or None,
                        m.get("last_time") or None,
                    ])
                ws_c = wb.create_sheet("聊天记录还原")
                ws_c.append(["群名称", "群链接", "发送时间", "发言人姓名", "用户名", "消息内容", "消息类型/备注"])
                for r in messages:
                    ws_c.append([
                        r.get("group_name") or None,
                        r.get("group_link") or None,
                        r.get("msg_time") or None,
                        r.get("sender_name") or None,
                        r.get("username") or None,
                        r.get("text") or None,
                        r.get("note") or None,
                    ])
                wb.save(path)
                self.log(f"极速纯表导出完成：{path}")
                messagebox.showinfo("导出成功", f"极速纯表已保存：\n{path}")
                return

            wb = openpyxl.Workbook()
            ws_c = wb.active
            ws_c.title = "聊天记录还原"
            h_fill = PatternFill("solid", fgColor="1B2838")
            h_font = Font(name="Microsoft YaHei", size=10, bold=True, color="FFFFFF")
            center_a = Alignment(horizontal="center", vertical="center", wrap_text=True)
            left_a = Alignment(horizontal="left", vertical="center", wrap_text=True)
            thin = Side(style="thin", color="D1D5DB")
            bdr = Border(left=thin, right=thin, top=thin, bottom=thin)

            c_headers = ["群名称", "群头像", "群链接", "发送时间", "发言人头像", "发言人姓名", "用户名", "消息内容", "媒体缩略图", "消息类型/备注"]
            c_widths = [18, 9, 24, 18, 9, 16, 15, 42, 16, 20]
            ws_c.append(c_headers)
            for ci, w in enumerate(c_widths, 1):
                cell = ws_c.cell(1, ci)
                cell.fill, cell.font, cell.alignment, cell.border = h_fill, h_font, center_a, bdr
                ws_c.column_dimensions[get_column_letter(ci)].width = w

            def _embed(ws, img_path, col_letter, row_idx, max_px):
                if not img_path or not os.path.exists(img_path):
                    return 0
                try:
                    im = XLImage(img_path)
                    scale = min(1.0, max_px / max(1, im.width), max_px / max(1, im.height))
                    im.width = max(16, int(im.width * scale))
                    im.height = max(16, int(im.height * scale))
                    ws.add_image(im, f"{col_letter}{row_idx}")
                    return im.height
                except Exception:
                    return 0

            for ri, r in enumerate(messages, 2):
                ws_c.append([
                    r.get("group_name") or None, None, r.get("group_link") or None,
                    r.get("msg_time") or None, None, r.get("sender_name") or None,
                    r.get("username") or None, r.get("text") or None, None, r.get("note") or None,
                ])
                rh = 36
                if r.get("is_first_in_group"):
                    rh = max(rh, _embed(ws_c, r.get("group_thumb"), "B", ri, 38) + 6)
                rh = max(rh, _embed(ws_c, r.get("sender_avatar"), "E", ri, 36) + 6)
                rh = max(rh, _embed(ws_c, r.get("media_thumb"), "I", ri, 90) + 6)
                ws_c.row_dimensions[ri].height = min(105, rh * 0.8)
                for ci in range(1, 11):
                    cell = ws_c.cell(ri, ci)
                    cell.alignment = left_a if ci == 8 else center_a
                    cell.border = bdr

            ws_m = wb.create_sheet("群成员汇总")
            m_headers = ["群名称", "群头像", "群链接", "用户名", "姓名", "头像", "个人简介", "最后发言时间"]
            m_widths = [18, 9, 24, 16, 16, 9, 34, 19]
            ws_m.append(m_headers)
            for ci, w in enumerate(m_widths, 1):
                cell = ws_m.cell(1, ci)
                cell.fill, cell.font, cell.alignment, cell.border = h_fill, h_font, center_a, bdr
                ws_m.column_dimensions[get_column_letter(ci)].width = w
            for ri, m in enumerate(members, 2):
                ws_m.append([
                    m.get("group_name") or None, None, m.get("group_link") or None,
                    m.get("username") or None, m.get("name") or None, None,
                    m.get("bio") or None, m.get("last_time") or None,
                ])
                rh = 34
                rh = max(rh, _embed(ws_m, m.get("group_thumb"), "B", ri, 34) + 6)
                rh = max(rh, _embed(ws_m, m.get("avatar_thumb"), "F", ri, 34) + 6)
                ws_m.row_dimensions[ri].height = rh * 0.85
                for ci in range(1, 9):
                    cell = ws_m.cell(ri, ci)
                    cell.alignment = center_a
                    cell.border = bdr

            wb.save(path)
            self.log(f"双表含图导出完成：{path}")
            messagebox.showinfo("导出成功", f"双表含图已保存：\n{path}")
        except Exception as e:
            self.log(f"导出失败：{type(e).__name__}: {e}")
            messagebox.showerror("导出失败", str(e))

    # ==================== 代理管理操作 ====================
    def _refresh_proxy_tree(self):
        for iid in self.proxy_tree.get_children():
            self.proxy_tree.delete(iid)
        bound = {}
        for a in self.cfg.get("accounts", []):
            pid = str(a.get("proxy_id") or "")
            if pid:
                bound[pid] = bound.get(pid, 0) + 1
        ip_cnt = {}
        for p in self.cfg.get("proxies", []):
            eip = str(p.get("exit_ip") or "").strip()
            if eip:
                ip_cnt[eip] = ip_cnt.get(eip, 0) + 1
        for p in self.cfg.get("proxies", []):
            pid = str(p.get("id"))
            eip = str(p.get("exit_ip") or "")
            st = str(p.get("status") or "未测")
            if eip and ip_cnt.get(eip, 0) > 1:
                st += " (IP重复!)"
            self.proxy_tree.insert(
                "", "end", iid=pid,
                values=(
                    p.get("name", ""), p.get("ip", ""), p.get("port", ""),
                    p.get("max_accounts", 5), bound.get(pid, 0),
                    p.get("tg_ms", "-") if p.get("tg_ms") is not None else "-",
                    eip or "-", st, p.get("note", ""),
                ),
            )
        self._update_side_stats()

    def _open_add_proxy_dialog(self):
        dlg = ctk.CTkToplevel(self.root)
        dlg.title("新增单条 SOCKS5 代理")
        dlg.geometry("360x300")
        dlg.grab_set()
        entries = {}
        for label, key, default in (
            ("名称", "name", f"日本家宽{len(self.cfg.get('proxies', [])) + 1}"),
            ("IP地址", "ip", ""), ("端口", "port", "1080"),
            ("用户名", "user", ""), ("密码", "pwd", ""), ("上限账号数", "max_accounts", "5"),
        ):
            r = tk.Frame(dlg)
            r.pack(fill="x", padx=18, pady=4)
            tk.Label(r, text=label, width=10, anchor="e").pack(side="left")
            e = ctk.CTkEntry(r, width=200, height=26)
            e.insert(0, default)
            e.pack(side="left", padx=6)
            entries[key] = e

        def _save():
            ip = entries["ip"].get().strip()
            if not ip:
                return
            try:
                port = int(entries["port"].get().strip())
                max_a = int(entries["max_accounts"].get().strip())
            except Exception:
                messagebox.showerror("错误", "端口和上限必须是数字。")
                return
            nid = str(int(time.time() * 1000))
            self.cfg.setdefault("proxies", []).append({
                "id": nid, "name": entries["name"].get().strip() or ip,
                "ip": ip, "port": port, "user": entries["user"].get().strip(),
                "pwd": entries["pwd"].get().strip(), "max_accounts": max_a,
                "enabled": True, "in_pool": True, "tg_ms": None, "exit_ip": "",
                "status": "未测", "note": "",
            })
            self._save_config()
            self._refresh_proxy_tree()
            dlg.destroy()

        ctk.CTkButton(dlg, text="保存", width=120, fg_color="#2AABEE", command=_save).pack(pady=10)

    def _open_batch_import_proxy(self):
        dlg = ctk.CTkToplevel(self.root)
        dlg.title("批量导入 SOCKS5 代理（每行一条）")
        dlg.geometry("480x320")
        dlg.grab_set()
        tk.Label(dlg, text="格式：ip:port:user:pwd  或  ip:port:user:pwd:名称", font=("Microsoft YaHei UI", 10)).pack(anchor="w", padx=14, pady=(10, 4))
        tb = tk.Text(dlg, height=11, font=("Consolas", 10))
        tb.pack(fill="both", expand=True, padx=14, pady=4)

        def _imp():
            lines = [ln.strip() for ln in tb.get("1.0", "end").splitlines() if ln.strip()]
            added = 0
            for ln in lines:
                parts = ln.split(":")
                if len(parts) < 2:
                    continue
                ip = parts[0].strip()
                try:
                    port = int(parts[1].strip())
                except Exception:
                    continue
                user = parts[2].strip() if len(parts) >= 3 else ""
                pwd = parts[3].strip() if len(parts) >= 4 else ""
                nm = parts[4].strip() if len(parts) >= 5 else f"家宽{len(self.cfg.get('proxies', [])) + 1}"
                self.cfg.setdefault("proxies", []).append({
                    "id": f"{int(time.time() * 1000)}_{added}",
                    "name": nm, "ip": ip, "port": port, "user": user, "pwd": pwd,
                    "max_accounts": 5, "enabled": True, "in_pool": True,
                    "tg_ms": None, "exit_ip": "", "status": "未测", "note": "",
                })
                added += 1
            self._save_config()
            self._refresh_proxy_tree()
            dlg.destroy()
            self.log(f"已批量导入 {added} 条代理。")

        ctk.CTkButton(dlg, text="导入并保存", width=130, fg_color="#2AABEE", command=_imp).pack(pady=8)

    def _delete_selected_proxy(self):
        sel = self.proxy_tree.selection()
        if not sel:
            return
        if not messagebox.askyesno("确认删除", f"确定删除选中的 {len(sel)} 条代理吗？"):
            return
        self.cfg["proxies"] = [p for p in self.cfg.get("proxies", []) if str(p.get("id")) not in sel]
        self._save_config()
        self._refresh_proxy_tree()

    def _test_all_proxies(self):
        proxies = self.cfg.get("proxies", [])
        if not proxies:
            return
        self.log(f"开始极速并发测速 {len(proxies)} 条代理（连接 api.telegram.org:443）…")

        async def _go():
            for p in proxies:
                p["status"] = "测速中…"
            self.ui(self._refresh_proxy_tree)
            res_list = await asyncio.gather(*(test_proxy_async(p) for p in proxies))
            for p, res in zip(proxies, res_list):
                p["tg_ms"] = res["tg_ms"]
                p["exit_ip"] = res["exit_ip"]
                p["status"] = res["status"]
            self._save_config()
            self.ui(self._refresh_proxy_tree)
            self.ui(self.log, "代理测速完成。")

        self.run_coro(_go())

    def _on_close(self):
        self._save_sashes_now()
        self.stop_event.set()
        for c in list(self.clients.values()):
            try:
                self.run_coro(c.disconnect())
            except Exception:
                pass
        try:
            self.loop.call_soon_threadsafe(self.loop.stop)
        except Exception:
            pass
        self.root.destroy()


if __name__ == "__main__":
    app = TGCollectorV4()
    app.root.mainloop()
