# @APPLY500:PY:START
try:
    import bot_runtime_500 as _runtime_500
except Exception:
    _runtime_500 = None
# @APPLY500:PY:END

import telebot
import json
import gzip
import fcntl as _bc_fcntl
import io
import re as _re_bc
import sqlite3 as _sqlite3_v837
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, as_completed
from PIL import Image, ImageDraw, ImageFont, ImageFilter
import os
import math
from decimal import Decimal, ROUND_FLOOR, ROUND_HALF_UP
import time
import random
import secrets
import hmac
import hashlib
import threading
import html
import traceback
from collections import deque
import tempfile
import signal
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import parse_qsl
import urllib.request
from telebot.types import LabeledPrice, InlineKeyboardMarkup, InlineKeyboardButton

BOT_TOKEN = str(os.environ.get("BOT_TOKEN") or "").strip()
if not BOT_TOKEN:
    print("FATAL: BOT_TOKEN env var is empty", flush=True)
    raise SystemExit(1)
ADMIN_ID = int(os.environ.get("ADMIN_ID", "8834515141") or 8834515141)
APP_SHORT_NAME = "app"
BOT_USERNAME = "MishkaRunGame_bot"
PUBLIC_URL = os.environ.get("PUBLIC_URL", "https://mishka-pass-mishka-pass.mia0.amvera.tech").rstrip("/")

TOPUP_MIN = 1
TOPUP_MAX = 500
WD_MIN = 50
WD_MAX = 1000
SEASON_PRIZES = [50, 15, 10, 5, 5, 3, 3, 3, 3, 3]

ARENA_MIN = 10
ARENA_MAX = 500
ARENA_WAIT = 20
ARENA_SHOW = 7
ARENA_FEE = 0.05
ARENA_MAXP = 4

bot = telebot.TeleBot(BOT_TOKEN)

PLAYERS_FILE = "/data/players.json"
REQUESTS_FILE = "/data/requests.json"
SEASON_FILE = "/data/season.json"
PROMOS_FILE = "/data/promos.json"
RESET_FILE = "/data/reset_flag.json"
WD_HISTORY_FILE = "/data/wd_history.json"
WD_HISTORY = []

PLAYERS = {}
REQUESTS = []
SEASON = {"num": "", "paid": False}
PROMOS = {}
LOCK = threading.RLock()
ONLINE_SEC = 180

AVATAR_IDS = ["snow", "star", "bear", "gift", "rocket", "crown", "fire", "gem", "santa", "tree"]
VALID_THEMES = ("cosmos", "winter", "neon")

CRASH_EPOCH = 1767225600000
CRASH_BET_MS = 10000
CRASH_AUTO_MAX = 24.99
CRASH_MIN_AMT = 1
CRASH_MAX_AMT = 500
CRASH_BETS = {}

TOWER_FLOORS = 9
TOWER_BET_MIN = 1
TOWER_BET_MAX = 500
TOWER_EDGE = 0.15
TOWER_MULTS = [2.55, 7.65, 22.95, 68.85, 206.55, 619.65, 1858.95, 5576.85, 16730.55]
TOWER_STATE_FILE = "/data/tower_state.json"
TOWER_LOG_FILE = "/data/tower_log.jsonl"
TOWER_GAMES = {}
# ===== АПГРЕЙД v2 =====

def _upg_item_meta(gid):
    g_str = str(gid or "")
    if g_str in UPGRADE_GIFTS:
        info = UPGRADE_GIFTS[g_str]
        return {
            "gid": g_str,
            "name": info["name"],
            "emoji": info["emoji"],
            "price": int(info["price"]),
        }
    if g_str in GIFT_CATALOG:
        info = GIFT_CATALOG[g_str]
        return {
            "gid": g_str,
            "name": info["name"],
            "emoji": "🎁",
            "price": int(info["price"]),
        }
    mg = next(
        (x for x in (GIFT_MARKET.get("list") or []) if x["id"] == g_str or "tg_" + x["id"] == g_str),
        None,
    )
    if mg:
        return {
            "gid": g_str,
            "name": mg.get("name") or _gift_display_name(mg["id"]),
            "emoji": "🎁",
            "price": int(mg["price"]),
        }
    return {"gid": g_str, "name": _gift_display_name(g_str), "emoji": "🎁", "price": 0}


def _inv_norm_list(raw_inv):
    out = []
    for idx, it in enumerate(raw_inv or []):
        if isinstance(it, dict):
            gid = str(it.get("gid") or it.get("id") or "")
            if not gid:
                continue
            meta = _upg_item_meta(gid)
            uid_val = str(it.get("uid") or f"legacy_{idx}_{gid}")
            out.append({
                "uid": uid_val,
                "gid": gid,
                "name": str(it.get("name") or meta["name"]),
                "emoji": str(it.get("emoji") or meta["emoji"]),
                "price": int(it.get("price") or meta["price"]),
            })
        elif it:
            gid = str(it)
            meta = _upg_item_meta(gid)
            out.append({
                "uid": f"legacy_{idx}_{gid}",
                "gid": gid,
                "name": meta["name"],
                "emoji": meta["emoji"],
                "price": int(meta["price"]),
            })
    return out


def _inv_add_item(player_rec, gid):
    norm = _inv_norm_list(player_rec.get("inv", []))
    meta = _upg_item_meta(gid)
    item = {
        "uid": f"g_{int(time.time() * 1000)}_{secrets.token_hex(4)}",
        "gid": meta["gid"],
        "name": meta["name"],
        "emoji": meta["emoji"],
        "price": int(meta["price"]),
    }
    norm.append(item)
    player_rec["inv"] = norm
    return item


def _inv_pop_item(player_rec, item_uid="", gid="", index=None):
    norm = _inv_norm_list(player_rec.get("inv", []))
    picked_idx = -1
    if item_uid:
        for i, it in enumerate(norm):
            if it["uid"] == str(item_uid):
                picked_idx = i
                break
    if picked_idx < 0 and not item_uid and index is not None:
        try:
            idx_int = int(index)
            if 0 <= idx_int < len(norm) and (not gid or norm[idx_int]["gid"] == str(gid)):
                picked_idx = idx_int
        except Exception:
            pass
    if picked_idx < 0 and gid:
        for i, it in enumerate(norm):
            if it["gid"] == str(gid):
                picked_idx = i
                break
    if picked_idx < 0:
        player_rec["inv"] = norm
        return None
    picked = norm.pop(picked_idx)
    player_rec["inv"] = norm
    return picked


def _upg_clean_cseed(raw):
    s = "".join(ch for ch in str(raw or "") if ch.isalnum() or ch in "-_")
    return s[:32] or "default"

def _upg_next_seed(player_rec):
    pending = str(player_rec.get("upgPendingSeed") or "")
    if len(pending) != 32:
        pending = secrets.token_hex(16)
        player_rec["upgPendingSeed"] = pending
    return pending, hashlib.sha256(pending.encode()).hexdigest()

def _upg_stats_norm(player_rec):
    st = player_rec.get("upgStats")
    if not isinstance(st, dict):
        st = {}
    out = {
        "rolls": int(st.get("rolls", 0) or 0),
        "wins": int(st.get("wins", 0) or 0),
        "wagered": int(st.get("wagered", 0) or 0),
        "wonValue": int(st.get("wonValue", 0) or 0),
        "bestMult": round(float(st.get("bestMult", 0) or 0), 2),
        "streak": int(st.get("streak", 0) or 0),
        "maxStreak": int(st.get("maxStreak", 0) or 0),
    }
    out["netProfit"] = int(out["wonValue"] - out["wagered"])
    out["roi"] = round((out["netProfit"] * 100.0) / out["wagered"], 1) if out["wagered"] > 0 else 0.0
    player_rec["upgStats"] = out
    return out

UPG_MIN = 1
UPG_MAX = 1000000
UPG_EDGE = 0.92
UPGRADE_GIFTS = {
    "5170233102089322756": {"name": "Мишка 🧸",      "price": 15,  "emoji": "🧸"},
    "5170145012310081615": {"name": "Сердечко 💝",   "price": 15,  "emoji": "💝"},
    "5168103777563050263": {"name": "Роза 🌹",       "price": 25,  "emoji": "🌹"},
    "5170250947678437525": {"name": "Подарок 🎁",    "price": 25,  "emoji": "🎁"},
    "5170144170496491616": {"name": "Торт 🎂",       "price": 50,  "emoji": "🎂"},
    "6028601630662853006": {"name": "Шампанское 🍾", "price": 50,  "emoji": "🍾"},
    "5170314324215857265": {"name": "Букет 💐",      "price": 50,  "emoji": "💐"},
    "5170564780938756245": {"name": "Ракета 🚀",     "price": 50,  "emoji": "🚀"},
    "5170690322832818290": {"name": "Кольцо 💍",     "price": 100, "emoji": "💍"},
    "5168043875654172773": {"name": "Кубок 🏆",      "price": 100, "emoji": "🏆"},
    "5170521118301225164": {"name": "Бриллиант 💎",  "price": 100, "emoji": "💎"},
}
GIFT_CATALOG = {
    "tg15": {"name": "Мишка", "price": 15},
    "tg25": {"name": "Подарочек", "price": 25},
    "tg50": {"name": "Ёлочка", "price": 50},
    "tg75": {"name": "Снеговик", "price": 75},
    "tg100": {"name": "Мишка XL", "price": 100},
    "tg150": {"name": "Ракета", "price": 150},
    "tg250": {"name": "Корона зимы", "price": 250},
    "tg500": {"name": "Легенда трасс", "price": 500},
}

GIFT_MARKUP = 1.0
GIFT_MARKET = {"list": [], "ts": 0}
GIFT_MARKET_LOCK = threading.Lock()
GIFT_NAMES = {"m": {}, "ts": 0}


GIFT_NAME_MAP = {
    "5170145012310081615": "Сердечко 💝",
    "5170233102089322756": "Мишка 🧸",
    "5170250947678437525": "Подарок 🎁",
    "5168103777563050263": "Роза 🌹",
    "5170144170496491616": "Торт 🎂",
    "5170314324215857265": "Букет 💐",
    "5170564780938756245": "Ракета 🚀",
    "5168043875654172773": "Кубок 🏆",
    "5170690322832818290": "Кольцо 💍",
    "5170521118301225164": "Бриллиант 💎",
    "6028601630662853006": "Шампанское 🍾",
    "6046178578163303744": "Торт 🎂",
    "5992502615223568003": "Мишка 🧸",
}


def _gift_display_name(gid):
    gid = str(gid)
    info = _gift_names().get(gid)
    if info and info.get("name"):
        return info["name"]
    return GIFT_NAME_MAP.get(gid, "Новогодний мишка 🧸")


def _gift_names():
    now = time.time()
    if GIFT_NAMES["m"] and now - GIFT_NAMES["ts"] < 86400:
        return GIFT_NAMES["m"]
    m = {gid: {"name": nm, "sn": ""} for gid, nm in GIFT_NAME_MAP.items()}
    for url in ("https://cdn.jsdelivr.net/gh/ssamy2/TG_Photos@main/Gifts_Details.json",
                "https://cdn.jsdelivr.net/gh/ssamy2/TelegramGiftsAssests@main/Gifts_Details.json"):
        try:
            req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"})
            with urllib.request.urlopen(req, timeout=4) as resp:
                data = json.loads(resp.read().decode("utf-8"))
            items = []
            if isinstance(data, dict):
                items = (data.get("unupgraded") or []) + (data.get("upgraded") or [])
            elif isinstance(data, list):
                items = data
            for it in items:
                try:
                    full = it.get("full_name") or ""
                    sn = it.get("short_name") or ""
                    for gid in (it.get("id"), it.get("regular_id")):
                        gid = str(gid or "").strip()
                        if gid and gid not in GIFT_NAME_MAP and gid not in m:
                            m[gid] = {"name": full or "Подарок", "sn": sn}
                except Exception:
                    continue
        except Exception as e:
            print("gift names error:", url, e)
    GIFT_NAMES["m"] = m
    GIFT_NAMES["ts"] = now
    return m


def _tg_api(method, payload=None):
    url = "https://api.telegram.org/bot" + BOT_TOKEN + "/" + method
    data = json.dumps(payload).encode("utf-8") if payload is not None else None
    req = urllib.request.Request(url, data=data, headers={"Content-Type": "application/json"})
    with urllib.request.urlopen(req, timeout=15) as resp:
        return json.loads(resp.read().decode("utf-8"))

GIFT_IMG_DIR = "/data/gift_imgs"
try:
    os.makedirs(GIFT_IMG_DIR, exist_ok=True)
except Exception:
    pass



# @GHA_GIFTS_LIVE_PY:START
import asyncio as _gha_aio
import gzip as _gha_gzip
import re as _gha_re

_GHA_NFT_LIST_CACHE = {}
_GHA_NFT_META_CACHE = {}
_GHA_TG_FILE_CACHE = {}
_GHA_MT_LOOP = None
_GHA_MT_CLIENT = None
_GHA_MT_LOCK = threading.Lock()

def _gha_hex_color(val, fallback):
    try:
        return f"#{int(val) & 0xFFFFFF:06x}"
    except Exception:
        return fallback

def _gha_ensure_mtproto():
    global _GHA_MT_LOOP, _GHA_MT_CLIENT
    try:
        api_id = int(str(os.environ.get("TG_API_ID", "0") or "0").strip() or 0)
        api_hash = str(os.environ.get("TG_API_HASH", "") or "").strip()
        sess_str = str(os.environ.get("TG_SESSION", "") or "").strip()
    except Exception:
        return None, None
    if not (api_id and api_hash and sess_str):
        return None, None
    with _GHA_MT_LOCK:
        if _GHA_MT_CLIENT is not None and _GHA_MT_LOOP is not None and _GHA_MT_LOOP.is_running():
            return _GHA_MT_LOOP, _GHA_MT_CLIENT
        try:
            from telethon import TelegramClient
            from telethon.sessions import StringSession
        except Exception as imp_err:
            print("telethon unavailable:", imp_err, flush=True)
            return None, None
        loop = _gha_aio.new_event_loop()
        ready = threading.Event()
        holder = {}
        def _runner():
            try:
                _gha_aio.set_event_loop(loop)
                client = TelegramClient(StringSession(sess_str), api_id, api_hash, loop=loop)
                async def _boot():
                    try:
                        await client.connect()
                        holder["client"] = client
                    except Exception as conn_err:
                        print("mtproto connect error:", conn_err, flush=True)
                    finally:
                        ready.set()
                loop.create_task(_boot())
                loop.run_forever()
            except Exception as run_err:
                print("mtproto loop error:", run_err, flush=True)
                ready.set()
        threading.Thread(target=_runner, daemon=True).start()
        ready.wait(timeout=8.0)
        _GHA_MT_LOOP = loop
        _GHA_MT_CLIENT = holder.get("client")
        return _GHA_MT_LOOP, _GHA_MT_CLIENT

def _gha_download_tg_file(fid):
    clean = str(fid or "").strip()
    if not clean or len(clean) > 180:
        return b""
    cached = _GHA_TG_FILE_CACHE.get(clean)
    if cached:
        return cached
    try:
        finfo = bot.get_file(clean)
        raw = bot.download_file(finfo.file_path)
        if raw:
            if len(_GHA_TG_FILE_CACHE) > 160:
                _GHA_TG_FILE_CACHE.clear()
            _GHA_TG_FILE_CACHE[clean] = raw
        return raw or b""
    except Exception:
        return b""

def _gha_stars_from_resell(gift_obj):
    if bool(getattr(gift_obj, "resell_ton_only", False)):
        return 0
    amounts = getattr(gift_obj, "resell_amount", None) or []
    for amt in amounts:
        cls_name = amt.__class__.__name__
        if cls_name == "StarsAmount":
            val = int(getattr(amt, "amount", 0) or 0)
            if val > 0:
                return val
    return 0

def _gha_map_unique_gift(g, fallback_slug=""):
    slug = str(getattr(g, "slug", "") or "").strip().lower()
    num = int(getattr(g, "num", 0) or 0)
    if not slug:
        base_slug = "".join(ch for ch in str(fallback_slug or "").lower() if ch.isalnum())
        slug = f"{base_slug}-{num}" if base_slug and num > 0 else ""
    price = _gha_stars_from_resell(g)
    if not slug or price <= 0:
        return None
    clean_col = slug.rsplit("-", 1)[0] if "-" in slug else slug
    model, model_pct = "", ""
    backdrop, backdrop_pct = "", ""
    symbol, symbol_pct = "", ""
    bg1, bg2 = "#1e3a5f", "#0f172a"
    for attr in (getattr(g, "attributes", None) or []):
        kind = attr.__class__.__name__
        nm = str(getattr(attr, "name", "") or "")
        pm = getattr(attr, "rarity_permille", None)
        pct = f"{pm / 10:.1f}%" if pm is not None else ""
        if hasattr(attr, "center_color") or "Backdrop" in kind:
            backdrop, backdrop_pct = nm, pct
            bg1 = _gha_hex_color(getattr(attr, "center_color", None), bg1)
            bg2 = _gha_hex_color(getattr(attr, "edge_color", None), bg2)
        elif "Pattern" in kind or "Symbol" in kind:
            symbol, symbol_pct = nm, pct
        elif "Model" in kind:
            model, model_pct = nm, pct
    avail = int(getattr(g, "availability_issued", 0) or 0)
    total = int(getattr(g, "availability_total", 0) or 0)
    issued = f"{avail} / {total}" if total > 0 else ""
    owner = str(getattr(g, "owner_name", "") or getattr(g, "owner_address", "") or "")
    frag_cdn = "https://" + "nft." + "fragment.com" + "/gift/" + slug
    item = {
        "slug": clean_col,
        "num": num,
        "id": slug,
        "owner": owner,
        "model": model,
        "modelPct": model_pct,
        "backdrop": backdrop,
        "backdropPct": backdrop_pct,
        "symbol": symbol,
        "symbolPct": symbol_pct,
        "issued": issued,
        "bg1": bg1,
        "bg2": bg2,
        "price": price,
        "lottie": "/api/nft_lottie?id=" + slug,
        "img": "/api/nft_img?id=" + slug,
    }
    _GHA_NFT_META_CACHE[slug] = {"ts": time.time(), "data": item}
    return item

_GHA_SLUG_TO_GID = {}

def _gha_resolve_gid_by_slug(slug):
    clean = "".join(ch for ch in str(slug or "").lower() if ch.isalnum())
    if not clean:
        return 0
    if _GHA_SLUG_TO_GID:
        return int(_GHA_SLUG_TO_GID.get(clean, 0) or 0)
    try:
        url = "https://" + "cdn.jsdelivr.net" + "/gh/ssamy2/TG_Photos@main/Gifts_Details.json"
        req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"})
        with urllib.request.urlopen(req, timeout=6) as resp:
            jj = json.loads(resp.read().decode("utf-8"))
        for bucket in ("upgraded", "unupgraded"):
            for it in (jj.get(bucket) or []):
                sn = "".join(ch for ch in str(it.get("short_name") or it.get("full_name") or "").lower() if ch.isalnum())
                raw_id = str(it.get("regular_id") or it.get("id") or "").strip()
                if sn and raw_id.isdigit():
                    _GHA_SLUG_TO_GID[sn] = int(raw_id)
    except Exception as exc:
        print("slug map error:", exc)
    return int(_GHA_SLUG_TO_GID.get(clean, 0) or 0)

def _gha_fetch_resale_page(gift_id, slug="", offset="", sort_asc=True):
    raw_gid = str(gift_id or "").strip()
    gid_int = int(raw_gid) if raw_gid.isdigit() else 0
    if gid_int <= 0 and slug:
        gid_int = _gha_resolve_gid_by_slug(slug)
    off_str = str(offset or "")
    cache_key = f"v2:{gid_int}:{off_str}:{1 if sort_asc else 0}"
    now = time.time()
    cached = _GHA_NFT_LIST_CACHE.get(cache_key)
    if cached and now - cached["ts"] < 5.0:
        return cached["payload"]
    loop, client = _gha_ensure_mtproto()
    if not (loop and client and gid_int > 0):
        return {"items": [], "nextOffset": "", "count": 0, "needSession": True, "err": f"no_mtproto_or_gid:{gid_int}"}
    from telethon import functions

    async def _call():
        try:
            return await client(functions.payments.GetResaleStarGiftsRequest(
                gift_id=gid_int,
                offset=off_str,
                sort_by_price=bool(sort_asc),
                stars_only=True,
                attributes_hash=0,
                limit=24,
            ))
        except TypeError:
            return await client(functions.payments.GetResaleStarGiftsRequest(
                gift_id=gid_int,
                offset=off_str,
                sort_by_price=bool(sort_asc),
                attributes_hash=0,
                limit=24,
            ))

    try:
        fut = _gha_aio.run_coroutine_threadsafe(_call(), loop)
        res = fut.result(timeout=7.0)
        items = []
        for g in (getattr(res, "gifts", None) or []):
            mapped = _gha_map_unique_gift(g, fallback_slug=slug)
            if mapped:
                items.append(mapped)
        payload = {
            "items": items,
            "nextOffset": str(getattr(res, "next_offset", "") or ""),
            "count": int(getattr(res, "count", len(items)) or len(items)),
            "needSession": False,
        }
        _GHA_NFT_LIST_CACHE[cache_key] = {"ts": now, "payload": payload}
        return payload
    except Exception as exc:
        print("resale fetch error:", exc)
        return {"items": [], "nextOffset": "", "count": 0, "needSession": False, "err": str(exc)[:140]}

def _gha_enrich_nft_meta(slug, num, fallback_price=0):
    key = f"{slug}-{int(num)}"
    cached = _GHA_NFT_META_CACHE.get(key)
    if cached and cached.get("data"):
        return dict(cached["data"])
    if int(fallback_price or 0) > 0:
        return {"slug": slug, "num": int(num), "id": key, "price": int(fallback_price), "backdrop": "", "model": ""}
    return None
# @GHA_GIFTS_LIVE_PY:END






def refresh_gift_market(force=False):
    try:
        with GIFT_MARKET_LOCK:
            now = time.time()
            if not force and GIFT_MARKET["list"] and now - GIFT_MARKET["ts"] < 5.0:
                return GIFT_MARKET["list"]
            res = _tg_api("getAvailableGifts")
            if not res.get("ok"):
                raise RuntimeError(str(res.get("description")))
            lst = []
            for g in res.get("result", {}).get("gifts", []) or []:
                try:
                    st = g.get("sticker") or {}
                    th = st.get("thumbnail") or {}
                    _tot_g = int(g.get("total_count", 0) or 0)
                    _rem_g = int(g.get("remaining_count", 0) or 0)
                    if int(g.get("star_count", 0) or 0) <= 0:
                        continue
                    if _tot_g > 0 and _rem_g <= 0:
                        continue
                    lst.append({
                        "id": str(g.get("id")),
                        "tg": int(g.get("star_count", 0)),
                        "left": int(g.get("remaining_count", 0) or 0),
                        "total": int(g.get("total_count", 0) or 0),
                        "price": int(math.ceil(int(g.get("star_count", 0)) * GIFT_MARKUP)),
                        "tfid": th.get("file_id") or "",
                        "tuid": th.get("file_unique_id") or "",
                        "sfid": st.get("file_id") or "",
                        "suid": st.get("file_unique_id") or "",
                    })
                except Exception:
                    continue
            lst.sort(key=lambda x: x["tg"])
            for x in lst:
                x["img"] = "https://cdn.jsdelivr.net/gh/ssamy2/TG_Photos@main/webp/by_id/" + x["id"] + ".webp"
        nm = _gift_names()
        with GIFT_MARKET_LOCK:
            for x in lst:
                info = nm.get(x["id"])
                if info:
                    x["name"] = info["name"]
            if lst:
                GIFT_MARKET["list"] = lst
                GIFT_MARKET["ts"] = time.time()
            return GIFT_MARKET["list"]
    except Exception as e:
        print("gift market error:", e)
        return GIFT_MARKET["list"]


def send_real_gift(uid, gid):
    try:
        r = _tg_api("sendGift", {"gift_id": gid, "user_chat_id": int(uid),
                                 "text": "От @MishkaRunGame_bot ❤️"})
        return bool(r.get("ok"))
    except Exception as e:
        print("send_gift error:", e)
        return False


ARENA = {"round": None, "last": None, "n": 0}


def load_json(path, default):
    try:
        with open(path, "r", encoding="utf-8") as f:
            return json.load(f)
    except Exception:
        return default


def save_json(path, obj):
    tmp = ""
    try:
        d = os.path.dirname(path) or "."
        os.makedirs(d, exist_ok=True)
        raw = json.dumps(obj, ensure_ascii=False)
        fd, tmp = tempfile.mkstemp(prefix=".tmp_", suffix=".json", dir=d)
        with os.fdopen(fd, "w", encoding="utf-8") as f:
            f.write(raw)
            f.flush()
            os.fsync(f.fileno())
        os.replace(tmp, path)
    except Exception as e:
        print("save error:", path, e)
        if tmp and os.path.exists(tmp):
            try:
                os.remove(tmp)
            except Exception:
                pass
        

# ===== ПРЯМОЙ ЭФИР · ГЕНЕРАТОР КАРТОЧЕК ВЫИГРЫШЕЙ (MISHKA LIVE ULTRA HD) =====

WIN_FEED_FILE = "/data/feed.json"
WIN_FEED = {"id": 0, "title": ""}
FEED_MIN_WIN = 1
LIVE_WINS_FILE = "/data/live_wins.json"
LIVE_WINS = load_json(LIVE_WINS_FILE, [])

def push_live_win(kind, label, icon, uid="", mode=""):
    try:
        now = time.time()
        with LOCK:
            p = PLAYERS.get(str(uid)) or {}
            who = "Стример" if p.get("hideNick") else (p.get("name") or "Игрок")
            rec = {
                "id": f"{int(now * 1000)}_{random.randint(100, 999)}",
                "kind": kind,
                "label": str(label),
                "icon": str(icon),
                "who": str(who)[:16],
                "mode": str(mode or kind)[:18],
                "ts": now,
            }
            if LIVE_WINS:
                prev = LIVE_WINS[-1]
                if (
                    prev.get("kind") == rec["kind"]
                    and prev.get("label") == rec["label"]
                    and prev.get("who") == rec["who"]
                    and (now - float(prev.get("ts", 0) or 0)) < 3.0
                ):
                    return
            LIVE_WINS.append(rec)
            if len(LIVE_WINS) > 20:
                LIVE_WINS[:] = LIVE_WINS[-20:]
            save_json(LIVE_WINS_FILE, LIVE_WINS)
    except Exception as e:
        print("push_live_win error:", e)

_FONT_CACHE = {}

def _ensure_fonts():
    os.makedirs("/data", exist_ok=True)
    import glob
    for kind, dest in (("Bold", "/data/Inter-Bold.ttf"), ("Regular", "/data/Inter-Regular.ttf")):
        if os.path.exists(dest) and os.path.getsize(dest) > 50000:
            continue
        pattern = "DejaVuSans-Bold.ttf" if kind == "Bold" else "DejaVuSans.ttf"
        found = glob.glob("/usr/share/fonts/**/" + pattern, recursive=True) + glob.glob("/usr/local/lib/**/" + pattern, recursive=True)
        if found:
            with open(found[0], "rb") as src, open(dest, "wb") as dst:
                dst.write(src.read())

def _get_font(size, bold=False):
    key = (size, bold)
    if key in _FONT_CACHE:
        return _FONT_CACHE[key]
    pil_dir = os.path.dirname(ImageFont.__file__)
    paths = [
        "/data/Inter-Bold.ttf" if bold else "/data/Inter-Regular.ttf",
        "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf" if bold else "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf",
        "/usr/share/fonts/truetype/liberation/LiberationSans-Bold.ttf" if bold else "/usr/share/fonts/truetype/liberation/LiberationSans-Regular.ttf",
        os.path.join(pil_dir, "DejaVuSans-Bold.ttf" if bold else "DejaVuSans.ttf"),
    ]
    for p in paths:
        if os.path.exists(p):
            try:
                fnt = ImageFont.truetype(p, size)
                _FONT_CACHE[key] = fnt
                return fnt
            except Exception:
                pass
    try:
        fnt = ImageFont.load_default(size=size)
    except Exception:
        fnt = ImageFont.load_default()
    _FONT_CACHE[key] = fnt
    return fnt

def _draw_star(draw, cx, cy, r_outer, r_inner, fill):
    pts = []
    for i in range(10):
        angle = math.radians(i * 36 - 90)
        r = r_outer if i % 2 == 0 else r_inner
        pts.append((cx + r * math.cos(angle), cy + r * math.sin(angle)))
    draw.polygon(pts, fill=fill)

def _draw_bear_badge(draw, x, y, size=96):
    draw.ellipse([x, y, x + size, y + size], fill="#1e3a8a", outline="#38bdf8", width=4)
    r_ear = int(size * 0.16)
    draw.ellipse([x + 12, y + 8, x + 12 + r_ear * 2, y + 8 + r_ear * 2], fill="#78350f")
    draw.ellipse([x + size - 12 - r_ear * 2, y + 8, x + size - 12, y + 8 + r_ear * 2], fill="#78350f")
    pad = int(size * 0.18)
    draw.ellipse([x + pad, y + pad + 4, x + size - pad, y + size - pad + 4], fill="#b45309")
    draw.ellipse([x + size * 0.32, y + size * 0.48, x + size * 0.68, y + size * 0.76], fill="#fde68a")
    draw.ellipse([x + size * 0.34, y + size * 0.38, x + size * 0.42, y + size * 0.46], fill="#0f172a")
    draw.ellipse([x + size * 0.58, y + size * 0.38, x + size * 0.66, y + size * 0.46], fill="#0f172a")
    draw.ellipse([x + size * 0.45, y + size * 0.52, x + size * 0.55, y + size * 0.60], fill="#0f172a")

def _render_live_card(mode_key, mode_title, player_name, sub_status, bet, mult, win, stat3_label, stat3_val, meta=None):
    meta = meta or {}
    S = 2
    W, H = 800 * S, 620 * S

    # Насыщенный глубокий градиент фона
    img = Image.new("RGB", (W, H), "#070b14")
    draw = ImageDraw.Draw(img)
    for row in range(H):
        t = row / H
        r = int(9 + t * 10)
        g = int(15 + t * 14)
        b = int(34 + t * 24)
        draw.line([(0, row), (W, row)], fill=(r, g, b))

    # 1. Внешняя карточка в зимней золотой рамке со снежинками
    draw.rounded_rectangle([14 * S, 14 * S, W - 14 * S, H - 14 * S], radius=34 * S, fill="#091a19", outline="#fde047", width=3 * S)
    for sx, sy in ((180, 48), (340, 32), (510, 56), (690, 44), (740, 128), (62, 134)):
        _draw_star(draw, sx * S, sy * S, 7 * S, 3 * S, "#e0f2fe")

    # 2. Шапка с праздничной ёлкой
    _draw_bear_badge(draw, 38 * S, 30 * S, 52 * S)
    draw.polygon([(112 * S, 34 * S), (100 * S, 72 * S), (124 * S, 72 * S)], fill="#10b981")
    _draw_star(draw, 112 * S, 32 * S, 7 * S, 3 * S, "#fde047")
    f_brand = _get_font(32 * S, bold=True)
    draw.text((134 * S, 38 * S), "Mishka Game · 2027", fill="#fef9c3", font=f_brand)

    badge_colors = {
        "crash": "#0284c7", "tower": "#7c3aed", "arena": "#e11d48",
        "case": "#ea580c", "upgrade": "#059669", "dice": "#4f46e5"
    }
    b_col = badge_colors.get(mode_key, "#0284c7")
    f_badge = _get_font(22 * S, bold=True)
    bw = draw.textlength(mode_title, font=f_badge) + 52 * S
    draw.rounded_rectangle([W - 38 * S - bw, 34 * S, W - 38 * S, 80 * S], radius=23 * S, fill=b_col)
    draw.text((W - 38 * S - bw + 26 * S, 43 * S), mode_title, fill="#ffffff", font=f_badge)

    # 3. Центральное окно графика
    gx1, gy1, gx2, gy2 = 38 * S, 104 * S, W - 38 * S, 372 * S
    draw.rounded_rectangle([gx1, gy1, gx2, gy2], radius=26 * S, fill="#080f20", outline="#1e293b", width=2 * S)

    # Сетка
    for gy in range(gy1 + 45 * S, gy2, 45 * S):
        draw.line([(gx1 + 18 * S, gy), (gx2 - 18 * S, gy)], fill="#131f3a", width=2)
    for gx in range(gx1 + 65 * S, gx2, 65 * S):
        draw.line([(gx, gy1 + 18 * S), (gx, gy2 - 18 * S)], fill="#131f3a", width=2)

    f_grid = _get_font(17 * S, bold=True)
    f_pill = _get_font(26 * S, bold=True)

    if mode_key in ("crash", "tower"):
        m_val = max(1.01, float(mult))
        if m_val <= 2.0:
            top_scale = 2.0
        elif m_val <= 5.0:
            top_scale = 5.0
        elif m_val <= 15.0:
            top_scale = 15.0
        else:
            top_scale = 25.0

        if m_val <= 1.50:
            line_col, glow_col = "#94a3b8", "#475569"
        elif m_val <= 2.00:
            line_col, glow_col = "#38bdf8", "#0284c7"
        elif m_val <= 4.00:
            line_col, glow_col = "#22d3ee", "#0891b2"
        elif m_val <= 6.00:
            line_col, glow_col = "#4ade80", "#16a34a"
        elif m_val <= 8.00:
            line_col, glow_col = "#a3e635", "#65a30d"
        elif m_val <= 10.00:
            line_col, glow_col = "#facc15", "#ca8a04"
        elif m_val <= 12.50:
            line_col, glow_col = "#fbbf24", "#d97706"
        elif m_val <= 15.00:
            line_col, glow_col = "#fb923c", "#ea580c"
        elif m_val <= 17.50:
            line_col, glow_col = "#f87171", "#dc2626"
        elif m_val <= 20.00:
            line_col, glow_col = "#f43f5e", "#be123c"
        elif m_val <= 22.49:
            line_col, glow_col = "#c084fc", "#7e22ce"
        else:
            line_col, glow_col = "#e879f9", "#a21caf"

        mid_scale = 1.0 + (top_scale - 1.0) / 2.0
        mid_lbl = f"×{mid_scale:.1f}".rstrip("0").rstrip(".").replace(".", ",")
        top_lbl = f"×{top_scale:.1f}".rstrip("0").rstrip(".").replace(".", ",")

        draw.text((gx1 + 22 * S, gy2 - 34 * S), "×1", fill="#94a3b8", font=f_grid)
        draw.text((gx1 + 22 * S, (gy1 + gy2) // 2 - 10 * S), mid_lbl, fill="#94a3b8", font=f_grid)
        draw.text((gx1 + 22 * S, gy1 + 20 * S), top_lbl, fill="#94a3b8", font=f_grid)

        ratio_y = min(1.0, max(0.04, (m_val - 1.0) / (top_scale - 1.0)))
        prog_x = min(0.84, max(0.28, 0.25 + 0.60 * (ratio_y ** 0.75)))

        sx, sy = gx1 + 92 * S, gy2 - 28 * S
        ex = gx1 + 92 * S + (gx2 - gx1 - 180 * S) * prog_x
        ey = gy2 - 28 * S - (gy2 - gy1 - 76 * S) * ratio_y


        pts = []
        steps = 70
        cx_ctrl = sx + (ex - sx) * 0.58
        cy_ctrl = sy - (sy - ey) * 0.12
        for i in range(steps + 1):
            t = i / steps
            px = (1 - t) ** 2 * sx + 2 * (1 - t) * t * cx_ctrl + t ** 2 * ex
            py = (1 - t) ** 2 * sy + 2 * (1 - t) * t * cy_ctrl + t ** 2 * ey
            pts.append((px, py))

        # Мягкое свечение дуги
        draw.line(pts, fill=glow_col, width=18 * S, joint="curve")
        draw.line(pts, fill=line_col, width=7 * S, joint="curve")

        # Ракета строго на конце кривой
        ang = math.atan2(ey - cy_ctrl, ex - cx_ctrl)
        ca, sa = math.cos(ang), math.sin(ang)

        def _r_pt(lx, ly):
            return (ex + (lx * ca - ly * sa) * S, ey + (lx * sa + ly * ca) * S)

        draw.polygon([_r_pt(-14, -6), _r_pt(-48, 0), _r_pt(-14, 6)], fill="#38bdf8")
        draw.polygon([_r_pt(-14, -3.5), _r_pt(-34, 0), _r_pt(-14, 3.5)], fill="#fef08a")
        draw.polygon([_r_pt(-8, -6), _r_pt(-20, -16), _r_pt(-15, -5)], fill="#2563eb")
        draw.polygon([_r_pt(-8, 6), _r_pt(-20, 16), _r_pt(-15, 5)], fill="#2563eb")
        draw.polygon([_r_pt(-15, -7), _r_pt(6, -8), _r_pt(18, 0), _r_pt(6, 8), _r_pt(-15, 7)], fill="#f0f9ff")
        draw.polygon([_r_pt(12, -4.5), _r_pt(26, 0), _r_pt(12, 4.5)], fill="#fbbf24")
        ix, iy = _r_pt(2, 0)
        draw.ellipse([ix - 4.5 * S, iy - 4.5 * S, ix + 4.5 * S, iy + 4.5 * S], fill="#0f172a", outline="#ffffff", width=2 * S)

        # Плашка с иксом привязана прямо над/левее ракеты без отрыва
        mult_str = f"×{m_val:.2f}".replace(".", ",")
        pw = draw.textlength(mult_str, font=f_pill) + 38 * S
        px1 = max(gx1 + 88 * S, min(ex - pw - 16 * S, gx2 - pw - 24 * S))
        py1 = max(gy1 + 18 * S, min(ey - 54 * S, gy2 - 64 * S))
        draw.rounded_rectangle([px1, py1, px1 + pw, py1 + 46 * S], radius=23 * S, fill=line_col)
        draw.text((px1 + 19 * S, py1 + 8 * S), mult_str, fill="#060913", font=f_pill)

    elif mode_key in ("case", "upgrade"):
        cx = (gx1 + gx2) // 2
        cy = (gy1 + gy2) // 2
        draw.polygon([(cx - 14 * S, gy1 + 18 * S), (cx + 14 * S, gy1 + 18 * S), (cx, gy1 + 32 * S)], fill="#cbd5e1")
        draw.polygon([(cx - 14 * S, gy2 - 18 * S), (cx + 14 * S, gy2 - 18 * S), (cx, gy2 - 32 * S)], fill="#cbd5e1")

        slot_w, slot_h = 158 * S, 170 * S
        offsets = [-188 * S, 0, 188 * S]
        side_vals = [max(5, int(bet * 0.5)), win, max(10, int(bet * 1.5))]
        for idx, dx in enumerate(offsets):
            sx1 = cx + dx - slot_w // 2
            sy1 = cy - slot_h // 2
            is_center = (idx == 1)
            fill_c = "#5b21b6" if is_center else "#162138"
            out_c = "#a78bfa" if is_center else "#2b3d63"
            draw.rounded_rectangle([sx1, sy1, sx1 + slot_w, sy1 + slot_h], radius=24 * S, fill=fill_c, outline=out_c, width=(3 if is_center else 2) * S)
            _draw_star(draw, cx + dx, cy - 18 * S, (36 if is_center else 28) * S, (16 if is_center else 12) * S, "#fbbf24" if is_center else "#ca8a04")
            val_txt = feed_money(side_vals[idx])
            f_sv = _get_font((26 if is_center else 22) * S, bold=True)
            tw = draw.textlength(val_txt, font=f_sv)
            draw.text((cx + dx - tw // 2, cy + 32 * S), val_txt, fill="#ffffff" if is_center else "#cbd5e1", font=f_sv)

    else:
        cx = (gx1 + gx2) // 2
        cy = (gy1 + gy2) // 2
        bar_w, bar_h = 560 * S, 58 * S
        bx1, by1 = cx - bar_w // 2, cy - 8 * S
        draw.rounded_rectangle([bx1, by1, bx1 + bar_w, by1 + bar_h], radius=20 * S, fill="#1e293b")
        win_ratio = min(0.92, max(0.18, 1.0 / max(1.05, float(mult))))
        fill_w = int(bar_w * win_ratio)
        draw.rounded_rectangle([bx1, by1, bx1 + fill_w, by1 + bar_h], radius=20 * S, fill="#22c55e")
        lbl = f"МНОЖИТЕЛЬ ×{float(mult):.2f}".replace(".", ",")
        tw = draw.textlength(lbl, font=f_pill)
        draw.text((cx - tw // 2, by1 - 50 * S), lbl, fill="#f8fafc", font=f_pill)

    # 4. Строка игрока и выигрыша
    av_x, av_y, av_s = 38 * S, 396 * S, 66 * S
    draw.ellipse([av_x, av_y, av_x + av_s, av_y + av_s], fill="#2563eb", outline="#60a5fa", width=3 * S)
    clean_name = str(player_name or "Игрок").lstrip("@")
    initial = clean_name[0].upper() if clean_name else "M"
    f_av = _get_font(30 * S, bold=True)
    iw = draw.textlength(initial, font=f_av)
    draw.text((av_x + (av_s - iw) // 2, av_y + 15 * S), initial, fill="#ffffff", font=f_av)

    f_name = _get_font(27 * S, bold=True)
    f_sub = _get_font(19 * S, bold=False)
    draw.text((120 * S, 398 * S), clean_name[:20], fill="#ffffff", font=f_name)
    draw.text((120 * S, 434 * S), sub_status, fill="#94a3b8", font=f_sub)

    # Выигрыш справа
    f_wlbl = _get_font(18 * S, bold=False)
    wl_w = draw.textlength("Выигрыш", font=f_wlbl)
    draw.text((W - 38 * S - wl_w, 396 * S), "Выигрыш", fill="#94a3b8", font=f_wlbl)

    f_wval = _get_font(35 * S, bold=True)
    w_str = feed_money(win)
    wv_w = draw.textlength(w_str, font=f_wval)
    star_x = W - 56 * S
    draw.text((star_x - wv_w - 24 * S, 422 * S), w_str, fill="#4ade80", font=f_wval)
    _draw_star(draw, star_x, 443 * S, 17 * S, 7.5 * S, "#fbbf24")

    # 5. Три нижние плашки статистики
    boxes = [
        ("Ставка", f"{feed_money(bet)}", True),
        ("Коэффициент", f"×{float(mult):.2f}".replace(".", ","), False),
        (stat3_label, stat3_val, False),
    ]
    box_w = 230 * S
    gap = 17 * S
    start_x = 38 * S
    f_blbl = _get_font(17 * S, bold=False)
    f_bval = _get_font(26 * S, bold=True)

    for i, (lbl, val, has_star) in enumerate(boxes):
        bx = start_x + i * (box_w + gap)
        by = 486 * S
        draw.rounded_rectangle([bx, by, bx + box_w, by + 98 * S], radius=20 * S, fill="#19233c", outline="#2d3e66", width=2 * S)
        draw.text((bx + 20 * S, by + 16 * S), lbl, fill="#94a3b8", font=f_blbl)
        draw.text((bx + 20 * S, by + 48 * S), val, fill="#ffffff", font=f_bval)
        if has_star:
            vw = draw.textlength(val, font=f_bval)
            _draw_star(draw, bx + 20 * S + vw + 22 * S, by + 64 * S, 13 * S, 5.5 * S, "#fbbf24")

    # Сглаживаем в 1200x930 и добавляем лёгкую чёткость контурам
    img_hd = img.resize((1200, 930), Image.Resampling.LANCZOS)
    img_hd = img_hd.filter(ImageFilter.UnsharpMask(radius=1.0, percent=115, threshold=2))
    buf = io.BytesIO()
    img_hd.save(buf, format="PNG", optimize=True)
    buf.seek(0)
    return buf


def feed_money(n):
    return f"{int(n):,}".replace(",", " ")


def _feed_send_card(photo_buf, caption):
    cid = WIN_FEED.get("id")
    if not cid:
        return

    def _go():
        try:
            markup = InlineKeyboardMarkup()
            markup.add(InlineKeyboardButton(
                "🎮 Играть",
                url="https://" + "t.me/" + BOT_USERNAME + "/" + APP_SHORT_NAME + "?startapp=menu"
            ))
            bot.send_photo(int(cid), photo_buf, caption=caption, parse_mode="HTML", reply_markup=markup)
        except Exception as e:
            print("feed card error:", e)
            try:
                bot.send_message(int(cid), caption, parse_mode="HTML", disable_web_page_preview=True)
            except Exception as e2:
                print("feed fallback error:", e2)

    threading.Thread(target=_go, daemon=True).start()


def feed_win(mode, uid, name, bet, mult, win, extra="", img="", meta=None):
    if int(win) < FEED_MIN_WIN:
        return
    meta = dict(meta or {})
    if uid and meta.get("theme") not in VALID_THEMES:
        with LOCK:
            saved_theme = (PLAYERS.get(str(uid)) or {}).get("theme")
        meta["theme"] = saved_theme if saved_theme in VALID_THEMES else "cosmos"

    def _worker():
        nonlocal uid
        shown_name = name
        with LOCK:
            hide_nick = bool(uid and (PLAYERS.get(str(uid)) or {}).get("hideNick"))
        if hide_nick:
            shown_name = "Стример"
            uid = 0
        mode_map = {
            "crash": ("Краш", "Автовывод" if meta.get("auto") else "Ручной вывод", "Краш раунда", meta.get("crash_at", f"×{float(mult):.2f}")),
            "tower": ("Башня", meta.get("floor_txt", "Проход этажа"), "Макс. этаж", "9 этажей"),
            "arena": ("Арена", f"Шанс {meta.get('chance', '—')}%", "Банк раунда", f"{feed_money(meta.get('bank', win))} ⭐"),
            "case": ("Кейсы", "Звёзды", "Кейс", meta.get("tier_name", "Mishka")),
            "upgrade": ("Апгрейд", "Реальный подарок", "Шанс", f"{meta.get('chance', '—')}%"),
            "dice": ("Кости", "Победа в дуэли", "Выплата", "×2,00"),
        }
        m_title, sub_st, s3_lbl, s3_val = mode_map.get(img, ("Игра", "Победа", "Множитель", f"×{float(mult):.2f}"))
        link = f'<a href="tg://user?id={int(uid)}">{esc(shown_name)}</a>' if uid else esc(shown_name)
        caption = f"<b>{link}</b> выигрывает <b>{feed_money(win)} зв.</b> в режиме «{m_title}» · с наступающим 2027!"
        if extra:
            caption += f"\n{extra}"
        try:
            card_buf = _render_live_card(img or "crash", m_title, shown_name, sub_st, bet, mult, win, s3_lbl, s3_val, meta)
            _feed_send_card(card_buf, caption)
        except Exception as e:
            print("render card error:", e)

    threading.Thread(target=_worker, daemon=True).start()
        

def feed_load():
    global WIN_FEED
    WIN_FEED = load_json(WIN_FEED_FILE, {"id": 0, "title": ""})


def load_all():
    global PLAYERS, REQUESTS, SEASON, PROMOS, WD_HISTORY
    PLAYERS = load_json(PLAYERS_FILE, {})
    REQUESTS = load_json(REQUESTS_FILE, [])
    SEASON = load_json(SEASON_FILE, {"num": "", "paid": False})
    PROMOS = load_json(PROMOS_FILE, {})
    WD_HISTORY = load_json(WD_HISTORY_FILE, [])
    if not PROMOS:
        for _pk in ("MISHKAMAX", "MOONBOOST26", "BEARPOWER"):
            PROMOS.setdefault(_pk, {"uses": 1, "used": [], "reward": 100})
        save_json(PROMOS_FILE, PROMOS)
    reset = load_json(RESET_FILE, {"zeroed2": False})  # v807: reset check
    if not reset.get("zeroed2"):
        for p in PLAYERS.values():
            p["best"] = 0
            p["seasonPts"] = 0
        save_players()
        save_json(RESET_FILE, {"zeroed2": True})
        print("records reset to 0 for all players")


_PLAYERS_DIRTY = False
BACKUP_FILE = "/data/mishka_backup.json"
_BACKUP_DIRTY = False
_LAST_BACKUP_TS = 0.0
_PENDING_RESTORE = False


def save_players(immediate=False):
    global _PLAYERS_DIRTY, _BACKUP_DIRTY
    _BACKUP_DIRTY = True
    if immediate:
        _PLAYERS_DIRTY = False
        save_json(PLAYERS_FILE, PLAYERS)
    else:
        _PLAYERS_DIRTY = True


def _players_flush_loop():
    global _PLAYERS_DIRTY
    while True:
        time.sleep(1.5)
        if _PLAYERS_DIRTY:
            with LOCK:
                _PLAYERS_DIRTY = False
                raw = json.dumps(PLAYERS, ensure_ascii=False)
            tmp = ""
            try:
                os.makedirs(os.path.dirname(PLAYERS_FILE), exist_ok=True)
                fd, tmp = tempfile.mkstemp(prefix=".pl_", suffix=".json", dir=os.path.dirname(PLAYERS_FILE))
                with os.fdopen(fd, "w", encoding="utf-8") as f:
                    f.write(raw)
                    f.flush()
                    os.fsync(f.fileno())
                os.replace(tmp, PLAYERS_FILE)
            except Exception as e:
                print("players flush error:", e)
                if tmp and os.path.exists(tmp):
                    try:
                        os.remove(tmp)
                    except Exception:
                        pass


def _build_backup_bytes():
    with LOCK:
        snap = {
            "v": 2,
            "ts": int(time.time()),
            "players": PLAYERS,
            "requests": REQUESTS,
            "season": SEASON,
            "promos": PROMOS,
            "wd_history": WD_HISTORY,
            "live_wins": LIVE_WINS[-20:],
        }
    return json.dumps(snap, ensure_ascii=False, separators=(",", ":")).encode("utf-8")


def _apply_backup_dict(snap, overwrite=False):
    global PLAYERS, REQUESTS, SEASON, PROMOS, WD_HISTORY, LIVE_WINS
    if not isinstance(snap, dict):
        return False
    with LOCK:
        pl = snap.get("players")
        if isinstance(pl, dict) and pl:
            if overwrite:
                PLAYERS = dict(pl)
            else:
                for uid, rec in pl.items():
                    if not isinstance(rec, dict):
                        continue
                    cur = PLAYERS.get(uid)
                    if not cur:
                        PLAYERS[uid] = rec
                    else:
                        if int(rec.get("best", 0) or 0) > int(cur.get("best", 0) or 0):
                            cur["best"] = int(rec.get("best", 0) or 0)
                        if float(rec.get("ts", 0) or 0) >= float(cur.get("ts", 0) or 0):
                            cur["stars"] = int(rec.get("stars", 0) or 0)
                            cur["inv"] = list(rec.get("inv", []) or [])
                            if rec.get("username"):
                                cur["username"] = rec["username"]
                            if rec.get("name"):
                                cur["name"] = rec["name"]
                            cur["achDone"] = list(rec.get("achDone", []) or [])
                            cur["wheelDay"] = rec.get("wheelDay") or ""
                            cur["dailyDay"] = rec.get("dailyDay") or ""
                            cur["dailyStreak"] = int(rec.get("dailyStreak", 0) or 0)
                            cur["passXp"] = round(float(rec.get("passXp", 0) or 0), 2)
                            for _fk in ("hideNick", "hideBal", "theme", "refBy", "refCount", "refEarned", "passClaimFree", "passClaimRoyal"):
                                if _fk in rec:
                                    cur[_fk] = rec[_fk]
        if isinstance(snap.get("requests"), list) and (overwrite or not REQUESTS):
            REQUESTS = list(snap["requests"])
        if isinstance(snap.get("season"), dict) and snap["season"].get("num"):
            SEASON = dict(snap["season"])
        if isinstance(snap.get("promos"), dict):
            for k, v in snap["promos"].items():
                PROMOS.setdefault(k, v)
        if isinstance(snap.get("wd_history"), list) and (overwrite or len(snap["wd_history"]) > len(WD_HISTORY)):
            WD_HISTORY = list(snap["wd_history"])
        save_json(PLAYERS_FILE, PLAYERS)
        save_json(REQUESTS_FILE, REQUESTS)
        save_json(SEASON_FILE, SEASON)
        save_json(PROMOS_FILE, PROMOS)
        save_json(WD_HISTORY_FILE, WD_HISTORY)
        if isinstance(snap.get("live_wins"), list) and (overwrite or len(snap["live_wins"]) > len(LIVE_WINS)):
            LIVE_WINS = list(snap["live_wins"][-20:])
            save_json(LIVE_WINS_FILE, LIVE_WINS)
    return True


_BACKUP_MSG_ID = 0

def tg_push_backup(force=False):
    global _BACKUP_DIRTY, _LAST_BACKUP_TS, _BACKUP_MSG_ID
    now = time.time()
    if not force and (not _BACKUP_DIRTY or now - _LAST_BACKUP_TS < 300.0):
        return False
    if not PLAYERS:
        return False
    try:
        raw = _build_backup_bytes()
        os.makedirs("/data", exist_ok=True)
        with open(BACKUP_FILE, "wb") as f:
            f.write(raw)
        caption = f"AUTO_BACKUP players={len(PLAYERS)} ts={int(now)}"
        if not _BACKUP_MSG_ID:
            try:
                chat = bot.get_chat(ADMIN_ID)
                pinned = getattr(chat, "pinned_message", None)
                doc = getattr(pinned, "document", None) if pinned else None
                if doc and (getattr(doc, "file_name", "") or "") == "mishka_backup.json":
                    _BACKUP_MSG_ID = pinned.message_id
            except Exception:
                pass
        updated = False
        _prev_backup_id = _BACKUP_MSG_ID
        if _BACKUP_MSG_ID:
            try:
                with open(BACKUP_FILE, "rb") as f:
                    media = telebot.types.InputMediaDocument(
                        f,
                        caption=caption,
                        visible_file_name="mishka_backup.json",
                    )
                    bot.edit_message_media(
                        media=media,
                        chat_id=ADMIN_ID,
                        message_id=_BACKUP_MSG_ID,
                    )
                updated = True
            except Exception:
                _BACKUP_MSG_ID = 0
        if not updated:
            with open(BACKUP_FILE, "rb") as f:
                msg = bot.send_document(
                    ADMIN_ID,
                    f,
                    visible_file_name="mishka_backup.json",
                    caption=caption,
                    disable_notification=True,
                )
            _BACKUP_MSG_ID = msg.message_id
            if _prev_backup_id and _prev_backup_id != _BACKUP_MSG_ID:
                try:
                    bot.delete_message(ADMIN_ID, _prev_backup_id)
                except Exception:
                    pass
            if not _prev_backup_id:
                try:
                    bot.pin_chat_message(ADMIN_ID, msg.message_id, disable_notification=True)
                except Exception as pe:
                    print("pin backup error:", pe)
        _BACKUP_DIRTY = False
        _LAST_BACKUP_TS = now
        return True
    except Exception as e:
        print("tg_push_backup error:", e)
        return False


def tg_restore_backup():
    try:
        chat = bot.get_chat(ADMIN_ID)
        pinned = getattr(chat, "pinned_message", None)
        doc = getattr(pinned, "document", None) if pinned else None
        if not doc or (getattr(doc, "file_name", "") or "") != "mishka_backup.json":
            return False
        info = bot.get_file(doc.file_id)
        raw = bot.download_file(info.file_path)
        snap = json.loads(raw.decode("utf-8"))
        ok = _apply_backup_dict(snap, overwrite=False)
        if ok:
            print("restored backup from Telegram:", len(PLAYERS), "players")
        return ok
    except Exception as e:
        print("tg_restore_backup error:", e)
        return False


def _backup_loop():
    while True:
        time.sleep(5.0)
        tg_push_backup(force=False)


@bot.message_handler(commands=["clearlive"])
def cmd_clearlive(message):
    if message.from_user.id != ADMIN_ID:
        return
    with LOCK:
        LIVE_WINS.clear()
        save_json(LIVE_WINS_FILE, LIVE_WINS)
    tg_push_backup(force=True)
    bot.send_message(message.chat.id, "🧹 Лента LIVE очищена и сохранена в бэкап.")
@bot.message_handler(commands=["backup"])
def cmd_backup(message):
    if message.from_user.id != ADMIN_ID:
        return
    ok = tg_push_backup(force=True)
    bot.send_message(
        message.chat.id,
        f" Снимок сохранён и закреплён ({len(PLAYERS)} игроков)." if ok else "⚠️ Нет данных или ошибка сохранения.",
    )


@bot.message_handler(commands=["restore"])
def cmd_restore(message):
    global _PENDING_RESTORE
    if message.from_user.id != ADMIN_ID:
        return
    if message.reply_to_message and getattr(message.reply_to_message, "document", None):
        doc = message.reply_to_message.document
        try:
            info = bot.get_file(doc.file_id)
            raw = bot.download_file(info.file_path)
            snap = json.loads(raw.decode("utf-8"))
            if _apply_backup_dict(snap, overwrite=True):
                tg_push_backup(force=True)
                bot.send_message(message.chat.id, f" Восстановлено из файла: {len(PLAYERS)} игроков.")
                return
        except Exception as e:
            bot.send_message(message.chat.id, f"❌ Ошибка чтения файла: {e}")
            return
    _PENDING_RESTORE = True
    bot.send_message(
        message.chat.id,
        "📎 Отправь файл mishka_backup.json следующим сообщением (или ответь /restore на любой старый бэкап в чате).",
    )


def week_num():
    return time.strftime("%G-%V", time.gmtime(time.time() + 3 * 3600))


CRASH_SECRET_FILE = "/data/crash_secret.txt"
def _get_crash_secret():
    try:
        if os.path.exists(CRASH_SECRET_FILE):
            with open(CRASH_SECRET_FILE, "r", encoding="utf-8") as f:
                s = f.read().strip()
                if len(s) >= 16:
                    return s
        s = os.urandom(32).hex()
        os.makedirs("/data", exist_ok=True)
        with open(CRASH_SECRET_FILE, "w", encoding="utf-8") as f:
            f.write(s)
        return s
    except Exception:
        return BOT_TOKEN

CRASH_SECRET = _get_crash_secret()

# @FIX500:LEDGER:START
LEDGER_500 = (
    _runtime_500.SafeLedger(Path("/data/ledger_500.db"))
    if _runtime_500 is not None
    else None
)


def _sync_ledger_balance(uid, target_stars, reason="sync", req_id=None):
    if LEDGER_500 is None:
        return True
    try:
        uid_int = int(uid)
        want_units = _runtime_500.to_units(max(0, int(target_stars or 0)))
        with LEDGER_500._lock, LEDGER_500._connect() as conn:
            conn.execute(
                "INSERT OR IGNORE INTO accounts (user_id, balance_units) VALUES (?, ?)",
                (uid_int, want_units),
            )
            row = conn.execute(
                "SELECT balance_units FROM accounts WHERE user_id = ?",
                (uid_int,),
            ).fetchone()
            cur_units = int(row[0]) if row else want_units
        delta = want_units - cur_units
        if delta != 0:
            res = LEDGER_500.apply_delta(uid_int, delta, reason, req_id=req_id)
            return bool(res.get("ok"))
        return True
    except Exception as e:
        print("ledger sync error:", e)
        return False


def cr_proof_of(idx):
    seed = hmac.new(
        CRASH_SECRET.encode(), f"round_seed_v3:{int(idx)}".encode(), hashlib.sha256
    ).hexdigest()
    return {
        "round_id": "round_v3",
        "nonce": int(idx),
        "commit": hashlib.sha256(seed.encode()).hexdigest(),
        "proof": seed,
        "crash_point": cr_mult_of(idx),
    }


SEEN_IDS_FILE = "/data/seen_ids.json"
SEEN_IDS = set(load_json(SEEN_IDS_FILE, []))
RATE_MEM = {}
TOWER_MAX_WIN = 250000


def _money_mul(amount, mult):
    return int((Decimal(str(int(amount))) * Decimal(str(mult))).quantize(Decimal("1"), rounding=ROUND_FLOOR))


def _rate_ok(key, min_interval=0.25):
    now = time.monotonic()
    prev = RATE_MEM.get(key, 0.0)
    if now - prev < min_interval:
        return False
    RATE_MEM[key] = now
    if len(RATE_MEM) > 5000:
        for _rk in [k for k, v in RATE_MEM.items() if now - v > 60.0]:
            RATE_MEM.pop(_rk, None)
        if len(RATE_MEM) > 5000:
            for _rk in list(RATE_MEM.keys())[:2500]:
                RATE_MEM.pop(_rk, None)
    return True


def _claim_id_json(key):
    k = str(key or "").strip()[:120]
    if not k:
        return True
    with LOCK:
        if k in SEEN_IDS:
            return False
        SEEN_IDS.add(k)
        if len(SEEN_IDS) > 4000:
            tail = sorted(SEEN_IDS)[-2500:]
            SEEN_IDS.clear()
            SEEN_IDS.update(tail)
        snap = list(SEEN_IDS)
    threading.Thread(target=save_json, args=(SEEN_IDS_FILE, snap), daemon=True).start()
    return True

def _claim_req_once(uid, data, scope):  # v807: idempotent reqId
    if not isinstance(data, dict):
        return True
    raw = str(data.get("reqId") or "").strip()[:64]
    if not raw:
        return True
    try:
        return _claim_id_json(f"req:{uid}:{scope}:{raw}")
    except Exception as e:
        print("claim_req_once error:", e)
        return True
# @FIX500:LEDGER:END



CRASH_BANDS = [
    (120.0 / 1000.0, 1.01, 1.05),   # 12.0% — быстрый краш на старте
    (600.0 / 1000.0, 1.06, 1.50),   # 48.0% — до x1.50 (итого 60%)
    (800.0 / 1000.0, 1.51, 2.00),   # 20.0% — до x2.00 (итого 80%)
    (900.0 / 1000.0, 2.01, 3.00),   # 10.0% — средние x2–x3
    (955.0 / 1000.0, 3.01, 5.00),   #  5.5% — x3–x5
    (980.0 / 1000.0, 5.01, 8.00),   #  2.5% — x5–x8
    (992.0 / 1000.0, 8.01, 12.00),  #  1.2% — x8–x12
    (998.0 / 1000.0, 12.01, 18.00), #  0.6% — x12–x18
    (1.000,          18.01, 25.00), #  0.2% — редкий занос x18–x25
]

_CR_MULT_CACHE = {}

def cr_mult_of(idx):
    if idx in _CR_MULT_CACHE:
        return _CR_MULT_CACHE[idx]
    seed = hmac.new(CRASH_SECRET.encode(), f"round_seed_v3:{int(idx)}".encode(), hashlib.sha256).hexdigest()
    digest = hashlib.sha256(f"crash_v3:{seed}".encode()).hexdigest()
    r = int(digest[:12], 16) / float(0x1000000000000)
    prev = 0.0
    res = 1.01
    for top, lo, hi in CRASH_BANDS:
        if r < top:
            cnt = int(round((hi - lo) * 100)) + 1
            f = (r - prev) / (top - prev) if top > prev else 0.0
            i = min(int(f * cnt), cnt - 1)
            res = round(lo + i * 0.01, 2)
            break
        prev = top
    if len(_CR_MULT_CACHE) > 500:
        _CR_MULT_CACHE.clear()
    _CR_MULT_CACHE[idx] = res
    return res

CRASH_SPEED_K = 0.085

def cr_mult_from_t(t):
    s = max(0.0, t) / 1000.0
    m = math.exp(CRASH_SPEED_K * s)
    if m >= 25.0:
        return 25.0
    return float(Decimal(str(m)).quantize(Decimal("0.01"), rounding=ROUND_HALF_UP))

def cr_fly_ms(m):
    if m <= 1.01:
        return 350
    if m >= 25.0:
        return int(math.log(25.0) / CRASH_SPEED_K * 1000)
    return int(math.ceil(math.log(max(1.01, float(m))) / CRASH_SPEED_K * 1000.0))  # v812: ceil fly_ms


def cr_rate_of(idx):
    return 0.0


def cr_round_dur(idx):
    return CRASH_BET_MS + cr_fly_ms(cr_mult_of(idx))


CRASH_ANCHOR = {"idx": None, "start": 0}


def cr_anchor(ms):
    with LOCK:
        if CRASH_ANCHOR["idx"] is not None and ms >= CRASH_ANCHOR["start"] - 2000:
            idx = CRASH_ANCHOR["idx"]
            start = CRASH_ANCHOR["start"]
        else:
            idx = int((ms - CRASH_EPOCH) / (CRASH_BET_MS + 20000))
            start = CRASH_EPOCH + idx * (CRASH_BET_MS + 20000)
        while start > ms:
            idx -= 1
            start -= cr_round_dur(idx)
        while ms >= start + cr_round_dur(idx):
            start += cr_round_dur(idx)
            idx += 1
        CRASH_ANCHOR["idx"] = idx
        CRASH_ANCHOR["start"] = start
        return idx, start


def cr_phase(ms):
    idx, start = cr_anchor(ms)
    off = ms - start
    fly = cr_fly_ms(cr_mult_of(idx))
    if off < CRASH_BET_MS:
        return idx, "bet", off, CRASH_BET_MS - off, idx
    return idx, "fly", off - CRASH_BET_MS, CRASH_BET_MS + fly - off, idx


def cr_mult_at(ms):
    idx, ph, t, left, _prev = cr_phase(ms)
    if ph == "bet":
        return 1.0
    m = min(cr_mult_of(idx), cr_mult_from_t(t))
    return min(cr_mult_of(idx), m)


def cr_auto_cross_ms(idx, auto):
    cap = cr_mult_of(idx)
    if auto is None or auto <= 1.01 or auto > cap:
        return None
    return cr_fly_ms(auto)


def cr_settle_auto(idx, ms):
    fed = []
    with LOCK:
        rd = CRASH_BETS.get(idx)
        if not rd:
            return
        _i, start = cr_anchor(ms)
        t_fly = (ms - start) - CRASH_BET_MS
        if t_fly < 0:
            return
        changed = False
        for uid, b in rd.items():
            if b.get("cash") is not None:
                continue
            auto = b.get("auto")
            if not auto:
                continue
            cross = cr_auto_cross_ms(idx, auto)
            if cross is None:
                continue
            if t_fly >= cross:
                mx = round(auto, 2)
                win = _money_mul(b["amt"], mx)
                p = PLAYERS.get(uid)
                if p:
                    p["stars"] = int(p.get("stars", 0) or 0) + win
                    _sync_ledger_balance(uid, p["stars"], reason=f"crash_auto_{idx}")
                    p["ts"] = time.time()
                b["cash"] = mx
                if mx >= 2.0:
                    qprog(uid, "crashx2", 1)
                if mx >= 1.30:
                    _pass_add_xp(uid, b["amt"] * 0.2)
                changed = True
                if win >= FEED_MIN_WIN:
                    fed.append((uid, b.get("name") or "Игрок", int(b["amt"]), mx, int(win)))
        if changed:
            save_players(immediate=True)
    for u, nm, amt, mx2, wn in fed:
        cap_x = f"×{cr_mult_of(idx):.2f}".replace(".", ",")
        feed_win("<b>Краш</b>", u, nm, amt, mx2, wn, img="crash",
                 meta={"auto": True, "crash_at": cap_x})
        push_live_win("crash", f"+{wn} ⭐", "🚀", u, "Краш")


def crash_auto_loop():
    settled_lose = deque(maxlen=80)
    while True:
        try:
            ms = int(time.time() * 1000)
            idx, ph, t, left, _prev = cr_phase(ms)
            if ph == "fly":
                cr_settle_auto(idx, ms)
            for prev_idx in range(max(0, idx - 3), idx):
                if prev_idx not in settled_lose and prev_idx in CRASH_BETS:
                    settled_lose.append(prev_idx)
                    with LOCK:
                        rd = CRASH_BETS.get(prev_idx) or {}
                        for uid, bet_item in rd.items():
                            if bet_item.get("cash") is None and not bet_item.get("xp_paid"):
                                bet_item["xp_paid"] = True
                                _pass_add_xp(uid, bet_item["amt"] * 0.15)
            with LOCK:
                for old_k in [k for k in CRASH_BETS if k < idx - 4]:
                    CRASH_BETS.pop(old_k, None)
        except Exception:
            pass
        time.sleep(0.04)


def cr_state_response(user, ms):
    idx, ph, t, left, prev_idx = cr_phase(ms)
    if ph == "fly":
        cr_settle_auto(idx, ms)
    _, start = cr_anchor(ms)
    if ph == "fly":
        rate = cr_rate_of(idx)
        m = min(cr_mult_of(idx), cr_mult_from_t(t))
        phase = "fly"
    else:
        phase = "bet"
        m = 1.0
        rate = cr_rate_of(idx)
    sched = []
    s_idx, s_start = idx, start
    for _ in range(8):
        m2 = cr_mult_of(s_idx)
        fly2 = cr_fly_ms(m2)
        # Отдаём точный множитель ТОЛЬКО если раунд уже завершился!
        is_past = ms >= (s_start + CRASH_BET_MS + fly2)
        sched.append({
            "idx": s_idx,
            "start": s_start,
            "fly": fly2,
            "mult": m2 if is_past else 25.0
        })
        s_start += CRASH_BET_MS + fly2
        s_idx += 1
    with LOCK:
        rd = dict(CRASH_BETS.get(idx, {}))
        online = sum(1 for p in PLAYERS.values()
                     if time.time() - float(p.get("ts", 0) or 0) < ONLINE_SEC)
    bets = []
    for uid, b in rd.items():
        p = PLAYERS.get(uid) or {}
        shown_nm = "Стример" if p.get("hideNick") else (b.get("name") or "Игрок")
        bets.append({"uid": uid, "name": shown_nm,
                     "avatar": p.get("avatar") or "snow", "photo": ("/api/tg_photo?uid=" + str(p.get("id") or "")) if str(p.get("id") or "").isdigit() else "",
                        "tgColor": int(p["tgColor"]) if p.get("tgColor") is not None else (int(p["id"]) % 7 if str(p.get("id") or "").isdigit() else 5), "lvl": player_level(p),
                     "amt": b["amt"],
                     "auto": bool(b.get("auto")),
                     "autoTarget": float(b["auto"]) if b.get("auto") else None,
                     "cash": bool(b.get("cash")),
                     "mult": float(b["cash"]) if b.get("cash") else (m if ph == "fly" else 0.0)})
    bets.sort(key=lambda item: int(item.get("amt", 0) or 0), reverse=True)
    my = None
    my_stars = None
    if user:
        uid = str(user.get("id", ""))
        b = rd.get(uid)
        if b:
            my = {"amt": b["amt"], "auto": b.get("auto"), "cash": bool(b.get("cash")),
                  "mult": float(b["cash"]) if b.get("cash") else (m if ph == "fly" else 0.0)}
        p = PLAYERS.get(uid)
        if p:
            my_stars = int(p.get("stars", 0) or 0)
    hist = [cr_mult_of(idx - 1 - k) for k in range(20) if idx - 1 - k >= 0]
    history_items = [
        {
            "idx": idx - 1 - k,
            "mult": cr_mult_of(idx - 1 - k),
            "commit": cr_proof_of(idx - 1 - k)["commit"],
            "proof": cr_proof_of(idx - 1 - k)["proof"],
        }
        for k in range(20)
        if idx - 1 - k >= 0
    ]
    last_idx = idx - 1
    last_m = cr_mult_of(last_idx) if last_idx >= 0 else 1.01
    return {"ok": True, "now": ms, "idx": idx,
            "lastIdx": last_idx,
            "lastMult": last_m,
            "phase": phase, "t": t, "left": left,
            "mult": m, "rate": rate,
            "nextMs": left, "bets": bets, "me": my, "wallet": my_stars,
            "hist": hist, "historyItems": history_items, "online": online,
            "start": start, "schedule": sched,
            "commit": cr_proof_of(idx)["commit"],
            "lastProof": cr_proof_of(last_idx)["proof"] if last_idx >= 0 else ""}


def tw_safe(seed, floor):
    h = int(hashlib.sha256(f"{seed}:{floor}".encode()).hexdigest()[:12], 16)
    return h % 3


def tw_log(ev, uid, **kw):
    try:
        rec = {"t": time.time(), "ev": ev, "uid": uid}
        rec.update(kw)
        with open(TOWER_LOG_FILE, "a", encoding="utf-8") as f:
            f.write(json.dumps(rec, ensure_ascii=False) + "\n")
    except Exception as e:
        print("tower log error:", e)


def tw_save_state():
    try:
        with LOCK:
            snap = {u: dict(g) for u, g in TOWER_GAMES.items()}
        save_json(TOWER_STATE_FILE, snap)
    except Exception as e:
        print("tw save error:", e)


def tw_load_state():
    snap = load_json(TOWER_STATE_FILE, {})
    now = time.time()
    with LOCK:
        for u, g in snap.items():
            if now - float(g.get("created", 0) or 0) > 900 or "path" not in g:
                p = PLAYERS.get(u)
                if p:
                    p["stars"] = int(p.get("stars", 0) or 0) + int(g.get("bet", 0) or 0)
                    _sync_ledger_balance(u, p["stars"], reason="tower_stale_refund")
                    tw_log("stale_refund", u, bet=g.get("bet"),
                           reason="restart" if "path" in g else "old_format")
                continue
            TOWER_GAMES[u] = g
    save_players()
    tw_save_state()


def player_level(p):
    return min(50, 1 + int(p.get("best", 0) or 0) // 300)


def ensure_season():
    global SEASON
    wk = week_num()
    with LOCK:
        if SEASON.get("num") == wk:
            return
        prev = SEASON.get("num", "")
        if prev:
            ranked = []
            for uid, p in PLAYERS.items():
                if p.get("seasonNum") == prev:
                    pts = int(p.get("seasonPts", 0) or 0)
                    if pts > 0:
                        ranked.append((uid, pts, p))
            ranked.sort(key=lambda x: x[1], reverse=True)
            if ranked:
                winner = ranked[0][2].get("name") or "игрок"
                for i, (uid, pts, p) in enumerate(ranked[:10]):
                    if i < len(SEASON_PRIZES):
                        p["stars"] = int(p.get("stars", 0) or 0) + SEASON_PRIZES[i]
                        _sync_ledger_balance(uid, p["stars"], reason=f"season_{prev}")
                save_players(immediate=True)
                try:
                    threading.Thread(target=notify_admin, args=(f" Сезон {prev} завершён! Победитель: {winner}. Топ-10 получил звёзды.",), daemon=True).start()
                except Exception:
                    pass
        SEASON = {"num": wk, "paid": True}
        for p in PLAYERS.values():
            p["seasonNum"] = wk
            p["seasonStart"] = int(p.get("best", 0) or 0)
            p["seasonPts"] = 0
        save_json(SEASON_FILE, SEASON)


def validate_init_data(init_data):
    try:
        if _runtime_500 is not None:
            pairs = _runtime_500.verify_telegram_init_data(
                init_data, BOT_TOKEN, max_age_sec=86400
            )
            if not pairs:
                return None
            return json.loads(pairs.get("user", "{}"))
        pairs = dict(parse_qsl(init_data, keep_blank_values=True))
        given_hash = pairs.pop("hash", None)
        if not given_hash:
            return None
        dcs = "\n".join(f"{k}={v}" for k, v in sorted(pairs.items()))
        secret = hmac.new(b"WebAppData", BOT_TOKEN.encode(), hashlib.sha256).digest()
        calc = hmac.new(secret, dcs.encode(), hashlib.sha256).hexdigest()
        if not hmac.compare_digest(calc, given_hash):
            return None
        auth_ts = int(pairs.get("auth_date", 0) or 0)
        if auth_ts <= 0 or abs(time.time() - auth_ts) > 86400:
            return None
        return json.loads(pairs.get("user", "{}"))
    except Exception:
        return None


def display_name(p):
    if p is None:
        return "Игрок"
    if isinstance(p, dict):
        uname = p.get("username")
        fname = p.get("first_name")
    else:
        uname = getattr(p, "username", None)
        fname = getattr(p, "first_name", None)
    if uname:
        return "@" + uname
    return fname or "Игрок"


def esc(s):
    return html.escape(str(s or ""), quote=False)


def add_request(req):
    if not isinstance(req, dict):
        return None
    req["time"] = req.get("time") or int(time.time() * 1000)
    req["id"] = req.get("id") or f"{req.get('uid')}_{req['time']}"
    with LOCK:
        if any(r.get("id") == req["id"] for r in REQUESTS):
            return req["id"]
        REQUESTS.append(req)
        save_json(REQUESTS_FILE, REQUESTS)
    return req["id"]


def remove_request(rid):
    with LOCK:
        REQUESTS[:] = [r for r in REQUESTS if r.get("id") != rid]
        save_json(REQUESTS_FILE, REQUESTS)


def log_withdraw(uid, name, n):
    try:
        n = int(n or 0)
        if n <= 0:
            return
        with LOCK:
            WD_HISTORY.append({"uid": str(uid), "name": str(name or ""), "n": n, "t": int(time.time())})
            if len(WD_HISTORY) > 1000:
                WD_HISTORY[:] = WD_HISTORY[-1000:]
            save_json(WD_HISTORY_FILE, WD_HISTORY)
    except Exception as e:
        print("wd history error:", e)


def merge_user(user, data):
    uid = str(user.get("id", ""))
    if not uid:
        return None
    wk = week_num()
    with LOCK:
        old = PLAYERS.get(uid, {})
        prev_best = int(old.get("best", 0) or 0)
        raw_best = max(0, int(data.get("best", 0) or 0))
        elapsed_ts = max(1.0, time.time() - float(old.get("ts", 0) or time.time() - 60))
        max_gain = int(min(25000, max(500, elapsed_ts * 25)))
        best_new = max(prev_best, min(raw_best, prev_best + max_gain))
        if old.get("seasonNum") == wk:
            season_start = int(old.get("seasonStart", 0) or 0)
        else:
            season_start = best_new
        pts = max(0, best_new - season_start)
        av = data.get("avatar")
        avatar = av if av in AVATAR_IDS else (old.get("avatar") or "snow")
        stars = int(old.get("stars", 0) or 0)
        inv = _inv_norm_list(old.get("inv", []) or [])
        skins = sorted(set(old.get("skins", []) or []))
        rec = dict(old)
        rec.update({
            "id": uid,
            "username": (user.get("username") or "").lstrip("@"),
            "name": " ".join(x for x in ((user.get("first_name") or "").strip(), (user.get("last_name") or "").strip()) if x) or "Игрок",
            "stars": stars,
            "best": best_new,
            "_prevBest": prev_best,
            "inv": inv,
            "skins": skins,
            "currentSkin": old.get("currentSkin") or "bear",
            "avatar": avatar,
            "hideNick": bool(data["hideNick"]) if "hideNick" in data else bool(old.get("hideNick", False)),
            "hideBal": bool(data["hideBal"]) if "hideBal" in data else bool(old.get("hideBal", False)),
            "theme": data.get("theme") if data.get("theme") in VALID_THEMES else (old.get("theme") or "cosmos"),
            "boostUntil": int(old.get("boostUntil", 0) or 0),
            "passUntil": int(old.get("passUntil", 0) or 0),
            "passWeek": old.get("passWeek") or wk,
            "passXp": round(float(old.get("passXp", 0) or 0), 2),
            "passClaimFree": list(old.get("passClaimFree", []) or []),
            "passClaimRoyal": list(old.get("passClaimRoyal", []) or []),
            "refBy": old.get("refBy") or "",
            "refCount": int(old.get("refCount", 0) or 0),
            "refEarned": round(float(old.get("refEarned", 0) or 0), 2),
            "dailyDay": old.get("dailyDay") or "",
            "dailyStreak": int(old.get("dailyStreak", 0) or 0),
            "wheelDay": old.get("wheelDay") or "",
            "achDone": list(old.get("achDone", []) or []),
            "seasonNum": wk, "seasonStart": season_start, "seasonPts": pts,
            "ts": time.time(),
        })
        PLAYERS[uid] = rec
        save_players()
        out = dict(rec)
        return out


def grant_or_create(uid, kind, n):
    with LOCK:
        p = PLAYERS.get(uid)
        if not p:
            PLAYERS[uid] = {"id": uid, "username": "", "name": "Игрок",
                            "stars": 0, "best": 0, "inv": [], "skins": [],
                            "currentSkin": "bear", "avatar": "snow",
                            "boostUntil": 0, "passUntil": 0,
                            "seasonNum": week_num(), "seasonStart": 0, "seasonPts": 0, "ts": 0}
            p = PLAYERS[uid]
        if kind == "stars":
            p["stars"] = int(p.get("stars", 0) or 0) + n
        elif kind == "skin":
            if n not in (p.get("skins") or []):
                p.setdefault("skins", []).append(n)
        elif kind == "boost":
            base = int(p.get("boostUntil", 0) or 0)
            p["boostUntil"] = max(base, int(time.time() * 1000)) + n * 86400000
        elif kind == "pass":
            base = int(p.get("passUntil", 0) or 0)
            p["passUntil"] = max(base, int(time.time() * 1000)) + 30 * 86400000
        _sync_ledger_balance(uid, p["stars"], reason=f"grant_{kind}")
        save_players(immediate=True)
        return True


def grant_to(uid, kind, n):
    with LOCK:
        p = PLAYERS.get(uid)
        if not p:
            return False
        if kind == "stars":
            p["stars"] = int(p.get("stars", 0) or 0) + n
        elif kind == "skin":
            if n not in (p.get("skins") or []):
                p.setdefault("skins", []).append(n)
        elif kind == "gift":
            _inv_add_item(p, n)
        save_players(immediate=True)
        return True


def notify_admin(text):
    try:
        bot.send_message(ADMIN_ID, text, parse_mode="HTML")
    except Exception:
        pass


def notify_admin_request(req):
    try:
        name = esc(req.get("name") or "игрок")
        uid = str(req.get("uid") or "?")
        uname = (req.get("username") or "").strip()
        markup = InlineKeyboardMarkup()
        if uname:
            markup.add(InlineKeyboardButton(f"💬 Написать @{uname}", url=f"https://t.me/{uname}"))
        if req.get("type") == "stars":
            n = req.get("n", 0)
            markup.add(
                InlineKeyboardButton(" Отправил", callback_data=f"wd_ok_{uid}_{n}"),
                InlineKeyboardButton("❌ Отклонить", callback_data=f"wd_no_{uid}_{n}"))
            bot.send_message(ADMIN_ID,
                             f" ВЫВОД ЗВЁЗД!\n\nИгрок: {name}\nID: <code>{uid}</code>\nСумма: {n} зв.\n\n"
                             f"👉 Переведи игроку {n} звёзд и нажми «Отправил».",
                             parse_mode="HTML", reply_markup=markup)
        elif req.get("type") == "buy":
            gift = esc(req.get("gift", "?"))
            stars = req.get("n", 0)
            markup.add(
                InlineKeyboardButton(" Уведомление получено", callback_data=f"buy_ok_{uid}"),
                InlineKeyboardButton("❌ Отклонить", callback_data=f"buy_no_{uid}_{stars}"),
            )
            bot.send_message(ADMIN_ID,
                             f"🛒🛒🛒 ПОКУПКА ПОДАРКА!\n\nИгрок: {name}\nID: <code>{uid}</code>\n"
                             f"Подарок: {gift}\nСписано: {stars} зв.\n\n"
                             f"👉 Отправь подарок игроку в Telegram и нажми «Уведомление получено».",
                             parse_mode="HTML", reply_markup=markup)
        else:
            gift = esc(req.get("gift", "?"))
            stars = req.get("stars", 0)
            _rid_cb = str(req.get("id") or "")
            _sfx_cb = f"{uid}_{_rid_cb}" if len(f"gft_auto_{uid}_{_rid_cb}".encode("utf-8")) <= 64 else uid
            markup.add(
                InlineKeyboardButton("🎁 Подарить автоматически", callback_data=f"gft_auto_{_sfx_cb}"),
                InlineKeyboardButton(" Отправил", callback_data=f"gft_ok_{_sfx_cb}"),
                InlineKeyboardButton("❌ Отклонить", callback_data=f"gft_no_{_sfx_cb}"))
            bot.send_message(ADMIN_ID,
                             f" ЗАЯВКА НА ВЫВОД ПОДАРКА!\n\nИгрок: {name}\nID: <code>{uid}</code>\nПодарок: {gift} ({stars} зв.)\n\n"
                             f"👉 Жми «Подарить автоматически», чтобы бот сам выдал подарок.",
                             parse_mode="HTML", reply_markup=markup)
    except Exception as e:
        print("notify_admin_request error:", e)


@bot.message_handler(commands=['setfeed'])
@bot.channel_post_handler(commands=['setfeed'])
def cmd_setfeed(message):
    try:
        is_channel = getattr(message.chat, "type", "") == "channel"
        from_admin = bool(message.from_user and message.from_user.id == ADMIN_ID)
        if not (is_channel or from_admin):
            return
        global WIN_FEED
        parts = (message.text or "").split(maxsplit=1)
        if from_admin and not is_channel and len(parts) == 2 and parts[1].strip():
            try:
                ch = bot.get_chat(parts[1].strip())
                WIN_FEED = {"id": ch.id, "title": ch.title or "канал"}
            except Exception as e:
                bot.send_message(message.chat.id,
                                 f"❌ Не нашёл канал {parts[1].strip()}: {e}\n"
                                 "Проверь, что бот добавлен в канал админом, и попробуй ещё раз.")
                return
        else:
            WIN_FEED = {"id": message.chat.id, "title": message.chat.title or "канал"}
        save_json(WIN_FEED_FILE, WIN_FEED)
        try:
            bot.send_message(int(WIN_FEED["id"]),
                             " Канал подключён! Сюда в прямом эфире полетят выигрыши игроков 🧸")
        except Exception as e:
            bot.send_message(message.chat.id,
                             f"⚠️ Канал сохранён (id {WIN_FEED['id']}), но тест не прошёл: {e}\n"
                             "Добавь бота админом канала с правом «Публикация сообщений».")
        if not is_channel:
            bot.send_message(message.chat.id, " Канал подключён!")
    except Exception as e:
        print("setfeed error:", e)


@bot.message_handler(commands=['data'])
def cmd_data(message):
    if message.from_user.id != ADMIN_ID:
        return
    now = time.time()
    online = sum(1 for p in PLAYERS.values() if now - float(p.get("ts", 0) or 0) < ONLINE_SEC)
    named = sum(1 for p in PLAYERS.values() if p.get("username"))
    _act_v837 = get_activity_stats()  # V837
    txt = (f" <b>Данные сервера</b>\n\n"
           f"Игроков всего: <b>{len(PLAYERS)}</b>\n"
           f"За 24 часа: <b>{_act_v837['active_24h']}</b>\n"  # V837
           f"За 30 дней: <b>{_act_v837['active_30d']}</b>\n"  # V837
           f"С юзернеймом: <b>{named}</b>\n"
           f"Онлайн (посл. {ONLINE_SEC // 60} мин): <b>{online}</b>\n"
           f"Заявок на вывод: <b>{len(REQUESTS)}</b>\n"
           f"Активных башен: <b>{len(TOWER_GAMES)}</b>\n"
           f"Раунд Арены: <b>{'идёт #' + str(ARENA['round']['id']) if ARENA.get('round') else 'нет'}</b>\n"
           f"Сезон: <b>{SEASON.get('num', '—')}</b>")
    bot.send_message(message.chat.id, txt, parse_mode="HTML")


@bot.message_handler(commands=['promocode'])
def cmd_promocode(message):
    if message.from_user.id != ADMIN_ID:
        return
    parts = message.text.split()
    if len(parts) >= 3 and parts[1].lower() == "del":
        code = parts[2].upper()
        with LOCK:
            if code in PROMOS:
                PROMOS.pop(code, None)
                save_json(PROMOS_FILE, PROMOS)
                bot.send_message(message.chat.id, f"🗑 🎟 Промокод «{code}» удалён — больше не работает")
            else:
                bot.send_message(message.chat.id, f"Промокода «{code}» нет")
        return
    if len(parts) < 2:
        lines = []
        for c, p in PROMOS.items():
            left = max(0, int(p.get("uses", 0)) - len(p.get("used", []) or []))
            lines.append(f"«{c}» — {p.get('reward', 0)} зв., осталось {left}/{p.get('uses', 0)}")
        txt = " Промокоды:\n" + ("\n".join(lines) if lines else "пока нет")
        bot.send_message(message.chat.id, txt)
        return
    code = parts[1].upper()
    try:
        uses = int(parts[2]) if len(parts) > 2 else 10
    except Exception:
        uses = 10
    try:
        reward = int(parts[3]) if len(parts) > 3 else 50
    except Exception:
        reward = 50
    uses = max(1, min(100000, int(uses)))
    reward = max(1, min(10000, int(reward)))
    with LOCK:
        PROMOS[code] = {"uses": uses, "used": [], "reward": reward}
        save_json(PROMOS_FILE, PROMOS)
    bot.send_message(message.chat.id, f" 🎟 Промокод «{code}» создан: {uses} активаций по {reward} ⭐")


REF_JOIN_BONUS = 10
REF_NEWBIE_BONUS = 5
REF_PERCENT = 0.05

def _ref_reward_deposit(uid, stars_amount, friend_name):
    try:
        uid = str(uid)
        bonus = int(math.floor(int(stars_amount) * REF_PERCENT))
        if bonus < 1:
            return
        ref_id = ""
        with LOCK:
            p = PLAYERS.get(uid)
            ref_id = str(p.get("refBy") or "") if p else ""
            if not ref_id or ref_id == uid or ref_id not in PLAYERS:
                return
            inv = PLAYERS[ref_id]
            inv["stars"] = int(inv.get("stars", 0) or 0) + bonus
            inv["refEarned"] = round(float(inv.get("refEarned", 0) or 0) + bonus, 2)
            _sync_ledger_balance(ref_id, inv["stars"], reason="ref_deposit_5pct")
            save_players(immediate=True)
        try:
            bot.send_message(
                int(ref_id),
                f" Твой реферал {esc(friend_name)} совершил оплату! Тебе начислено <b>+{bonus} зв.</b> (5%).",
                parse_mode="HTML"
            )
        except Exception:
            pass
    except Exception as e:
        print("ref deposit error:", e)

@bot.message_handler(content_types=['successful_payment'])
def got_payment(message):
    payload = message.successful_payment.invoice_payload
    cid_pay = str(getattr(message.successful_payment, 'telegram_payment_charge_id', '') or '')
    if cid_pay and not _claim_id_json(f'tgpay:{cid_pay}'):
        return
    amount = message.successful_payment.total_amount
    uid = str(message.from_user.id)
    name = display_name(message.from_user)

    if payload.startswith("pay_"):
        item_id = payload.split('_', 1)[1]
        if item_id.startswith("boost"):
            days = {"boost1": 1, "boost2": 2, "boost3": 5}.get(item_id, 1)
            grant_or_create(uid, "boost", days)
            text = " Оплата прошла: буст x3!\nОткрой игру — буст активируется автоматически:"
        elif item_id == "pass":
            grant_or_create(uid, "pass", 1)
            _ref_reward_deposit(uid, amount, name)
            text = " Оплата прошла: Mishka Pass активирован!\nОткрой игру и забирай награды Королевской дорожки:"
        else:
            text = " Оплата прошла!\nОткрой игру:"
        notify_admin(f"💰 ПОКУПКА! Игрок {esc(name)} купил {esc(item_id)}.")
        markup = InlineKeyboardMarkup()
        markup.add(InlineKeyboardButton(
            "🎮 Открыть игру",
            web_app=telebot.types.WebAppInfo(url=PUBLIC_URL)
        ))
        bot.send_message(message.chat.id, text, reply_markup=markup)
        return

    grant_or_create(uid, "stars", amount)
    _ref_reward_deposit(uid, amount, name)
    notify_admin(f"💰 ПОПОЛНЕНИЕ! Игрок {esc(name)} купил {amount} звёзд — начислено на сервере.")
    markup = InlineKeyboardMarkup()
    markup.add(InlineKeyboardButton(
        "🎮 Открыть игру",
        web_app=telebot.types.WebAppInfo(url=PUBLIC_URL)
    ))
    bot.send_message(message.chat.id,
                     f" Оплата прошла! {amount} зв. уже зачислены.\n"
                     "Открой игру — звёзды будут на месте (перезайди, если она уже открыта):",
                     reply_markup=markup)


@bot.pre_checkout_query_handler(func=lambda q: True)
def pre_checkout(q):
    try:
        bot.answer_pre_checkout_query(q.id, ok=True)
    except Exception:
        pass


@bot.callback_query_handler(func=lambda c: c.data.startswith(("wd_ok_", "wd_no_", "gft_ok_", "gft_no_", "gft_auto_", "buy_ok_", "buy_no_")))
def cb_requests(c):
    try:
        if not c.from_user or int(c.from_user.id) != ADMIN_ID:
            bot.answer_callback_query(c.id, "Нет доступа", show_alert=True)
            return
        d = c.data
        if d.startswith("buy_ok_") or d.startswith("buy_no_"):
            parts = d.split("_")
            uid = parts[2]
            refund_n = int(parts[3]) if len(parts) > 3 and parts[3].isdigit() else 0
            with LOCK:
                rids = [r["id"] for r in REQUESTS if r.get("uid") == uid and r.get("type") == "buy"]
            for rid in rids:
                with LOCK:
                    _breq = next((r for r in REQUESTS if r.get("id") == rid), None)
                if _breq:
                    if d.startswith("buy_ok_"):
                        log_withdraw(uid, _breq.get("name") or "", int(_breq.get("n", 0) or 0))
                    elif refund_n <= 0:
                        refund_n = int(_breq.get("n", 0) or 0)
                remove_request(rid)
            if d.startswith("buy_no_"):
                if refund_n > 0:
                    grant_to(uid, "stars", refund_n)
                    with LOCK:
                        _bp = PLAYERS.get(uid)
                        if _bp:
                            _sync_ledger_balance(uid, _bp["stars"], reason="cb_buy_reject")
                try:
                    bot.send_message(int(uid), f"❌ Покупка подарка отклонена — {refund_n} зв. возвращены на баланс.")
                except Exception:
                    pass
                try:
                    bot.edit_message_text("❌ Покупка отклонена, звёзды возвращены.", c.message.chat.id, c.message.message_id)
                except Exception:
                    pass
            else:
                try:
                    bot.edit_message_text("🛒 Отмечено: уведомление о покупке получено.", c.message.chat.id, c.message.message_id)
                except Exception:
                    pass
            bot.answer_callback_query(c.id)
            return
        if d.startswith("gft_auto_"):
            parts = d.split("_", 3)
            uid = parts[2]
            target_rid = parts[3] if len(parts) > 3 else ""
            with LOCK:
                rids = [r["id"] for r in REQUESTS if r.get("uid") == uid and r.get("type") == "gift" and (not target_rid or r.get("id") == target_rid)]
                if not target_rid and len(rids) > 1:
                    rids = rids[-1:]
            for rid in rids:
                req = next((r for r in REQUESTS if r.get("id") == rid), None)
                if req:
                    gid = req.get("id_gift") or req.get("gid")
                    sent = send_real_gift(uid, gid) if gid else False
                    if not sent and gid:
                        grant_to(uid, "gift", gid)
                    msg_ok = "🎁 Подарок отправлен тебе!\nОт @MishkaRunGame_bot ❤️"
                    msg_no = "🎁 Подарок возвращён в инвентарь (не хватило звёзд на балансе бота)."
                    try:
                        bot.send_message(int(uid), msg_ok if sent else msg_no)
                    except Exception:
                        pass
                    log_withdraw(uid, req.get("name") or "", int(req.get("stars", 0) or 0))
                    remove_request(rid)
            try:
                bot.edit_message_text("🎁 Подарок выдан автоматически.", c.message.chat.id, c.message.message_id)
            except Exception:
                pass
            bot.answer_callback_query(c.id)
            return
        if d.startswith("wd_ok_") or d.startswith("wd_no_"):
            parts = d.split("_")
            uid, n = parts[2], int(parts[3])
            rid = None
            with LOCK:
                for r in REQUESTS:
                    if r.get("uid") == uid and r.get("type") == "stars" and int(r.get("n", 0)) == n:
                        rid = r["id"]
                        break
            if d.startswith("wd_ok_"):
                if rid:
                    with LOCK:
                        _wreq = next((r for r in REQUESTS if r.get("id") == rid), None)
                    if _wreq:
                        log_withdraw(uid, _wreq.get("name") or "", int(_wreq.get("n", 0) or 0))
                    remove_request(rid)
                try:
                    bot.send_message(int(uid), f" Админ перевёл тебе {n} зв.! Проверь баланс Telegram.")
                except Exception:
                    pass
                try:
                    bot.edit_message_text(" Отмечено: звёзды переведены.", c.message.chat.id, c.message.message_id)
                except Exception:
                    pass
            else:
                if rid:
                    remove_request(rid)
                grant_to(uid, "stars", n)
                with LOCK:
                    _cp = PLAYERS.get(uid)
                    if _cp:
                        _sync_ledger_balance(uid, _cp["stars"], reason="cb_wd_reject")
                try:
                    bot.send_message(int(uid), "❌ Твоя заявка на вывод отклонена админом — звёзды вернулись на баланс.")
                except Exception:
                    pass
                try:
                    bot.edit_message_text("❌ Заявка отклонена, звёзды возвращены.", c.message.chat.id, c.message.message_id)
                except Exception:
                    pass
        else:
            parts = d.split("_", 3)
            uid = parts[2]
            target_rid = parts[3] if len(parts) > 3 else ""
            with LOCK:
                _removed_gifts = [dict(r) for r in REQUESTS if r.get("uid") == uid and r.get("type") not in ("stars", "buy") and (not target_rid or r.get("id") == target_rid)]
                rids = [r["id"] for r in _removed_gifts]
            for rid in rids:
                _greq = next((r for r in _removed_gifts if r.get("id") == rid), None)
                if _greq and d.startswith("gft_ok_"):
                    log_withdraw(uid, _greq.get("name") or "", int(_greq.get("stars", 0) or 0))
                remove_request(rid)
            if d.startswith("gft_ok_"):
                try:
                    bot.send_message(int(uid), " Подарок отправлен! Проверь свои подарки в Telegram.")
                except Exception:
                    pass
                try:
                    bot.edit_message_text(" Отмечено: подарок выдан.", c.message.chat.id, c.message.message_id)
                except Exception:
                    pass
            else:
                try:
                    for _r_back in _removed_gifts:
                        if _r_back.get("type") == "gift":
                            _gid_back = _r_back.get("id_gift") or _r_back.get("gid")
                            if _gid_back:
                                grant_to(uid, "gift", _gid_back)
                    bot.send_message(int(uid), "❌ Твоя заявка на вывод отклонена админом — подарок возвращён в инвентарь.")
                except Exception:
                    pass
                try:
                    bot.edit_message_text("❌ Заявка отклонена.", c.message.chat.id, c.message.message_id)
                except Exception:
                    pass
        bot.answer_callback_query(c.id)
    except Exception as e:
        print("callback error:", e)
        try:
            bot.answer_callback_query(c.id)
        except Exception:
            pass


# ================= АРЕНА =================

def arena_round_new():
    ARENA["n"] += 1
    seed = f"arena:{int(time.time()*1000)}:{os.urandom(8).hex()}"
    ghash = hashlib.sha256(seed.encode()).hexdigest()
    return {"id": ARENA["n"], "seed": seed, "hash": ghash,
            "created": time.time(), "phase": "countdown",
            "started": None,
            "players": [], "finished": 0,
            "result": None}


def arena_draw(r):
    total = sum(pl["stake"] for pl in r["players"])
    if not r["players"] or total <= 0:
        r["phase"] = "finished"
        r["finished"] = time.time()
        r["result"] = None
        return
    h = int(hashlib.sha256(f"{r['seed']}:draw".encode()).hexdigest()[:12], 16) % total
    acc = 0
    winner = r["players"][0]
    for pl in r["players"]:
        acc += pl["stake"]
        if h < acc:
            winner = pl
            break
    win = total if len(r["players"]) < 2 else max(winner["stake"], _money_mul(total, 1.0 - ARENA_FEE))
    mx = round(win / max(1, winner["stake"]), 2)
    grant_to(winner["uid"], "stars", win)
    if len(r["players"]) >= 2:
        for pl in r["players"]:
            _pass_add_xp(pl["uid"], pl["stake"] * 0.2)
    r["phase"] = "finished"
    r["finished"] = time.time()
    win_shown = "Стример" if (PLAYERS.get(winner["uid"]) or {}).get("hideNick") else winner["name"]
    ARENA["last"] = {
        "id": r["id"],
        "name": win_shown,
        "avatar": winner["avatar"],
        "win": win,
        "mult": mx,
    }
    r["result"] = {"uid": winner["uid"], "name": win_shown,
                   "avatar": winner["avatar"], "mult": mx, "win": win,
                   "chance": round(100.0 * winner["stake"] / total, 2),
                   "hash": r["hash"], "seed": r["seed"],
                   "total": total,
                   "players": [{"name": "Стример" if (PLAYERS.get(pl["uid"]) or {}).get("hideNick") else pl["name"],
                                "uid": pl["uid"],
                                "avatar": pl.get("avatar") or "snow",
                                "stake": pl["stake"],
                                "chance": round(100.0 * pl["stake"] / total, 2)}
                               for pl in r["players"]]}
    feed_win("<b>Арена</b>", winner["uid"], winner["name"], int(winner["stake"]), float(mx), int(win),
             extra=f"🏦 Банк: {feed_money(total)} зв. · Игроков: {len(r['players'])}", img="arena",
             meta={"chance": round(100.0 * winner["stake"] / total, 1), "bank": total})
    push_live_win("arena", f"+{int(win)} ⭐", "🏟", winner["uid"], "Арена")


def arena_loop():
    while True:
        try:
            with LOCK:
                r = ARENA.get("round")
                if r:
                    now = time.time()
                    if r["phase"] == "countdown":
                        if len(r["players"]) == 1 and now - float(r.get("created", now)) >= 60:
                            solo = r["players"][0]
                            grant_to(solo["uid"], "stars", int(solo["stake"]))
                            _sp = PLAYERS.get(solo["uid"])
                            if _sp:
                                _sync_ledger_balance(solo["uid"], _sp["stars"], reason="arena_solo_refund")
                            ARENA["round"] = None
                        elif len(r["players"]) >= 2 and not r.get("started"):
                            r["started"] = now
                        elif r.get("started") and now - r["started"] >= ARENA_WAIT:
                            arena_draw(r)
                    elif r["phase"] == "finished" and r["finished"] and now - r["finished"] >= ARENA_SHOW:
                        ARENA["round"] = None
        except Exception:
            pass
        time.sleep(0.1)


def arena_state(user):
    now = time.time()
    with LOCK:
        r = ARENA.get("round")
        uid = str(user.get("id", "")) if user else ""
        my = None
        rnd = None
        if r:
            total = sum(pl["stake"] for pl in r["players"])
            if r["phase"] == "countdown":
                if r.get("started"):
                    left = max(0, int(math.ceil(ARENA_WAIT - (now - r["started"]))))
                else:
                    left = None
                phase = "countdown"
            else:
                left = max(0, int(ARENA_SHOW - (now - r["finished"])))
                phase = "finished"
            players = [
                {
                    "uid": pl["uid"],
                    "name": "Стример" if (PLAYERS.get(pl["uid"]) or {}).get("hideNick") else pl["name"],
                    "avatar": pl["avatar"],
                    "photo": ("/api/tg_photo?uid=" + str(pl.get("uid") or "")) if str(pl.get("uid") or "").isdigit() else "",
                    "tgColor": int((PLAYERS.get(pl["uid"]) or {}).get("tgColor")) if (PLAYERS.get(pl["uid"]) or {}).get("tgColor") is not None else (int(pl["uid"]) % 7 if str(pl.get("uid") or "").isdigit() else 5),
                    "stake": pl["stake"],
                    "chance": round(100.0 * pl["stake"] / total, 2) if total else 0,
                }
                for pl in r["players"]
            ]
            for pl in players:
                if pl["uid"] == uid:
                    my = {"stake": pl["stake"], "chance": pl["chance"]}
            rnd = {"id": r["id"], "phase": phase, "left": left, "hash": r["hash"],
                   "players": players, "total": total,
                   "result": r["result"] if phase == "finished" else None,
                   "maxp": ARENA_MAXP}
        last = ARENA.get("last")
        p = PLAYERS.get(uid)
        return {"ok": True, "round": rnd, "last": last,
                "stars": int(p.get("stars", 0) or 0) if p else None}


# ================= API =================

class ApiHandler(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"
    timeout = 15

    def _reply(self, code, body, ctype="application/json; charset=utf-8"):
        ae = (self.headers.get("Accept-Encoding") or "").lower()
        use_gzip = "gzip" in ae and len(body) > 1024
        if use_gzip:
            body = gzip.compress(body, compresslevel=5)
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        if use_gzip:
            self.send_header("Content-Encoding", "gzip")
            self.send_header("Vary", "Accept-Encoding")
        if "text/html" in ctype:
            self.send_header("Cache-Control", "no-store, no-cache, must-revalidate, max-age=0")
        self.send_header("Access-Control-Allow-Origin", PUBLIC_URL)
        self.send_header("Access-Control-Allow-Methods", "GET, POST, OPTIONS")
        self.send_header("Access-Control-Allow-Headers", "Content-Type, X-Init-Data")
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Connection", "close")
        self.end_headers()
        try:
            self.wfile.write(body)
        except Exception:
            pass

    def do_OPTIONS(self):
        self._reply(204, b"")

    def do_GET(self):
        if str(getattr(self, "path", "")).split("?")[0] == "/api/giveaway/leaderboard":
            _body = _gw_json.dumps(_gw_leaderboard(), ensure_ascii=False).encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "application/json; charset=utf-8")
            self.send_header("Cache-Control", "no-store")
            self.send_header("Content-Length", str(len(_body)))
            self.end_headers()
            self.wfile.write(_body)
            return
        try:
            if self.path.startswith("/api/leaderboard"):
                ensure_season()
                now = time.time()
                with LOCK:
                    players = [dict(p) for p in PLAYERS.values()]
                online = sum(1 for p in players if now - float(p.get("ts", 0) or 0) < ONLINE_SEC)
                players.sort(key=lambda p: (int(p.get("best", 0) or 0), int(p.get("stars", 0) or 0)), reverse=True)
                top = [
                    {
                        "id": p["id"],
                        "name": "Стример" if p.get("hideNick") else ((p.get("name") or "").strip() or (("@" + p["username"]) if p.get("username") else "Игрок")),
                        "best": int(p.get("best", 0) or 0),
                        "wallet": None if p.get("hideBal") else int(p.get("stars", 0) or 0),
                        "hideNick": bool(p.get("hideNick", False)),
                        "hideBal": bool(p.get("hideBal", False)),
                        "avatar": p.get("avatar") or "snow",
                        "photo": ("/api/tg_photo?uid=" + str(p.get("id") or "")) if str(p.get("id") or "").isdigit() else "",
                        "tgColor": int(p["tgColor"]) if p.get("tgColor") is not None else (int(p["id"]) % 7 if str(p.get("id") or "").isdigit() else 5),
                        "lvl": player_level(p),
                        "online": (now - float(p.get("ts", 0) or 0)) < ONLINE_SEC,
                    }
                    for p in players
                ]
                self._reply(
                    200,
                    json.dumps({"ok": True, "online": online, "total": len(players), "top": top}, ensure_ascii=False).encode("utf-8"),
                )
            elif self.path.startswith("/api/live_wins"):
                with LOCK:
                    items = list(LIVE_WINS[-20:])
                self._reply(200, json.dumps({"ok": True, "items": items}, ensure_ascii=False).encode("utf-8"))
            elif self.path.startswith("/api/nft_img"):
                try:
                    gid = dict(parse_qsl(self.path.split("?", 1)[1])).get("id", "").strip().lower()
                except Exception:
                    gid = ""
                if not _gha_re.fullmatch(r"[a-z0-9]{2,40}-\d{1,8}", gid):
                    self._reply(404, b"")
                    return
                os.makedirs(GIFT_IMG_DIR, exist_ok=True)
                cpath = os.path.join(GIFT_IMG_DIR, gid + ".webp")
                raw_im = b""
                if os.path.exists(cpath) and os.path.getsize(cpath) > 120:
                    with open(cpath, "rb") as f:
                        raw_im = f.read()
                else:
                    for cand_u in (
                        "https://" + "nft." + "fragment.com" + "/gift/" + gid + ".medium.jpg",
                        "https://" + "nft." + "fragment.com" + "/gift/" + gid + ".webp",
                    ):
                        try:
                            req = urllib.request.Request(cand_u, headers={"User-Agent": "Mozilla/5.0"})
                            with urllib.request.urlopen(req, timeout=6) as resp:
                                got = resp.read()
                            if got and len(got) > 120:
                                raw_im = got
                                with open(cpath, "wb") as f:
                                    f.write(got)
                                break
                        except Exception:
                            continue
                if raw_im:
                    self.send_response(200)
                    self.send_header("Content-Type", _v910_detect_ctype(raw_im))
                    self.send_header("Content-Length", str(len(raw_im)))
                    self.send_header("Cache-Control", "public, max-age=86400")
                    self.send_header("Connection", "close")
                    self.end_headers()
                    self.wfile.write(raw_im)
                else:
                    self._reply(404, b"")
                return
            elif self.path.startswith("/api/nft_lottie"):
                try:
                    gid = dict(parse_qsl(self.path.split("?", 1)[1])).get("id", "").strip().lower()
                except Exception:
                    gid = ""
                if not _gha_re.fullmatch(r"[a-z0-9]{2,40}-\d{1,8}", gid):
                    self._reply(404, b"{\"ok\": false}")
                    return
                os.makedirs(GIFT_IMG_DIR, exist_ok=True)
                cache_path = os.path.join(GIFT_IMG_DIR, gid + ".lottie.json")
                raw_json = b""
                if os.path.exists(cache_path) and os.path.getsize(cache_path) > 300:
                    with open(cache_path, "rb") as f:
                        raw_json = f.read()
                else:
                    try:
                        req = urllib.request.Request(
                            "https://" + "nft." + "fragment.com" + "/gift/" + gid + ".lottie.json",
                            headers={"User-Agent": "Mozilla/5.0", "Accept": "application/json"},
                        )
                        with urllib.request.urlopen(req, timeout=15) as resp:
                            raw_json = resp.read()
                        if raw_json and b"\"layers\"" in raw_json:
                            with open(cache_path, "wb") as f:
                                f.write(raw_json)
                    except Exception:
                        raw_json = b""
                if raw_json and b"\"layers\"" in raw_json:
                    self._reply(200, raw_json, "application/json; charset=utf-8")
                else:
                    self._reply(404, b"{\"ok\": false}")
                return
            elif self.path.startswith("/api/tg_photo"):
                try:
                    q_uid = dict(parse_qsl(self.path.split("?", 1)[1])).get("uid", "") if "?" in self.path else ""
                except Exception:
                    q_uid = ""
                raw_img = _v907_fetch_photo_bytes(q_uid)
                if raw_img:
                    self.send_response(200)
                    self.send_header("Content-Type", _v910_detect_ctype(raw_img))
                    self.send_header("Content-Length", str(len(raw_img)))
                    self.send_header("Cache-Control", "public, max-age=3600")
                    self.send_header("Connection", "close")
                    self.end_headers()
                    self.wfile.write(raw_img)
                else:
                    self._reply(404, b"")
                return
            elif self.path.startswith("/api/gift_tgs"):
                try:
                    fid = dict(parse_qsl(self.path.split("?", 1)[1])).get("fid", "").strip() if "?" in self.path else ""
                except Exception:
                    fid = ""
                raw_tgs = _gha_download_tg_file(fid)
                if not raw_tgs:
                    self._reply(404, b"{\"ok\": false}")
                    return
                try:
                    raw_json = _gha_gzip.decompress(raw_tgs) if raw_tgs[:2] == b"\x1f\x8b" else raw_tgs
                    self._reply(200, raw_json, "application/json; charset=utf-8")
                except Exception:
                    self._reply(404, b"{\"ok\": false}")
                return
                try:
                    finfo = bot.get_file(fid)
                    raw_tgs = bot.download_file(finfo.file_path)
                    raw_json = _gha_gzip.decompress(raw_tgs) if raw_tgs[:2] == b"\x1f\x8b" else raw_tgs
                    self._reply(200, raw_json, "application/json; charset=utf-8")
                except Exception:
                    self._reply(404, b"{\"ok\": false}")
                return
            elif self.path.startswith("/api/gift_thumb"):
                try:
                    fid = dict(parse_qsl(self.path.split("?", 1)[1])).get("fid", "").strip() if "?" in self.path else ""
                except Exception:
                    fid = ""
                raw_th = _gha_download_tg_file(fid)
                if not raw_th:
                    self._reply(404, b"")
                    return
                self.send_response(200)
                self.send_header("Content-Type", _v910_detect_ctype(raw_th))
                self.send_header("Content-Length", str(len(raw_th)))
                self.send_header("Cache-Control", "public, max-age=86400")
                self.send_header("Connection", "close")
                self.end_headers()
                self.wfile.write(raw_th)
                return
            elif self.path.startswith("/api/giftimg"):
                try:
                    u = dict(parse_qsl(self.path.split("?", 1)[1])).get("u", "")
                except Exception:
                    u = ""
                if not u or len(u) > 80 or not u.endswith(".webp") or not u[:-5].isalnum():
                    self._reply(404, b'{"ok": false}')
                    return
                gp = os.path.join(GIFT_IMG_DIR, u)
                if not os.path.exists(gp):
                    self._reply(404, b'{"ok": false}')
                    return
                with open(gp, "rb") as f:
                    gdata = f.read()
                self.send_response(200)
                self.send_header("Content-Type", "image/webp")
                self.send_header("Content-Length", str(len(gdata)))
                self.send_header("Cache-Control", "public, max-age=86400")
                self.send_header("Connection", "close")
                self.end_headers()
                self.wfile.write(gdata)
            elif self.path.startswith("/api/requests"):
                q_init = dict(parse_qsl(self.path.split("?", 1)[1])).get("initData", "") if "?" in self.path else ""
                u_adm = validate_init_data(self.headers.get("X-Init-Data", "") or q_init)
                if not u_adm or int(u_adm.get("id", 0)) != ADMIN_ID:
                    self._reply(403, b'{"ok": false, "error": "forbidden"}')
                    return
                with LOCK:
                    lst = list(REQUESTS)
                self._reply(200, json.dumps({"ok": True, "list": lst, "activity": get_activity_stats()}, ensure_ascii=False).encode("utf-8"))
            else:
                _base_dir = os.path.dirname(os.path.abspath(__file__))
                _live_cands = [p for p in (os.path.join(_base_dir, 'index.html'), '/data/index.html') if os.path.isfile(p)]
                if _live_cands:
                    _newest = max(_live_cands, key=os.path.getmtime)
                    _mt = os.path.getmtime(_newest)
                    if _newest != getattr(ApiHandler, '_cached_html_path', '') or _mt != getattr(ApiHandler, '_cached_html_mtime', 0):
                        with open(_newest, 'rb') as f:
                            ApiHandler._cached_html = f.read()
                        ApiHandler._cached_html_path = _newest
                        ApiHandler._cached_html_mtime = _mt
                if not hasattr(ApiHandler, "_cached_html"):
                    base = os.path.dirname(os.path.abspath(__file__))
                    roots = []
                    cands = [p for p in (os.path.join(base, 'index.html'), '/data/index.html') if os.path.isfile(p)]  # v810: newest index.html
                    found = max(cands, key=os.path.getmtime) if cands else None
                    for r in (() if found else (base, os.getcwd(), '/app', os.path.dirname(base), '/data')):
                        if r and os.path.isdir(r) and r not in roots:
                            roots.append(r)
                    # v811: keep newest found index.html
                    for r in roots:
                        for dirpath, dirnames, filenames in os.walk(r):
                            if dirpath[len(r):].count(os.sep) > 3:
                                dirnames[:] = []
                                continue
                            for fn in filenames:
                                if fn.lower() in ("index.html", "index.html.txt"):
                                    found = os.path.join(dirpath, fn)
                                    break
                            if found:
                                break
                        if found:
                            break
                    if found:
                        ApiHandler._cached_html_path = found
                        ApiHandler._cached_html_mtime = os.path.getmtime(found)
                        with open(found, "rb") as f:
                            ApiHandler._cached_html = f.read()
                html_bytes = getattr(ApiHandler, "_cached_html", None)
                if html_bytes:
                    self._reply(200, html_bytes, "text/html; charset=utf-8")
                else:
                    self._reply(404, b"index.html not found", "text/plain")
        except Exception as e:
            print("GET error:", e)
            self._reply(500, b'{"ok": false}')



    def do_POST(self):
        try:
            length = min(int(self.headers.get("Content-Length", 0) or 0), 1024 * 1024)
            raw = self.rfile.read(length) if length else b"{}"
            try:
                data = json.loads(raw)
            except Exception:
                data = {}

            if self.path.startswith("/api/requests/done"):
                user = validate_init_data(data.get("initData", "") or self.headers.get("X-Init-Data", ""))
                if not user or int(user.get("id", 0)) != ADMIN_ID:
                    self._reply(403, b'{"ok": false, "error": "forbidden"}')
                    return
                rid = data.get("id")
                cancel = bool(data.get("cancel"))
                mode = data.get("mode") or ""
                req = None
                with LOCK:
                    req = next((r for r in REQUESTS if r.get("id") == rid), None)
                uid = str(req.get("uid") or "") if req else ""
                if req and mode == "auto" and req.get("type") != "stars":
                    gid = req.get("id_gift") or req.get("gid")
                    sent = send_real_gift(uid, gid) if gid else False
                    if not sent and gid:
                        grant_to(uid, "gift", gid)
                    msg_ok = "🎁 Подарок отправлен тебе!\nОт @MishkaRunGame_bot ❤️"
                    msg_no = "🎁 Подарок возвращён в инвентарь (не хватило звёзд на балансе бота)."
                    try:
                        bot.send_message(int(uid), msg_ok if sent else msg_no)
                    except Exception:
                        pass
                    log_withdraw(uid, req.get("name") or "", int(req.get("stars", 0) or 0) or int(req.get("n", 0) or 0))
                    remove_request(rid)
                    notify_admin(f"🎁 Автоподарок выдан: {esc(req.get('name'))} — {_gift_display_name(gid)}")
                    self._reply(200, b'{"ok": true}')
                    return
                if req and cancel:
                    uid = str(req.get("uid") or "")
                    remove_request(rid)
                    if req.get("type") == "stars":
                        grant_to(uid, "stars", int(req.get("n", 0) or 0))
                        with LOCK:
                            _rp = PLAYERS.get(uid)
                            if _rp:
                                _sync_ledger_balance(uid, _rp["stars"], reason="wd_reject_stars")
                        try:
                            bot.send_message(int(uid), "❌ Заявка на вывод отклонена — звёзды вернулись на баланс.")
                        except Exception:
                            pass
                    elif req.get("type") == "gift":
                        gid = req.get("id_gift") or req.get("gid")
                        if gid:
                            grant_to(uid, "gift", gid)
                        try:
                            bot.send_message(int(uid), "❌ Заявка отклонена — подарок вернулся в инвентарь. Открой игру заново.")
                        except Exception:
                            pass
                    elif req.get("type") == "buy":
                        grant_to(uid, "stars", int(req.get("n", 0) or 0))
                        with LOCK:
                            _bp = PLAYERS.get(uid)
                            if _bp:
                                _sync_ledger_balance(uid, _bp["stars"], reason="wd_reject_buy")
                        try:
                            bot.send_message(int(uid), f"❌ Заявка отклонена — {req.get('n', 0)} зв. возвращены. Открой игру заново.")
                        except Exception:
                            pass
                    notify_admin(f"❌ Заявка отклонена в приложении (игрок {esc(req.get('name'))})")
                elif req:
                    if req.get("type") == "stars":
                        log_withdraw(str(req.get("uid") or ""), req.get("name") or "", int(req.get("n", 0) or 0))
                    elif req.get("type") in ("gift", "buy"):
                        amt = int(req.get("stars", 0) or 0) or int(req.get("n", 0) or 0)
                        log_withdraw(str(req.get("uid") or ""), req.get("name") or "", amt)
                    remove_request(rid)
                    uid = str(req.get("uid") or "")
                    if req.get("type") in ("buy", "gift"):
                        try:
                            bot.send_message(int(uid), " Подарок отправлен админом! Проверь чат с ботом.")
                        except Exception:
                            pass
                self._reply(200, b'{"ok": true}')

            elif self.path.startswith("/api/sync"):
                user = validate_init_data(data.get("initData", ""))
                if not user:
                    self._reply(401, b'{"ok": false, "error": "auth"}')
                    return
                if MAINTENANCE and int(user.get("id", 0)) != ADMIN_ID:
                    self._reply(503, json.dumps({"ok": False, "error": "maintenance", "message": "Бот обновляется"}, ensure_ascii=False).encode("utf-8"))
                    return
                uid = str(user.get("id", ""))
                uname = (user.get("username") or "").lstrip("@")
                if uname:
                    with LOCK:
                        p = PLAYERS.get(uid)
                        if p and p.get("username") != uname:
                            p["username"] = uname
                            save_players()
                        changed = False
                        for r in REQUESTS:
                            if r.get("uid") == uid and r.get("username") != uname:
                                r["username"] = uname
                                changed = True
                        if changed:
                            save_json(REQUESTS_FILE, REQUESTS)
                _remember_user_id(uid)
                touch_user_throttled(uid)  # V837
                rec = merge_user(user, data)
                if not rec:
                    self._reply(400, b'{"ok": false, "error": "bad user"}')
                    return
                if int(data.get("runDone", 0) or 0) > 0 or int(data.get("best", 0) or 0) > 0:
                    qprog(uid, "run", 1)
                if int(data.get("best", 0) or 0) > 0:
                    qprog(uid, "runbest", int(data.get("best", 0) or 0), mode="max")
                old_best = int(rec.get("_prevBest", rec.get("best", 0)) or 0)
                if int(data.get("best", 0) or 0) > old_best and int(data.get("best", 0) or 0) >= 200:
                    _pass_add_xp(uid, 1.0)
                lvl = player_level(rec)
                now = time.time()
                with LOCK:  # v810: lock TOWER_GAMES read
                    online = sum(1 for p in PLAYERS.values()
                                 if now - float(p.get("ts", 0) or 0) < ONLINE_SEC)
                    tg = dict(TOWER_GAMES[uid]) if uid in TOWER_GAMES else None
                tower_active = None
                if tg:
                    tower_active = {"id": uid, "bet": tg["bet"], "floor": tg["floor"],
                                    "hash": tg["hash"]}
                payload = {"ok": True,
                           "you": {"id": rec["id"], "name": rec["name"], "stars": rec["stars"],
                                   "best": rec["best"], "inv": rec.get("inv", []),
                                   "skins": rec.get("skins", []), "currentSkin": rec.get("currentSkin"),
                                   "avatar": rec.get("avatar") or "snow",
                                   "boostUntil": rec.get("boostUntil", 0), "level": lvl,
                                   "passXp": rec.get("passXp", 0),
                                   "dailyDay": rec.get("dailyDay") or "",
                                   "dailyStreak": int(rec.get("dailyStreak", 0) or 0),
                                   "wheelDay": rec.get("wheelDay") or "",
                                   "hideNick": bool(rec.get("hideNick", False)),
                                   "hideBal": bool(rec.get("hideBal", False)),
                                   "seasonPts": rec.get("seasonPts", 0)},
                                   "towerActive": tower_active,
                           "grant": [],
                           "online": online, "total": len(PLAYERS),
                           "week": SEASON.get("num", "")}
                self._reply(200, json.dumps(payload, ensure_ascii=False).encode("utf-8"))

            elif self.path.startswith("/api/promo"):
                user = validate_init_data(data.get("initData", "") or self.headers.get("X-Init-Data", ""))
                if not user:
                    self._reply(401, b'{"ok": false, "error": "auth"}')
                    return
                uid = str(user.get("id", ""))
                raw_code = str(data.get("code", "")).strip().upper()
                code = "".join(ch for ch in raw_code if not ch.isspace())[:20]
                reward = 0
                err = None
                if not code or len(code) < 3:
                    err = "nocode"
                else:
                    with LOCK:
                        if uid not in PLAYERS:
                            grant_or_create(uid, "stars", 0)
                        pr = PROMOS.get(code)
                        if not pr:
                            err = "nocode"
                        else:
                            used = pr.setdefault("used", [])
                            if uid in used:
                                err = "used"
                            elif len(used) >= int(pr.get("uses", 0)):
                                err = "max"
                            elif not _claim_req_once(uid, data, f"promo_{code}"):
                                err = "used"
                            else:
                                used.append(uid)
                                save_json(PROMOS_FILE, PROMOS)
                                reward = int(pr.get("reward", 0))
                if err:
                    self._reply(200, json.dumps({"ok": False, "error": err}).encode("utf-8"))
                    return
                grant_to(uid, "stars", reward)
                with LOCK:
                    _pp = PLAYERS.get(uid)
                    stars_now = int(_pp.get("stars", 0) or 0) if _pp else reward
                    if _pp:
                        _sync_ledger_balance(uid, stars_now, reason=f"promo_{code}", req_id=data.get("reqId"))
                try:
                    bot.send_message(int(uid), f" Промокод {code} активирован! +{reward} зв. уже в игре.")
                except Exception:
                    pass
                notify_admin(f" Промокод {code}: {esc(display_name(user))} (@{(user.get('username') or '').lstrip('@')}, ID {uid}) → +{reward} ⭐")
                self._reply(200, json.dumps({"ok": True, "reward": reward, "stars": stars_now}).encode("utf-8"))

            elif self.path.startswith("/api/buygift"):
                user = validate_init_data(data.get("initData", ""))
                if not user:
                    self._reply(401, b'{"ok": false, "error": "auth"}')
                    return
                uid = str(user.get("id", ""))
                gid = str(data.get("gift") or "")
                if gid.startswith("tg_"):
                    mlist = refresh_gift_market()
                    mg = next((x for x in mlist if x["id"] == gid[3:]), None)
                    if not mg:
                        self._reply(200, json.dumps({"ok": False, "error": "nogift", "message": "Подарок не найден"}, ensure_ascii=False).encode("utf-8"))
                        return
                    if mg.get("total") and mg.get("left") is not None and mg["left"] <= 0:
                        self._reply(200, b'{"ok": false, "error": "soldout"}')
                        return
                    price = int(mg["price"])
                    with LOCK:
                        me = PLAYERS.get(uid)
                        if not me:
                            self._reply(200, b'{"ok": false, "error": "nouser"}')
                            return
                        if int(me.get("stars", 0) or 0) < price:
                            self._reply(200, json.dumps({"ok": False, "error": "stars", "message": "Недостаточно звёзд на балансе"}, ensure_ascii=False).encode("utf-8"))
                            return
                        if not _claim_req_once(uid, data, f"buygift_{mg['id']}"):
                            self._reply(200, json.dumps({"ok": False, "error": "duplicate", "message": "Покупка уже обработана"}, ensure_ascii=False).encode("utf-8"))
                            return
                        me["stars"] = int(me.get("stars", 0) or 0) - price
                        _sync_ledger_balance(uid, me["stars"], reason="buygift_tg", req_id=data.get("reqId"))
                        me["ts"] = time.time()
                        save_players(immediate=True)
                        stars = me["stars"]
                    def _deliver_bought_gift(_uid, _user, _mg, _price):
                        sent = send_real_gift(_uid, _mg["id"])
                        if sent:
                            try:
                                bot.send_message(int(_uid), "🎁 Настоящий подарок Telegram отправлен тебе!\nПроверь чат с ботом ❤️")
                            except Exception:
                                pass
                            notify_admin(f"🎁 Реальный подарок отправлен: {esc(_user.get('username') or _uid)} — {_gift_display_name(_mg['id'])} ({_mg['tg']} зв. в TG, продан за {_price} зв.)")
                        else:
                            req = {"uid": _uid, "type": "buy",
                                   "gift": f"{_gift_display_name(_mg['id'])} ({_mg['tg']} зв.)",
                                   "n": _price, "name": display_name(_user),
                                   "username": (_user.get("username") or "").lstrip("@")}
                            add_request(req)
                            notify_admin_request(req)
                    threading.Thread(target=_deliver_bought_gift, args=(uid, dict(user), dict(mg), price), daemon=True).start()
                    self._reply(200, json.dumps({"ok": True, "stars": stars, "sent": True, "queued": True}).encode("utf-8"))
                    return
                g = GIFT_CATALOG.get(gid)
                if not g:
                    self._reply(200, json.dumps({"ok": False, "error": "nogift", "message": "Подарок не найден"}, ensure_ascii=False).encode("utf-8"))
                    return
                price = int(g["price"])
                with LOCK:
                    me = PLAYERS.get(uid)
                    if not me:
                        self._reply(200, b'{"ok": false, "error": "nouser"}')
                        return
                    if int(me.get("stars", 0) or 0) < price:
                        self._reply(200, json.dumps({"ok": False, "error": "stars", "message": "Недостаточно звёзд на балансе"}, ensure_ascii=False).encode("utf-8"))
                        return
                    if not _claim_req_once(uid, data, f"buygift_{gid}"):
                        self._reply(200, json.dumps({"ok": False, "error": "duplicate", "message": "Покупка уже обработана"}, ensure_ascii=False).encode("utf-8"))
                        return
                    me["stars"] = int(me.get("stars", 0) or 0) - price
                    _inv_add_item(me, gid)
                    _sync_ledger_balance(uid, me["stars"], reason="buygift_cat", req_id=data.get("reqId"))
                    me["ts"] = time.time()
                    save_players(immediate=True)
                    stars = me["stars"]
                self._reply(200, json.dumps({"ok": True, "stars": stars}).encode("utf-8"))

            
            elif self.path.startswith("/api/nft/buy"):
                user = validate_init_data(data.get("initData", "") or self.headers.get("X-Init-Data", ""))
                if not user:
                    self._reply(401, b'{"ok": false, "error": "auth"}')
                    return
                uid = str(user.get("id", ""))
                lot_id = str(data.get("id") or "").strip().lower()
                if not _gha_re.fullmatch(r"[a-z0-9]{2,40}-\d{1,8}", lot_id):
                    self._reply(200, json.dumps({"ok": False, "error": "bad_lot", "message": "Неверный лот"}, ensure_ascii=False).encode("utf-8"))
                    return
                slug_p, num_p = lot_id.rsplit("-", 1)
                meta = _gha_enrich_nft_meta(slug_p, int(num_p), int(data.get("price") or 0))
                if not meta or int(meta.get("price") or 0) <= 0:
                    self._reply(200, json.dumps({"ok": False, "error": "soldout", "message": "Лот уже недоступен"}, ensure_ascii=False).encode("utf-8"))
                    return
                cost = int(meta["price"])
                title = str(data.get("name") or slug_p)[:48] + f" #{meta['num']}"
                with LOCK:
                    me = PLAYERS.get(uid)
                    if not me:
                        self._reply(200, b'{"ok": false, "error": "nouser"}')
                        return
                    cur_stars = int(me.get("stars", 0) or 0)
                    if cur_stars < cost:
                        self._reply(200, json.dumps({"ok": False, "error": "stars", "message": f"Нужно {cost} зв., у тебя {cur_stars}"}, ensure_ascii=False).encode("utf-8"))
                        return
                    if not _claim_req_once(uid, data, f"nft_buy_{lot_id}"):
                        self._reply(200, json.dumps({"ok": False, "error": "duplicate", "message": "Покупка уже выполнена"}, ensure_ascii=False).encode("utf-8"))
                        return
                    me["stars"] = cur_stars - cost
                    inv_norm = _inv_norm_list(me.get("inv", []))
                    inv_item = {
                        "uid": f"nft_{int(time.time() * 1000)}_{secrets.token_hex(3)}",
                        "gid": lot_id,
                        "name": title,
                        "emoji": "💎",
                        "price": cost,
                        "backdrop": meta.get("backdrop") or "",
                        "model": meta.get("model") or "",
                    }
                    inv_norm.append(inv_item)
                    me["inv"] = inv_norm
                    _sync_ledger_balance(uid, me["stars"], reason=f"nft_buy_{lot_id}", req_id=data.get("reqId"))
                    me["ts"] = time.time()
                    save_players(immediate=True)
                    stars_after = int(me["stars"])
                push_live_win("gift", f"{title} ({cost} ⭐)", "💎", uid, "NFT Маркет")
                _gw_invalidate_prize_cache(str(data.get("id") or ""))
                self._reply(200, json.dumps({"ok": True, "stars": stars_after, "inv": inv_norm, "item": inv_item}, ensure_ascii=False).encode("utf-8"))
                return
            elif self.path.startswith("/api/nft/market"):
                self._reply(200, json.dumps(_mkt_v12_query(data), ensure_ascii=False).encode("utf-8"))
                return
            elif self.path.startswith("/api/nft/listings"):
                slug = str(data.get("slug") or "").strip().lower()
                gift_id = str(data.get("gift_id") or data.get("id") or "").strip()
                offset = str(data.get("offset") or "")
                sort_asc = bool(data.get("sortAsc", True))
                page_res = _gha_fetch_resale_page(gift_id, slug=slug, offset=offset, sort_asc=sort_asc)
                self._reply(200, json.dumps({
                    "ok": True,
                    "ts": int(time.time() * 1000),
                    "items": page_res["items"],
                    "nextOffset": page_res["nextOffset"],
                    "count": page_res["count"],
                    "needSession": page_res["needSession"],
                    "err": page_res.get("err", ""),
                }, ensure_ascii=False).encode("utf-8"))
                return
            elif self.path.startswith("/api/gifts"):
                if not validate_init_data(data.get("initData", "") or self.headers.get("X-Init-Data", "")):
                    self._reply(401, b'{"ok": false, "error": "auth"}')
                    return
                if not _rate_ok(f"gifts:{self.client_address[0]}", 1.0):
                    self._reply(429, b'{"ok": false, "error": "rate"}')
                    return
                lst = refresh_gift_market()
                self._reply(200, json.dumps({"ok": True, "gifts": lst}, ensure_ascii=False).encode("utf-8"))


            elif self.path.startswith("/api/request"):
                user = validate_init_data(data.get("initData", "") or self.headers.get("X-Init-Data", ""))
                if not user:
                    self._reply(401, b'{"ok": false, "error": "auth"}')
                    return
                req = data.get("req") or ({"type": data.get("type"), "id": data.get("gift_id") or data.get("gid"), "gift": data.get("gift") or ""} if data.get("type") else {})
                req["uid"] = str(user.get("id", "")) or str(req.get("uid", ""))
                req["username"] = (user.get("username") or "").lstrip("@")
                req["name"] = display_name(user)
                if req.get("type") == "gift":
                    gid = str(req.get("id") or req.get("gid") or req.get("gift_id") or data.get("gid") or data.get("gift_id") or "")
                    item_uid = str(data.get("item_uid") or req.get("item_uid") or "")
                    item_idx = data.get("index")
                    uid = str(user.get("id", ""))
                    with LOCK:
                        me = PLAYERS.get(uid)
                        if not me:
                            self._reply(200, json.dumps({"ok": False, "error": "nogift", "message": "Подарок не найден"}, ensure_ascii=False).encode("utf-8"))
                            return
                        picked = _inv_pop_item(me, item_uid=item_uid, gid=gid, index=item_idx)
                        if not picked:
                            self._reply(200, json.dumps({"ok": False, "error": "nogift", "message": "Подарок не найден"}, ensure_ascii=False).encode("utf-8"))
                            return
                        gid = picked["gid"]
                        req["gift"] = req.get("gift") or picked["name"]
                        req["stars"] = int(picked.get("price") or 0)
                        save_players(immediate=True)
                    req["id_gift"] = gid
                if req.get("type") == "stars":
                    try:
                        n = int(req.get("n", 0) or 0)
                    except Exception:
                        n = 0
                    if n < WD_MIN or n > WD_MAX:
                        self._reply(200, json.dumps({"ok": False, "error": "range"}).encode("utf-8"))
                        return
                    uid = str(user.get("id", ""))
                    with LOCK:
                        me = PLAYERS.get(uid)
                        if not me or int(me.get("stars", 0) or 0) < n:
                            self._reply(200, json.dumps({"ok": False, "error": "stars"}).encode("utf-8"))
                            return
                        if not _claim_req_once(uid, data, "wd_stars"):
                            self._reply(200, json.dumps({"ok": False, "error": "duplicate"}).encode("utf-8"))
                            return
                        me["stars"] = int(me.get("stars", 0) or 0) - n
                        stars_after = int(me["stars"])
                        _sync_ledger_balance(uid, stars_after, reason="withdraw_stars", req_id=data.get("reqId"))
                        me["ts"] = time.time()
                        save_players(immediate=True)
                    add_request(req)
                    notify_admin_request(req)
                    self._reply(200, json.dumps({"ok": True, "stars": stars_after}).encode("utf-8"))
                    return
                rid = add_request(req)
                if rid:
                    notify_admin_request(req)
                with LOCK:
                    _me_req = PLAYERS.get(str(user.get("id", ""))) or {}
                    _st_req = int(_me_req.get("stars", 0) or 0)
                    _inv_req = list(_me_req.get("inv", []) or [])
                self._reply(200, json.dumps({"ok": True, "id": rid, "stars": _st_req, "inv": _inv_req}, ensure_ascii=False).encode("utf-8"))

            elif self.path.startswith("/api/tower/start"):
                user = validate_init_data(data.get("initData", ""))
                if not user:
                    self._reply(401, b'{"ok": false, "error": "auth"}')
                    return
                uid = str(user.get("id", ""))
                try:
                    bet = int(data.get("bet") or 0)
                except Exception:
                    bet = 0
                if bet < TOWER_BET_MIN or bet > TOWER_BET_MAX:
                    self._reply(200, json.dumps({"ok": False, "error": "range", "message": "Сумма вне допустимого диапазона"}, ensure_ascii=False).encode("utf-8"))
                    return
                with LOCK:
                    me = PLAYERS.get(uid)
                    if not me:
                        self._reply(200, b'{"ok": false, "error": "nouser"}')
                        return
                    stale = TOWER_GAMES.get(uid)
                    if stale and time.time() - stale.get("created", 0) > 900:
                        me["stars"] = int(me.get("stars", 0) or 0) + int(stale.get("bet", 0) or 0)
                        _sync_ledger_balance(uid, me["stars"], reason="tower_stale_start")
                        TOWER_GAMES.pop(uid, None)
                        save_players(immediate=True)
                        tw_log("stale_refund", uid, bet=stale.get("bet"), reason="timeout")
                    if uid in TOWER_GAMES:
                        self._reply(200, b'{"ok": false, "error": "busy"}')
                        return
                    if int(me.get("stars", 0) or 0) < bet:
                        self._reply(200, json.dumps({"ok": False, "error": "stars", "message": "Недостаточно звёзд на балансе"}, ensure_ascii=False).encode("utf-8"))
                        return
                    if not _rate_ok(f"tw_start:{uid}", 0.35) or not _claim_req_once(uid, data, "tower_start"):
                        self._reply(200, json.dumps({"ok": False, "error": "duplicate", "message": "Запрос уже обработан"}, ensure_ascii=False).encode("utf-8"))
                        return
                    me["stars"] = int(me.get("stars", 0) or 0) - bet
                    _sync_ledger_balance(uid, me["stars"], reason="tower_start", req_id=data.get("reqId"))
                    me["ts"] = time.time()
                    save_players(immediate=True)
                    stars = me["stars"]
                    seed = f"{uid}:{int(time.time() * 1000)}:{os.urandom(8).hex()}"
                    ghash = hashlib.sha256(seed.encode()).hexdigest()
                    TOWER_GAMES[uid] = {"bet": bet, "seed": seed, "hash": ghash,
                                        "floor": 0, "path": [], "created": time.time()}
                tw_save_state()
                tw_log("start", uid, bet=bet, hash=ghash)
                self._reply(200, json.dumps({"ok": True, "stars": stars,
                                             "game": {"bet": bet, "floor": 0, "hash": ghash}}).encode("utf-8"))

            elif self.path.startswith("/api/tower/pick"):
                user = validate_init_data(data.get("initData", ""))
                if not user:
                    self._reply(401, b'{"ok": false, "error": "auth"}')
                    return
                uid = str(user.get("id", ""))
                try:
                    door = int(data.get("door", -1))
                except Exception:
                    door = -1
                with LOCK:
                    g = TOWER_GAMES.get(uid)
                    if not g:
                        self._reply(200, b'{"ok": false, "error": "nogame"}')
                        return
                    if door < 0 or door > 2:
                        self._reply(200, b'{"ok": false, "error": "bad"}')
                        return
                    if not _rate_ok(f"tw_pick:{uid}", 0.25) or not _claim_req_once(uid, data, "tower_pick"):
                        self._reply(200, json.dumps({"ok": False, "error": "duplicate", "message": "Ход уже обработан"}, ensure_ascii=False).encode("utf-8"))
                        return
                    floor = int(g["floor"])
                    if floor >= TOWER_FLOORS:
                        self._reply(200, b'{"ok": false, "error": "top"}')
                        return
                    me = PLAYERS.get(uid)
                    if me:
                        me["ts"] = time.time()
                        save_players()
                    if door != tw_safe(g["seed"], floor):
                        seed, ghash, tbet = g["seed"], g["hash"], g["bet"]
                        safe = tw_safe(g["seed"], floor)
                        tfloor = floor
                        TOWER_GAMES.pop(uid, None)
                        tw_save_state()
                        tw_log("boom", uid, bet=tbet, floor=tfloor, door=door, seed=seed)
                        self._reply(200, json.dumps({"ok": True, "boom": True, "safe": safe,
                                                     "floor": tfloor, "bet": tbet,
                                                     "seed": seed, "hash": ghash}).encode("utf-8"))
                        return
                    floor += 1
                    g["floor"] = floor
                    g.setdefault("path", []).append(door)
                    mult = TOWER_MULTS[floor - 1]
                    tw_save_state()
                    tw_log("pick", uid, door=door, floor=floor, mult=mult)
                    if floor >= TOWER_FLOORS:
                        win = min(TOWER_MAX_WIN, _money_mul(g["bet"], mult))
                        seed, ghash, tbet = g["seed"], g["hash"], g["bet"]
                        me = PLAYERS.get(uid)
                        if me:
                            me["stars"] = int(me.get("stars", 0) or 0) + win
                            _sync_ledger_balance(uid, me["stars"], reason="tower_top", req_id=data.get("reqId"))
                            me["ts"] = time.time()
                            save_players(immediate=True)
                            stars = me["stars"]
                        else:
                            stars = None
                        qprog(uid, "tower", 1)
                        _pass_add_xp(uid, tbet * 0.5)
                        TOWER_GAMES.pop(uid, None)
                        tw_save_state()
                        tw_log("top", uid, bet=tbet, mult=mult, win=win, seed=seed)
                        feed_win("<b>Башня</b>", uid, (me.get("name") if me else None) or "Игрок",
                                 int(tbet), float(mult), int(win),
                                 extra=" <b>ДЖЕКПОТ!</b> Все 9 этажей пройдены", img="tower")
                        push_live_win("tower", f"+{int(win)} ⭐", "🏰", uid, "Башня")
                        self._reply(200, json.dumps({"ok": True, "top": True, "mult": mult, "win": win,
                                                     "stars": stars, "seed": seed, "hash": ghash}).encode("utf-8"))
                        return
                    self._reply(200, json.dumps({"ok": True, "floor": floor, "mult": mult}).encode("utf-8"))

            elif self.path.startswith("/api/tower/cashout"):
                user = validate_init_data(data.get("initData", ""))
                if not user:
                    self._reply(401, b'{"ok": false, "error": "auth"}')
                    return
                uid = str(user.get("id", ""))
                with LOCK:
                    g = TOWER_GAMES.get(uid)
                    if not g:
                        self._reply(200, b'{"ok": false, "error": "nogame"}')
                        return
                    if int(g["floor"]) < 1:
                        self._reply(200, b'{"ok": false, "error": "nopick"}')
                        return
                    mult = TOWER_MULTS[int(g["floor"]) - 1]
                    win = min(TOWER_MAX_WIN, _money_mul(g["bet"], mult))
                    seed, ghash, tbet = g["seed"], g["hash"], g["bet"]
                    tfloor = int(g["floor"])
                    me = PLAYERS.get(uid)
                    if not me:
                        TOWER_GAMES.pop(uid, None)
                        tw_save_state()
                        self._reply(200, b'{"ok": false, "error": "nouser"}')
                        return
                    if not _claim_req_once(uid, data, "tower_cashout"):
                        self._reply(200, json.dumps({"ok": False, "error": "duplicate", "message": "Вывод уже обработан"}, ensure_ascii=False).encode("utf-8"))
                        return
                    me["stars"] = int(me.get("stars", 0) or 0) + win
                    _sync_ledger_balance(uid, me["stars"], reason="tower_cashout", req_id=data.get("reqId"))
                    me["ts"] = time.time()
                    pname = me.get("name") or "Игрок"
                    save_players(immediate=True)
                    stars = me["stars"]
                    qprog(uid, "tower", 1)
                    _pass_add_xp(uid, min(tbet * 0.5, tbet * 0.12 * tfloor))
                    TOWER_GAMES.pop(uid, None)
                    tw_save_state()
                    tw_log("cashout", uid, bet=tbet, floor=tfloor, mult=mult, win=win, seed=seed)
                if win >= FEED_MIN_WIN:
                    threading.Thread(
                        target=feed_win,
                        args=("<b>Башня</b>", uid, pname, int(tbet), float(mult), int(win)),
                        kwargs={"extra": f"📍 Этаж {tfloor}/9", "img": "tower", "meta": {"floor_txt": f"Этаж {tfloor} из 9"}},
                        daemon=True
                    ).start()
                    push_live_win("tower", f"+{int(win)} ⭐", "🏰", uid, "Башня")
                self._reply(200, json.dumps({"ok": True, "win": win, "mult": mult,
                                             "stars": stars, "seed": seed, "hash": ghash}).encode("utf-8"))

            elif self.path.startswith("/api/tower/state"):
                user = validate_init_data(data.get("initData", ""))
                if not user:
                    self._reply(401, b'{"ok": false, "error": "auth"}')
                    return
                uid = str(user.get("id", ""))
                with LOCK:
                    g = TOWER_GAMES.get(uid)
                    if not g:
                        self._reply(200, b'{"ok": false, "game": false}')
                        return
                    out = {"ok": True, "game": {"bet": g["bet"], "floor": g["floor"],
                                                "hash": g["hash"], "path": g.get("path", [])}}
                self._reply(200, json.dumps(out).encode("utf-8"))

            elif self.path.startswith("/api/arena/state"):
                user = validate_init_data(data.get("initData", ""))
                if not user:
                    self._reply(401, b'{"ok": false, "error": "auth"}')
                    return
                if user:
                    _uid = str(user.get("id", ""))
                    with LOCK:
                        _p = PLAYERS.get(_uid)
                        if _p:
                            _p["ts"] = time.time()
                self._reply(200, json.dumps(arena_state(user), ensure_ascii=False).encode("utf-8"))

            elif self.path.startswith("/api/arena/bet"):
                user = validate_init_data(data.get("initData", ""))
                if not user:
                    self._reply(401, b'{"ok": false, "error": "auth"}')
                    return
                uid = str(user.get("id", ""))
                try:
                    stake = int(data.get("stake") or 0)
                except Exception:
                    stake = 0
                if stake < ARENA_MIN or stake > ARENA_MAX:
                    self._reply(200, json.dumps({"ok": False, "error": "range", "message": "Сумма вне допустимого диапазона"}, ensure_ascii=False).encode("utf-8"))
                    return
                with LOCK:
                    me = PLAYERS.get(uid)
                    if not me:
                        self._reply(200, b'{"ok": false, "error": "nouser"}')
                        return
                    if int(me.get("stars", 0) or 0) < stake:
                        self._reply(200, json.dumps({"ok": False, "error": "stars", "message": "Недостаточно звёзд на балансе"}, ensure_ascii=False).encode("utf-8"))
                        return
                    r = ARENA.get("round")
                    if r and r["phase"] != "countdown":
                        self._reply(200, b'{"ok": false, "error": "closed"}')
                        return
                    if r and any(pl["uid"] == uid for pl in r["players"]):
                        self._reply(200, b'{"ok": false, "error": "already"}')
                        return
                    if r and len(r["players"]) >= ARENA_MAXP:
                        self._reply(200, b'{"ok": false, "error": "full"}')
                        return
                    if not _rate_ok(f"ar_bet:{uid}", 0.35) or not _claim_req_once(uid, data, "arena_bet"):
                        self._reply(200, json.dumps({"ok": False, "error": "duplicate", "message": "Ставка уже обработана"}, ensure_ascii=False).encode("utf-8"))
                        return
                    me["stars"] = int(me.get("stars", 0) or 0) - stake
                    _sync_ledger_balance(uid, me["stars"], reason="arena_bet", req_id=data.get("reqId"))
                    me["ts"] = time.time()
                    save_players(immediate=True)
                    stars = me["stars"]
                    if not r:
                        r = arena_round_new()
                        ARENA["round"] = r
                    qprog(uid, "arena", 1)
                    r["players"].append({"uid": uid, "name": display_name(user),
                                         "avatar": me.get("avatar") or "snow", "lvl": player_level(me), "stake": stake})
                self._reply(200, json.dumps({"ok": True, "stars": stars}).encode("utf-8"))

            elif self.path.startswith("/api/arena/cancel"):
                user = validate_init_data(data.get("initData", ""))
                if not user:
                    self._reply(401, b'{"ok": false, "error": "auth"}')
                    return
                uid = str(user.get("id", ""))
                with LOCK:
                    r = ARENA.get("round")
                    if not r or r["phase"] != "countdown":
                        self._reply(200, b'{"ok": false, "error": "closed"}')
                        return
                    pl = next((x for x in r["players"] if x["uid"] == uid), None)
                    if not pl:
                        self._reply(200, b'{"ok": false, "error": "nobet"}')
                        return
                    r["players"].remove(pl)
                    me = PLAYERS.get(uid)
                    ar_stars_out = None
                    if me:
                        me["stars"] = int(me.get("stars", 0) or 0) + pl["stake"]
                        _sync_ledger_balance(uid, me["stars"], reason="arena_cancel")
                        ar_stars_out = me["stars"]
                        save_players(immediate=True)
                    if not r["players"]:
                        ARENA["round"] = None
                self._reply(200, json.dumps({"ok": True, "stars": ar_stars_out}).encode("utf-8"))

            elif self.path.startswith("/api/case/catalog"):
                cat = {}
                for tk, pr in CASE_PRICES.items():
                    tbl = CASE_PRIZE_TABLE[tk]
                    ev = round(sum(w * v for w, v in tbl), 2)
                    cat[tk] = {"price": pr, "ev": ev, "rtp": round((ev * 100.0) / pr, 1), "odds": [{"v": v, "p": round(w * 100, 2)} for w, v in tbl]}
                self._reply(200, json.dumps({"ok": True, "version": "v850", "counts": [1, 3, 5], "catalog": cat, "serverTime": int(time.time() * 1000)}, ensure_ascii=False).encode("utf-8"))
            elif self.path.startswith("/api/case/commit"):
                user = validate_init_data(data.get("initData", "") or self.headers.get("X-Init-Data", ""))
                if not user:
                    self._reply(401, b'{"ok": false, "error": "auth"}')
                    return
                uid = str(user.get("id", ""))
                with LOCK:
                    me = PLAYERS.get(uid)
                    if not me:
                        self._reply(200, b'{"ok": false, "error": "nouser"}')
                        return
                    _sd, cm = _case_next_seed(me)
                    nonce = int(me.get("caseNonce", 0) or 0)
                    st = dict(_case_stats_norm(me))
                    hist = list(me.get("caseHist", []) or [])[:20]
                    pity = dict(me.get("casePity") or {})
                    save_players()
                self._reply(200, json.dumps({"ok": True, "commit": cm, "nonce": nonce, "stats": st, "hist": hist, "pity": pity, "serverTime": int(time.time() * 1000)}, ensure_ascii=False).encode("utf-8"))
            elif self.path.startswith("/api/case/reset_seed"):
                user = validate_init_data(data.get("initData", "") or self.headers.get("X-Init-Data", ""))
                if not user:
                    self._reply(401, b'{"ok": false, "error": "auth"}')
                    return
                uid = str(user.get("id", ""))
                with LOCK:
                    me = PLAYERS.get(uid)
                    if not me:
                        self._reply(200, b'{"ok": false, "error": "nouser"}')
                        return
                    me["casePendingSeed"] = secrets.token_hex(16)
                    cm = hashlib.sha256(me["casePendingSeed"].encode()).hexdigest()
                    nonce = int(me.get("caseNonce", 0) or 0)
                    save_players(immediate=True)
                self._reply(200, json.dumps({"ok": True, "commit": cm, "nonce": nonce, "serverTime": int(time.time() * 1000)}, ensure_ascii=False).encode("utf-8"))
            elif self.path.startswith("/api/case/history"):
                user = validate_init_data(data.get("initData", "") or self.headers.get("X-Init-Data", ""))
                if not user:
                    self._reply(401, b'{"ok": false, "error": "auth"}')
                    return
                uid = str(user.get("id", ""))
                with LOCK:
                    me = PLAYERS.get(uid) or {}
                    hist = list(me.get("caseHist", []) or [])[:40]
                    st = dict(_case_stats_norm(me)) if me else {}
                self._reply(200, json.dumps({"ok": True, "hist": hist, "stats": st}, ensure_ascii=False).encode("utf-8"))
            elif self.path.startswith("/api/case/open"):
                user = validate_init_data(data.get("initData", "") or self.headers.get("X-Init-Data", ""))
                if not user:
                    self._reply(401, b'{"ok": false, "error": "auth"}')
                    return
                uid = str(user.get("id", ""))
                tier = str(data.get("tier") or "basic")
                unit_price = CASE_PRICES.get(tier)
                if not unit_price:
                    self._reply(200, json.dumps({"ok": False, "error": "tier", "message": "Неизвестный кейс"}, ensure_ascii=False).encode("utf-8"))
                    return
                try:
                    cnt = int(data.get("count") or 1)
                except Exception:
                    cnt = 1
                if cnt not in (1, 3, 5):
                    cnt = 1
                total_cost = int(unit_price) * cnt
                if not _rate_ok(f"case:{uid}", 0.35):
                    self._reply(200, json.dumps({"ok": False, "error": "rate", "message": "Слишком часто — подожди секунду"}, ensure_ascii=False).encode("utf-8"))
                    return
                with LOCK:
                    me = PLAYERS.get(uid)
                    if not me:
                        self._reply(200, b'{"ok": false, "error": "nouser"}')
                        return
                    _req_key = str(data.get("reqId") or "").strip()[:64]
                    if not _claim_req_once(uid, data, "case_open"):
                        _cached = (me.get("caseLastByReq") or {}).get(_req_key)
                        if isinstance(_cached, dict):
                            self._reply(200, json.dumps(_cached, ensure_ascii=False).encode("utf-8"))
                            return
                        self._reply(200, json.dumps({"ok": False, "error": "duplicate", "message": "Открытие уже обработано"}, ensure_ascii=False).encode("utf-8"))
                        return
                    if int(me.get("stars", 0) or 0) < total_cost:
                        self._reply(200, json.dumps({"ok": False, "error": "stars", "message": "Недостаточно звёзд на балансе"}, ensure_ascii=False).encode("utf-8"))
                        return
                    _snap_stars = int(me.get("stars", 0) or 0)
                    try:
                        cseed = _case_clean_cseed(data.get("client_seed"))
                        pity_map = dict(me.get("casePity") or {})
                        pity_cur = int(pity_map.get(tier, 0) or 0)
                        drops, strips, proofs = [], [], []
                        total_win = 0
                        ch = list(me.get("caseHist", []) or [])
                        st_c = _case_stats_norm(me)
                        for _k in range(cnt):
                            seed, ghash = _case_next_seed(me)
                            me["casePendingSeed"] = secrets.token_hex(16)
                            nonce = int(me.get("caseNonce", 0) or 0) + 1
                            me["caseNonce"] = nonce
                            canonical = f"case_v850:{uid}:{tier}:{nonce}:{cseed}"
                            rv = int(hmac.new(seed.encode(), canonical.encode(), hashlib.sha256).hexdigest()[:12], 16) / float(0x1000000000000)
                            raw_val = _case_pick_from_roll(tier, rv)
                            val = raw_val
                            pity_hit = False
                            if pity_cur >= 9 and val < unit_price:
                                val = int(unit_price)
                                pity_hit = True
                            if val >= unit_price:
                                pity_cur = 0
                                st_c["streak"] += 1
                                st_c["maxStreak"] = max(st_c["maxStreak"], st_c["streak"])
                            else:
                                pity_cur += 1
                                st_c["streak"] = 0
                            total_win += int(val)
                            st_c["opened"] += 1
                            st_c["spent"] += int(unit_price)
                            st_c["won"] += int(val)
                            st_c["bestDrop"] = max(st_c["bestDrop"], int(val))
                            drops.append(int(val))
                            strips.append(_case_make_strip(tier, val, 28, 38))
                            pf = {"nonce": nonce, "tier": tier, "price": int(unit_price), "rawWin": int(raw_val), "win": int(val), "roll": round(rv, 6), "hash": ghash, "seed": seed, "canonical": canonical, "pity": pity_hit}
                            proofs.append(pf)
                            ch.insert(0, pf)
                        pity_map[tier] = pity_cur
                        me["casePity"] = pity_map
                        me["caseHist"] = ch[:40]
                        next_commit = hashlib.sha256(me["casePendingSeed"].encode()).hexdigest()
                        me["stars"] = _snap_stars - total_cost + total_win
                        _sync_ledger_balance(uid, me["stars"], reason="case_open", req_id=data.get("reqId"))
                        me["ts"] = time.time()
                        save_players(immediate=True)
                        stars = me["stars"]
                        st_out = dict(_case_stats_norm(me))
                        hist_out = ch[:20]
                    except Exception as _ce:
                        me["stars"] = _snap_stars
                        print("case rollback:", _ce)
                        self._reply(500, json.dumps({"ok": False, "error": "server", "message": "Сбой сохранения, звёзды возвращены"}, ensure_ascii=False).encode("utf-8"))
                        return
                qprog(uid, "case", cnt)
                _pass_add_xp(uid, total_cost * 0.2)
                best_d = max(drops) if drops else 0
                if total_win >= FEED_MIN_WIN:
                    t_names = {"basic": "Снежный", "rare": "Неоновый", "legend": "Легендарный"}
                    feed_win("<b>Кейс</b>", uid, display_name(user), int(total_cost),
                             round(total_win / max(1, total_cost), 2), int(total_win),
                             extra=" <b>ДЖЕКПОТ!</b>" if best_d >= 500 else "", img="case",
                             meta={"tier_name": t_names.get(tier, tier)})
                if total_win > 0:
                    push_live_win("case", f"+{total_win} ⭐", "📦", uid, "Кейсы")
                table = CASE_PRIZE_TABLE[tier]
                _c_resp = {
                    "ok": True, "tier": tier, "count": cnt, "cost": total_cost,
                    "win": total_win, "drops": drops, "stars": stars,
                    "strip": strips[0], "strips": strips, "winIdx": 28,
                    "proofs": proofs, "nextCommit": next_commit,
                    "nonce": int(proofs[-1]["nonce"]), "pity": pity_map,
                    "stats": st_out, "hist": hist_out,
                    "odds": [{"v": v, "p": round(w * 100, 2)} for w, v in table],
                }
                if _req_key:
                    with LOCK:
                        _mp = PLAYERS.get(uid)
                        if _mp is not None:
                            _cmap = dict(_mp.get("caseLastByReq") or {})
                            _cmap[_req_key] = _c_resp
                            if len(_cmap) > 12:
                                for _ok in list(_cmap.keys())[:-12]:
                                    _cmap.pop(_ok, None)
                            _mp["caseLastByReq"] = _cmap
                            save_players(immediate=True)
                self._reply(200, json.dumps(_c_resp, ensure_ascii=False).encode("utf-8"))
            elif self.path.startswith("/api/upgrade/nft_targets"):
                slug = str(data.get("slug") or "astralshard").strip().lower()
                gid_in = str(data.get("gift_id") or "").strip()
                page_res = _gha_fetch_resale_page(gid_in, slug=slug, offset="", sort_asc=True)
                self._reply(200, json.dumps({"ok": True, "items": page_res.get("items", [])[:24], "err": page_res.get("err", "")}, ensure_ascii=False).encode("utf-8"))
                return
            elif self.path.startswith("/api/upgrade/catalog"):
                self._reply(200, json.dumps({"ok": True, "version": "v833", "min": UPG_MIN, "max": UPG_MAX, "maxRatio": 0.75, "edge": UPG_EDGE, "houseEdge": round(1.0 - UPG_EDGE, 4), "gifts": UPGRADE_GIFTS, "serverTime": int(time.time() * 1000)}, ensure_ascii=False).encode("utf-8"))
            elif self.path.startswith("/api/upgrade/reset_seed"):
                user = validate_init_data(data.get("initData", "") or self.headers.get("X-Init-Data", ""))
                if not user:
                    self._reply(401, b'{"ok": false, "error": "auth"}')
                    return
                uid = str(user.get("id", ""))
                with LOCK:
                    me = PLAYERS.get(uid)
                    if not me:
                        self._reply(200, b'{"ok": false, "error": "nouser"}')
                        return
                    me["upgPendingSeed"] = secrets.token_hex(16)
                    new_commit = hashlib.sha256(me["upgPendingSeed"].encode()).hexdigest()
                    nonce = int(me.get("upgNonce", 0) or 0)
                    save_players(immediate=True)
                self._reply(200, json.dumps({"ok": True, "commit": new_commit, "nonce": nonce, "serverTime": int(time.time() * 1000)}, ensure_ascii=False).encode("utf-8"))
            elif self.path.startswith("/api/upgrade/history"):
                user = validate_init_data(data.get("initData", "") or self.headers.get("X-Init-Data", ""))
                if not user:
                    self._reply(401, b'{"ok": false, "error": "auth"}')
                    return
                uid = str(user.get("id", ""))
                with LOCK:
                    me = PLAYERS.get(uid) or {}
                    hist = list(me.get("upgHist", []) or [])[:30]
                    stats = dict(_upg_stats_norm(me)) if me else {}
                self._reply(200, json.dumps({"ok": True, "hist": hist, "stats": stats}, ensure_ascii=False).encode("utf-8"))
            elif self.path.startswith("/api/upgrade/commit"):
                user = validate_init_data(data.get("initData", "") or self.headers.get("X-Init-Data", ""))
                if not user:
                    self._reply(401, b'{"ok": false, "error": "auth"}')
                    return
                uid = str(user.get("id", ""))
                with LOCK:
                    me = PLAYERS.get(uid)
                    if not me:
                        self._reply(200, b'{"ok": false, "error": "nouser"}')
                        return
                    _seed, commit_hex = _upg_next_seed(me)
                    nonce = int(me.get("upgNonce", 0) or 0)
                    stats = dict(_upg_stats_norm(me))
                    hist = list(me.get("upgHist", []) or [])[:15]
                    save_players()
                self._reply(200, json.dumps({"ok": True, "commit": commit_hex, "nonce": nonce, "stats": stats, "hist": hist, "serverTime": int(time.time() * 1000)}, ensure_ascii=False).encode("utf-8"))
            elif self.path.startswith("/api/inv/sell_all"):
                user = validate_init_data(data.get("initData", "") or self.headers.get("X-Init-Data", ""))
                if not user:
                    self._reply(401, b'{"ok": false, "error": "auth"}')
                    return
                uid = str(user.get("id", ""))
                with LOCK:
                    me = PLAYERS.get(uid)
                    if not me:
                        self._reply(200, json.dumps({"ok": False, "error": "nogift", "message": "Подарок не найден"}, ensure_ascii=False).encode("utf-8"))
                        return
                    try:
                        only_tier = int(data.get("only_tier") or 0)
                    except Exception:
                        only_tier = 0
                    norm = _inv_norm_list(me.get("inv", []))
                    keep, sold_sum, sold_cnt = [], 0, 0
                    for it in norm:
                        pr = int(_upg_item_meta(it["gid"])["price"] or it.get("price") or 0)
                        if pr > 0 and (only_tier <= 0 or pr == only_tier):
                            sold_sum += pr
                            sold_cnt += 1
                        else:
                            keep.append(it)
                    if sold_cnt == 0:
                        self._reply(200, json.dumps({"ok": False, "error": "nogift", "message": "Подарок не найден"}, ensure_ascii=False).encode("utf-8"))
                        return
                    if not _claim_req_once(uid, data, "inv_sell_all"):
                        self._reply(200, json.dumps({"ok": False, "error": "duplicate", "message": "Продажа уже обработана"}, ensure_ascii=False).encode("utf-8"))
                        return
                    me["inv"] = keep
                    me["stars"] = int(me.get("stars", 0) or 0) + sold_sum
                    _sync_ledger_balance(uid, me["stars"], reason="inv_sell_all", req_id=data.get("reqId"))
                    me["ts"] = time.time()
                    save_players(immediate=True)
                    stars = me["stars"]
                self._reply(200, json.dumps({"ok": True, "sold": sold_sum, "count": sold_cnt, "stars": stars, "inv": keep}, ensure_ascii=False).encode("utf-8"))
            elif self.path.startswith("/api/upgrade/roll"):
                user = validate_init_data(data.get("initData", ""))
                if not user:
                    self._reply(401, b'{"ok": false, "error": "auth"}')
                    return
                uid = str(user.get("id", ""))
                try:
                    stake = int(data.get("stake") or 0)
                except Exception:
                    stake = 0
                gid = str(data.get("gift_id") or data.get("gid") or "")
                use_uid = "".join(ch for ch in str(data.get("use_item_uid") or "").strip() if ch.isprintable())[:64]
                g = UPGRADE_GIFTS.get(gid)
                is_nft_target = False
                if not g and "-" in gid:
                    _sp, _np = gid.rsplit("-", 1)
                    if _np.isdigit():
                        _meta = _gha_enrich_nft_meta(_sp, int(_np), int(data.get("target_price") or 0))
                        if _meta and int(_meta.get("price") or 0) > 0:
                            is_nft_target = True
                            g = {
                                "name": str(data.get("target_name") or _sp)[:42] + f" #{_meta['num']}",
                                "price": int(_meta["price"]),
                                "emoji": "💎",
                                "backdrop": _meta.get("backdrop") or "",
                                "model": _meta.get("model") or "",
                            }
                if not g:
                    self._reply(200, json.dumps({"ok": False, "error": "gift", "message": "Цель не найдена"}, ensure_ascii=False).encode("utf-8"))
                    return
                cap_price = max(1, int(math.floor((int(g["price"]) * 0.75) / UPG_EDGE)))
                with LOCK:
                    me = PLAYERS.get(uid)
                    if not me:
                        self._reply(200, b'{"ok": false, "error": "nouser"}')
                        return
                    src_item = None
                    src_val = 0
                    if use_uid:
                        norm_now = _inv_norm_list(me.get("inv", []))
                        src_item = next((x for x in norm_now if x["uid"] == use_uid), None)
                        if not src_item:
                            self._reply(200, json.dumps({"ok": False, "error": "nogift", "message": "Выбранный предмет не найден в инвентаре"}, ensure_ascii=False).encode("utf-8"))
                            return
                        src_val = int(_upg_item_meta(src_item["gid"])["price"] or src_item.get("price") or 0)
                        if src_val <= 0 or src_val >= int(g["price"]):
                            self._reply(200, json.dumps({"ok": False, "error": "range", "message": "Ставка вне лимита 1–90 зв. (до 75% цены цели)"}, ensure_ascii=False).encode("utf-8"))
                            return
                    extra_stars = max(0, stake)
                    total_stake = src_val + extra_stars
                    if total_stake < UPG_MIN or total_stake > cap_price:
                        self._reply(200, json.dumps({"ok": False, "error": "range", "message": "Ставка вне лимита 1–90 зв. (до 75% цены цели)"}, ensure_ascii=False).encode("utf-8"))
                        return
                    if int(me.get("stars", 0) or 0) < extra_stars:
                        self._reply(200, json.dumps({"ok": False, "error": "stars", "message": "Недостаточно звёзд на балансе"}, ensure_ascii=False).encode("utf-8"))
                        return
                    if not _rate_ok(f"upg:{uid}", 0.5):
                        self._reply(200, json.dumps({"ok": False, "error": "rate", "message": "Слишком часто — подожди полсекунды"}, ensure_ascii=False).encode("utf-8"))
                        return
                    if not _claim_req_once(uid, data, "upgrade_roll"):  # v807: upgrade reqId
                        _req_key = str(data.get("reqId") or "").strip()[:64]
                        _cached = (me.get("upgLastByReq") or {}).get(_req_key)
                        if isinstance(_cached, dict):
                            self._reply(200, json.dumps(_cached, ensure_ascii=False).encode("utf-8"))
                            return
                        self._reply(200, json.dumps({"ok": False, "error": "duplicate", "message": "Попытка уже обработана"}, ensure_ascii=False).encode("utf-8"))
                        return
                    _snap_stars = int(me.get("stars", 0) or 0)
                    _snap_inv = list(me.get("inv", []) or [])
                    try:
                        if src_item:
                            _inv_pop_item(me, item_uid=use_uid, gid=src_item["gid"])
                        chance = min(0.75, max(0.01, (total_stake / float(max(1, int(g["price"])))) * UPG_EDGE))
                        seed, ghash = _upg_next_seed(me)
                        me["upgPendingSeed"] = secrets.token_hex(16)
                        next_commit = hashlib.sha256(me["upgPendingSeed"].encode()).hexdigest()
                        nonce = int(me.get("upgNonce", 0) or 0) + 1
                        me["upgNonce"] = nonce
                        cseed = _upg_clean_cseed(data.get("client_seed"))
                        canonical = f"upg_v833:{uid}:{gid}:{use_uid}:{total_stake}:{nonce}:{cseed}"
                        roll = int(hmac.new(seed.encode(), canonical.encode(), hashlib.sha256).hexdigest()[:12], 16) / float(0x1000000000000)
                        win = roll < chance
                        mult_val = round(g["price"] / float(total_stake), 2)
                        me["stars"] = _snap_stars - extra_stars
                        _sync_ledger_balance(uid, me["stars"], reason="upgrade_roll", req_id=data.get("reqId"))
                        won_item = None
                        if win:
                            if is_nft_target:
                                _inv_n = _inv_norm_list(me.get("inv", []))
                                won_item = {
                                    "uid": f"nft_{int(time.time() * 1000)}_{secrets.token_hex(3)}",
                                    "gid": gid,
                                    "name": g["name"],
                                    "emoji": "💎",
                                    "price": int(g["price"]),
                                    "backdrop": g.get("backdrop") or "",
                                    "model": g.get("model") or "",
                                }
                                _inv_n.append(won_item)
                                me["inv"] = _inv_n
                            else:
                                won_item = _inv_add_item(me, gid)
                        me["inv"] = _inv_norm_list(me.get("inv", []))
                        inv_out = list(me["inv"])
                        st_u = _upg_stats_norm(me)
                        st_u["rolls"] += 1
                        st_u["wagered"] += int(total_stake)
                        if win:
                            st_u["wins"] += 1
                            st_u["wonValue"] += int(g["price"])
                            st_u["streak"] += 1
                            st_u["maxStreak"] = max(st_u["maxStreak"], st_u["streak"])
                            st_u["bestMult"] = max(st_u["bestMult"], mult_val)
                        else:
                            st_u["streak"] = 0
                        uh = list(me.get("upgHist", []) or [])
                        uh.insert(0, {"nonce": nonce, "stake": int(total_stake), "emoji": g["emoji"], "name": g["name"], "win": bool(win), "roll": round(roll, 6), "chance": round(chance * 100, 2), "hash": ghash, "seed": seed, "canonical": canonical, "srcEmoji": src_item["emoji"] if src_item else "", "srcPrice": int(src_val), "targetPrice": int(g["price"])})
                        me["upgHist"] = uh[:30]
                        upg_hist_out = uh[:15]
                        upg_stats_out = dict(st_u)
                        me["ts"] = time.time()
                        save_players(immediate=True)
                    except Exception as _ue:
                        me["stars"] = _snap_stars
                        me["inv"] = _snap_inv
                        print("upgrade rollback:", _ue)
                        self._reply(500, json.dumps({"ok": False, "error": "server", "message": "Сбой сохранения, ставка возвращена"}, ensure_ascii=False).encode("utf-8"))
                        return
                    stars = me["stars"]
                    stake = total_stake
                    qprog(uid, "upgrade", 1)
                    _pass_add_xp(uid, total_stake * 0.2)
                if win:
                    push_live_win("upgrade", f'{g["name"]} ({g["price"]} зв.)', g["emoji"], uid, "Апгрейд")
                    threading.Timer(
                        1.15 if data.get("turbo") else 3.9,
                        feed_win,
                        args=("<b>Апгрейд</b>", uid, display_name(user), int(stake),
                              round(g["price"] / stake, 2), int(g["price"])),
                        kwargs={"extra": f"🎁 Подарок: <b>{esc(g['name'])}</b>", "img": "upgrade",
                                "meta": {"chance": round(chance * 100, 1)}}
                    ).start()
                _roll_resp = {
                    "ok": True, "win": win, "roll": roll,
                    "chance": round(chance * 100, 2),
                    "mult": round(g["price"] / stake, 2),
                    "gift": {"id": gid, "name": g["name"], "emoji": g["emoji"], "price": g["price"]},
                    "stars": stars, "inv": inv_out, "item": won_item,
                    "seed": seed, "hash": ghash, "nextCommit": next_commit,
                    "nonce": nonce, "canonical": canonical,
                    "stats": upg_stats_out, "hist": upg_hist_out,
                }
                _req_save = str(data.get("reqId") or "").strip()[:64]
                if _req_save:
                    with LOCK:
                        _mp = PLAYERS.get(uid)
                        if _mp is not None:
                            _lmap = dict(_mp.get("upgLastByReq") or {})
                            _lmap[_req_save] = _roll_resp
                            if len(_lmap) > 12:
                                for _ok in list(_lmap.keys())[:-12]:
                                    _lmap.pop(_ok, None)
                            _mp["upgLastByReq"] = _lmap
                            save_players(immediate=True)
                self._reply(200, json.dumps(_roll_resp, ensure_ascii=False).encode("utf-8"))
            elif self.path.startswith("/api/inv/sell"):
                user = validate_init_data(data.get("initData", ""))
                if not user:
                    self._reply(401, b'{"ok": false, "error": "auth"}')
                    return
                uid = str(user.get("id", ""))
                gid = str(data.get("gift_id") or data.get("gid") or "")
                item_uid = str(data.get("item_uid") or "")
                item_idx = data.get("index")
                with LOCK:
                    me = PLAYERS.get(uid)
                    if not me:
                        self._reply(200, json.dumps({"ok": False, "error": "nogift", "message": "Выбранный предмет не найден в инвентаре"}, ensure_ascii=False).encode("utf-8"))
                        return
                    picked = _inv_pop_item(me, item_uid=item_uid, gid=gid, index=item_idx)
                    if not picked:
                        self._reply(200, json.dumps({"ok": False, "error": "nogift", "message": "Выбранный предмет не найден в инвентаре"}, ensure_ascii=False).encode("utf-8"))
                        return
                    price = int(_upg_item_meta(picked["gid"])["price"] or picked.get("price") or 0)
                    if price <= 0:
                        me["inv"].append(picked)
                        self._reply(200, b'{"ok": false, "error": "noprice"}')
                        return
                    me["stars"] = int(me.get("stars", 0) or 0) + price
                    _sync_ledger_balance(uid, me["stars"], reason="inv_sell", req_id=data.get("reqId"))
                    me["ts"] = time.time()
                    save_players(immediate=True)
                    stars = me["stars"]
                    inv_copy = list(me["inv"])
                self._reply(200, json.dumps({"ok": True, "sold": price, "stars": stars, "inv": inv_copy}).encode("utf-8"))

            elif self.path.startswith("/api/wd_history"):
                user = validate_init_data(data.get("initData", ""))
                if not user:
                    self._reply(401, b'{"ok": false, "error": "auth"}')
                    return
                uid = str(user.get("id", ""))
                with LOCK:
                    hist = list(WD_HISTORY)
                mine_out = []
                for x in hist:
                    if x.get("uid") != uid:
                        continue
                    try:
                        d = time.strftime("%d.%m %H:%M", time.localtime(int(x.get("t", 0) or 0)))
                    except Exception:
                        d = ""
                    mine_out.append({"n": int(x.get("n", 0) or 0), "d": d})
                mine_out = mine_out[-20:]
                tot = {}
                for x in hist:
                    k = x.get("uid")
                    t = tot.setdefault(k, {"id": k, "name": x.get("name") or "", "total": 0, "cnt": 0, "avatar": "snow"})
                    t["total"] += int(x.get("n", 0) or 0)
                    t["cnt"] += 1
                    if x.get("name"):
                        t["name"] = x["name"]
                with LOCK:
                    for k, t in tot.items():
                        p = PLAYERS.get(k)
                        if p:
                            if p.get("hideNick"):
                                t["name"] = "Стример"
                            elif p.get("username"):
                                t["name"] = "@" + p["username"]
                            t["avatar"] = p.get("avatar", "snow")
                top = sorted(tot.values(), key=lambda t: -t["total"])[:10]
                self._reply(200, json.dumps({"ok": True, "mine": mine_out, "top": top}, ensure_ascii=False).encode("utf-8"))

            elif self.path.startswith("/api/quests"):
                user = validate_init_data(data.get("initData", ""))
                if not user:
                    self._reply(401, b'{"ok": false, "error": "auth"}')
                    return
                uid = str(user.get("id", ""))
                with LOCK:
                    st = _quests_today(uid)
                    me = PLAYERS.get(uid)
                    stars = int(me.get("stars", 0) or 0) if me else None
                    out = {"ok": True, "qs": st["qs"], "bonus": st.get("bonus", False), "stars": stars}
                self._reply(200, json.dumps(out, ensure_ascii=False).encode("utf-8"))
            elif self.path.startswith("/api/dice/catalog"):
                self._reply(200, json.dumps({
                    "ok": True,
                    "version": "v900",
                    "changesCount": 500, "termsCount": 80,
                    "min": DICE_MIN,
                    "max": DICE_MAX,
                    "payout": DICE_PAYOUT,
                    "exactWinProb": 0.5,
                    "rawWinProb": round(575.0 / 1296.0, 6),
                    "rawTieProb": round(146.0 / 1296.0, 6),
                    "terms": DICE_V900_TERMS,
                    "serverTime": int(time.time() * 1000),
                }, ensure_ascii=False).encode("utf-8"))
            elif self.path.startswith("/api/dice/commit"):
                user = validate_init_data(data.get("initData", "") or self.headers.get("X-Init-Data", ""))
                if not user:
                    self._reply(401, b'{"ok": false, "error": "auth"}')
                    return
                uid = str(user.get("id", ""))
                with LOCK:
                    me = PLAYERS.get(uid)
                    if not me:
                        self._reply(200, b'{"ok": false, "error": "nouser"}')
                        return
                    _sd, cm = _dice_next_seed(me)
                    nonce = int(me.get("diceNonce", 0) or 0)
                    st = dict(_dice_stats_norm(me))
                    hist = list(me.get("diceHist", []) or [])[:30]
                    save_players()
                self._reply(200, json.dumps({
                    "ok": True,
                    "version": "v900",
                    "commit": cm,
                    "nonce": nonce,
                    "stats": st,
                    "hist": hist,
                    "serverTime": int(time.time() * 1000),
                }, ensure_ascii=False).encode("utf-8"))
            elif self.path.startswith("/api/dice/reset_seed"):
                user = validate_init_data(data.get("initData", "") or self.headers.get("X-Init-Data", ""))
                if not user:
                    self._reply(401, b'{"ok": false, "error": "auth"}')
                    return
                uid = str(user.get("id", ""))
                with LOCK:
                    me = PLAYERS.get(uid)
                    if not me:
                        self._reply(200, b'{"ok": false, "error": "nouser"}')
                        return
                    me["dicePendingSeed"] = secrets.token_hex(16)
                    cm = hashlib.sha256(me["dicePendingSeed"].encode()).hexdigest()
                    nonce = int(me.get("diceNonce", 0) or 0)
                    save_players(immediate=True)
                self._reply(200, json.dumps({"ok": True, "commit": cm, "nonce": nonce}, ensure_ascii=False).encode("utf-8"))
            elif self.path.startswith("/api/dice/history"):
                user = validate_init_data(data.get("initData", "") or self.headers.get("X-Init-Data", ""))
                if not user:
                    self._reply(401, b'{"ok": false, "error": "auth"}')
                    return
                uid = str(user.get("id", ""))
                with LOCK:
                    me = PLAYERS.get(uid) or {}
                    hist = list(me.get("diceHist", []) or [])[:50]
                    st = dict(_dice_stats_norm(me)) if me else {}
                self._reply(200, json.dumps({"ok": True, "hist": hist, "stats": st}, ensure_ascii=False).encode("utf-8"))
            elif self.path.startswith("/api/dice"):
                user = validate_init_data(data.get("initData", "") or self.headers.get("X-Init-Data", ""))
                if not user:
                    self._reply(401, b'{"ok": false, "error": "auth"}')
                    return
                uid = str(user.get("id", ""))
                min_gap = 0.25 if data.get("turbo") else 0.45
                with LOCK:
                    me = PLAYERS.get(uid)
                    if not me:
                        self._reply(200, b'{"ok": false, "error": "nouser"}')
                        return
                    _req_key = str(data.get("reqId") or "").strip()[:64]
                    _cached = (me.get("diceLastByReq") or {}).get(_req_key) if _req_key else None
                    if isinstance(_cached, dict):
                        self._reply(200, json.dumps(_cached, ensure_ascii=False).encode("utf-8"))
                        return
                    if not _rate_ok(f"dice:{uid}", min_gap):
                        self._reply(200, json.dumps({"ok": False, "error": "fast", "message": "Слишком частые броски"}, ensure_ascii=False).encode("utf-8"))
                        return
                    try:
                        bet = int(data.get("bet", 0) or 0)
                    except Exception:
                        bet = 0
                    if bet < DICE_MIN or bet > DICE_MAX:
                        self._reply(200, json.dumps({"ok": False, "error": "bet", "message": f"Ставка от {DICE_MIN} до {DICE_MAX} ⭐"}, ensure_ascii=False).encode("utf-8"))
                        return
                    if int(me.get("stars", 0) or 0) < bet:
                        self._reply(200, json.dumps({"ok": False, "error": "stars", "message": "Недостаточно звёзд на балансе"}, ensure_ascii=False).encode("utf-8"))
                        return
                    if not _claim_req_once(uid, data, "dice"):
                        self._reply(200, json.dumps({"ok": False, "error": "duplicate", "message": "Бросок уже обработан"}, ensure_ascii=False).encode("utf-8"))
                        return
                    _snap_stars = int(me.get("stars", 0) or 0)
                    try:
                        cseed = _dice_clean_cseed(data.get("client_seed"))
                        theory_id = max(1, min(500, int(data.get("profileId") or data.get("theoryId") or 1)))
                        seed, ghash = _dice_next_seed(me)
                        me["dicePendingSeed"] = secrets.token_hex(16)
                        next_commit = hashlib.sha256(me["dicePendingSeed"].encode()).hexdigest()
                        nonce = int(me.get("diceNonce", 0) or 0) + 1
                        me["diceNonce"] = nonce
                        canonical = f"dice_v900:{uid}:{bet}:{nonce}:{cseed}:{theory_id}"
                        d1, d2, b1, b2, rerolls, digest = _dice_roll_provably_fair(seed, canonical)
                        mine, bots = d1 + d2, b1 + b2
                        win_roll = mine > bots
                        win = _money_mul(bet, DICE_PAYOUT) if win_roll else 0
                        me["stars"] = _snap_stars - bet + win
                        _sync_ledger_balance(uid, me["stars"], reason="dice_roll", req_id=data.get("reqId"))
                        me["ts"] = time.time()
                        st_d = _dice_stats_norm(me)
                        st_d["rolls"] += 1
                        st_d["wagered"] += bet
                        st_d["sumMe"] += mine
                        st_d["sumBot"] += bots
                        st_d["rerolls"] += rerolls
                        if d1 == d2:
                            st_d["doubles"] += 1
                        if mine == 12:
                            st_d["twelves"] += 1
                        if mine == 2:
                            st_d["snakes"] += 1
                        if win_roll:
                            st_d["wins"] += 1
                            st_d["won"] += win
                            st_d["streak"] += 1
                            st_d["maxStreak"] = max(st_d["maxStreak"], st_d["streak"])
                            st_d["loseStreak"] = 0
                        else:
                            st_d["streak"] = 0
                            st_d["loseStreak"] += 1
                            st_d["maxLoseStreak"] = max(st_d["maxLoseStreak"], st_d["loseStreak"])
                        dh = list(me.get("diceHist", []) or [])
                        pf = {
                            "nonce": nonce,
                            "bet": bet,
                            "win": win,
                            "result": "win" if win_roll else "lose",
                            "you": mine,
                            "bot": bots,
                            "myDice": [d1, d2],
                            "botDice": [b1, b2],
                            "rerolls": rerolls,
                            "theoryId": theory_id,
                            "hash": ghash,
                            "seed": seed,
                            "canonical": canonical,
                            "digest": digest[:16],
                        }
                        dh.insert(0, pf)
                        me["diceHist"] = dh[:50]
                        st_out = dict(_dice_stats_norm(me))
                        save_players(immediate=True)
                        stars = me["stars"]
                    except Exception as _de:
                        me["stars"] = _snap_stars
                        print("dice rollback:", _de)
                        self._reply(500, json.dumps({"ok": False, "error": "server", "message": "Сбой сохранения, ставка возвращена"}, ensure_ascii=False).encode("utf-8"))
                        return
                _pass_add_xp(uid, bet * 0.2)
                if win_roll:
                    qprog(uid, "dice", 1)
                    push_live_win("dice", f"+{win} ⭐", "🎲", uid, "Кости ×2")
                if win >= FEED_MIN_WIN:
                    threading.Thread(
                        target=feed_win,
                        args=("<b>Кости ×2</b>", uid, display_name(user), int(bet), float(DICE_PAYOUT), int(win)),
                        kwargs={"extra": f" {mine} против {bots}", "img": "dice"},
                        daemon=True,
                    ).start()
                _d_resp = {
                    "ok": True,
                    "version": "v900",
                    "you": mine,
                    "bot": bots,
                    "myDice": [d1, d2],
                    "botDice": [b1, b2],
                    "rerolls": rerolls,
                    "theoryId": theory_id,
                    "chance": 50,
                    "result": "win" if win_roll else "lose",
                    "win": win,
                    "stars": stars,
                    "nonce": nonce,
                    "hash": ghash,
                    "seed": seed,
                    "canonical": canonical,
                    "nextCommit": next_commit,
                    "stats": st_out,
                    "hist": dh[:30],
                }
                if _req_key:
                    with LOCK:
                        _mp = PLAYERS.get(uid)
                        if _mp is not None:
                            _dmap = dict(_mp.get("diceLastByReq") or {})
                            _dmap[_req_key] = _d_resp
                            if len(_dmap) > 16:
                                for _ok in list(_dmap.keys())[:-16]:
                                    _dmap.pop(_ok, None)
                            _mp["diceLastByReq"] = _dmap
                            save_players(immediate=True)
                self._reply(200, json.dumps(_d_resp, ensure_ascii=False).encode("utf-8"))
            elif self.path.startswith("/api/pass/state"):
                user = validate_init_data(data.get("initData", ""))
                if not user:
                    self._reply(401, b'{"ok": false, "error": "auth"}')
                    return
                uid = str(user.get("id", ""))
                with LOCK:
                    me = PLAYERS.get(uid)
                    if not me:
                        self._reply(200, b'{"ok": false, "error": "nouser"}')
                        return
                    _pass_ensure(me)
                    save_players()
                    xp_val = round(float(me.get("passXp", 0) or 0), 2)
                    lvls_out = []
                    for it in PASS_LEVELS:
                        lv_copy = dict(it)
                        lv_copy["reqXp"] = _pass_req_xp(it["lvl"])
                        lvls_out.append(lv_copy)
                    out = {
                        "ok": True,
                        "week": me["passWeek"],
                        "xp": xp_val,
                        "maxXp": _pass_req_xp(len(PASS_LEVELS)),
                        "curLvl": _pass_calc_lvl(xp_val),
                        "royal": _pass_is_royal(me),
                        "price": PASS_PRICE,
                        "claimFree": list(me["passClaimFree"]),
                        "claimRoyal": list(me["passClaimRoyal"]),
                        "levels": lvls_out,
                        "stars": int(me.get("stars", 0) or 0),
                    }
                self._reply(200, json.dumps(out, ensure_ascii=False).encode("utf-8"))

            elif self.path.startswith("/api/pass/buy"):
                user = validate_init_data(data.get("initData", ""))
                if not user:
                    self._reply(401, b'{"ok": false, "error": "auth"}')
                    return
                try:
                    link = bot.create_invoice_link(
                        provider_token="",
                        title="Mishka Pass · Королевский пропуск",
                        description="Доступ к золотым наградам, реальным подаркам и +25% XP",
                        payload="pay_pass",
                        currency="XTR",
                        prices=[LabeledPrice(label="Royal Pass", amount=PASS_PRICE)],
                    )
                    self._reply(200, json.dumps({"ok": True, "invoice": link}).encode("utf-8"))
                except Exception as e:
                    print("pass buy error:", e)
                    self._reply(200, b'{"ok": false}')

            elif self.path.startswith("/api/pass/claim"):
                user = validate_init_data(data.get("initData", ""))
                if not user:
                    self._reply(401, b'{"ok": false, "error": "auth"}')
                    return
                uid = str(user.get("id", ""))
                try:
                    lvl = int(data.get("lvl") or 0)
                except Exception:
                    lvl = 0
                track = str(data.get("track") or "free")
                item = next((x for x in PASS_LEVELS if x["lvl"] == lvl), None)
                if not item or track not in ("free", "royal"):
                    self._reply(200, b'{"ok": false, "error": "bad"}')
                    return
                gift_to_send = None
                with LOCK:
                    me = PLAYERS.get(uid)
                    if not me:
                        self._reply(200, b'{"ok": false, "error": "nouser"}')
                        return
                    _pass_ensure(me)
                    cur_lvl = _pass_calc_lvl(me["passXp"])
                    if cur_lvl < lvl:
                        self._reply(200, b'{"ok": false, "error": "locked"}')
                        return
                    if track == "royal" and not _pass_is_royal(me):
                        self._reply(200, b'{"ok": false, "error": "noroyal"}')
                        return
                    claimed_list = me["passClaimFree"] if track == "free" else me["passClaimRoyal"]
                    if lvl in claimed_list:
                        self._reply(200, b'{"ok": false, "error": "claimed"}')
                        return
                    if not _claim_req_once(uid, data, f"pass_claim_{track}_{lvl}"):
                        self._reply(200, b'{"ok": false, "error": "claimed"}')
                        return
                    claimed_list.append(lvl)
                    rew = item[track]
                    if rew["type"] == "stars":
                        me["stars"] = int(me.get("stars", 0) or 0) + int(rew["val"])
                        _sync_ledger_balance(uid, me["stars"], reason=f"pass_claim_{track}_{lvl}", req_id=data.get("reqId"))
                    else:
                        gift_to_send = (rew["gid"], rew["label"])
                    me["ts"] = time.time()
                    save_players(immediate=True)
                    stars = int(me.get("stars", 0) or 0)

                if gift_to_send:
                    gid, glabel = gift_to_send
                    def _deliver_single_pass_gift(_uid, _user, _gid, _glabel):
                        sent = send_real_gift(_uid, _gid)
                        if sent:
                            try:
                                bot.send_message(int(_uid), f" Награда Mishka Pass: подарок {_glabel} отправлен тебе!")
                            except Exception:
                                pass
                            notify_admin(f" Mishka Pass подарок выдан авто: {esc(display_name(_user))} — {_glabel}")
                        else:
                            req = {
                                "uid": _uid, "type": "gift", "id": _gid, "id_gift": _gid,
                                "gift": f"Pass: {_glabel}", "stars": 0,
                                "name": display_name(_user),
                                "username": (_user.get("username") or "").lstrip("@"),
                            }
                            add_request(req)
                            notify_admin_request(req)
                    threading.Thread(target=_deliver_single_pass_gift, args=(uid, dict(user), gid, glabel), daemon=True).start()

                self._reply(200, json.dumps({"ok": True, "stars": stars, "gift": bool(gift_to_send)}).encode("utf-8"))

            elif self.path.startswith("/api/pass/claim_all"):
                user = validate_init_data(data.get("initData", ""))
                if not user:
                    self._reply(401, b'{"ok": false, "error": "auth"}')
                    return
                uid = str(user.get("id", ""))
                gifts_to_send = []
                claimed_count = 0
                with LOCK:
                    me = PLAYERS.get(uid)
                    if not me:
                        self._reply(200, b'{"ok": false, "error": "nouser"}')
                        return
                    _pass_ensure(me)
                    cur_lvl = _pass_calc_lvl(me["passXp"])
                    is_roy = _pass_is_royal(me)
                    for item in PASS_LEVELS:
                        lv = item["lvl"]
                        if cur_lvl < lv:
                            continue
                        if lv not in me["passClaimFree"]:
                            me["passClaimFree"].append(lv)
                            rew = item["free"]
                            if rew["type"] == "stars":
                                me["stars"] = int(me.get("stars", 0) or 0) + int(rew["val"])
                            else:
                                gifts_to_send.append((rew["gid"], rew["label"]))
                            claimed_count += 1
                        if is_roy and lv not in me["passClaimRoyal"]:
                            me["passClaimRoyal"].append(lv)
                            rew = item["royal"]
                            if rew["type"] == "stars":
                                me["stars"] = int(me.get("stars", 0) or 0) + int(rew["val"])
                            else:
                                gifts_to_send.append((rew["gid"], rew["label"]))
                            claimed_count += 1
                    if claimed_count == 0:
                        self._reply(200, b'{"ok": false, "error": "nothing"}')
                        return
                    _sync_ledger_balance(uid, me["stars"], reason="pass_claim_all", req_id=data.get("reqId"))
                    me["ts"] = time.time()
                    save_players(immediate=True)
                    stars = int(me.get("stars", 0) or 0)

                def _deliver_pass_gifts(_uid, _user, _items):
                    for _gid, _glabel in _items:
                        sent = send_real_gift(_uid, _gid)
                        if sent:
                            try:
                                bot.send_message(int(_uid), f" Награда Mishka Pass: подарок {_glabel} отправлен тебе!")
                            except Exception:
                                pass
                            notify_admin(f" Mishka Pass подарок выдан авто: {esc(display_name(_user))} — {_glabel}")
                        else:
                            req = {
                                "uid": _uid, "type": "gift", "id": _gid, "id_gift": _gid,
                                "gift": f"Pass: {_glabel}", "stars": 0,
                                "name": display_name(_user),
                                "username": (_user.get("username") or "").lstrip("@"),
                            }
                            add_request(req)
                            notify_admin_request(req)
                if gifts_to_send:
                    threading.Thread(target=_deliver_pass_gifts, args=(uid, dict(user), list(gifts_to_send)), daemon=True).start()

                self._reply(200, json.dumps({"ok": True, "stars": stars, "count": claimed_count, "gifts": len(gifts_to_send)}).encode("utf-8"))

            elif self.path.startswith("/api/ref/info"):
                user = validate_init_data(data.get("initData", ""))
                if not user:
                    self._reply(401, b'{"ok": false, "error": "auth"}')
                    return
                uid = str(user.get("id", ""))
                with LOCK:
                    me = PLAYERS.get(uid)
                    if not me:
                        self._reply(200, b'{"ok": false, "error": "nouser"}')
                        return
                    friends = []
                    for pid, p in PLAYERS.items():
                        if str(p.get("refBy") or "") == uid:
                            friends.append({
                                "name": "Стример" if p.get("hideNick") else (p.get("name") or "Игрок"),
                                "avatar": p.get("avatar") or "snow",
                                "lvl": player_level(p),
                            })
                    actual_cnt = len(friends)
                    if int(me.get("refCount", 0) or 0) != actual_cnt:
                        me["refCount"] = actual_cnt
                        save_players()
                    out = {
                        "ok": True,
                        "link": "https://" + "t.me/" + BOT_USERNAME + "?start=" + uid,
                        "count": actual_cnt,
                        "earned": round(float(me.get("refEarned", 0) or 0), 2),
                        "joinBonus": REF_JOIN_BONUS,
                        "newbieBonus": REF_NEWBIE_BONUS,
                        "percent": int(REF_PERCENT * 100),
                        "friends": friends[-25:],
                    }
                self._reply(200, json.dumps(out, ensure_ascii=False).encode("utf-8"))
            elif self.path.startswith("/api/bonus/daily"):
                user = validate_init_data(data.get("initData", ""))
                if not user:
                    self._reply(401, b'{"ok": false, "error": "auth"}')
                    return
                uid = str(user.get("id", ""))
                day = time.strftime("%Y-%m-%d", time.gmtime(time.time() + 3 * 3600))
                yday = time.strftime("%Y-%m-%d", time.gmtime(time.time() + 3 * 3600 - 86400))
                with LOCK:
                    me = PLAYERS.get(uid)
                    if not me:
                        self._reply(200, b'{"ok": false, "error": "nouser"}')
                        return
                    if me.get("dailyDay") == day:
                        self._reply(200, b'{"ok": false, "error": "claimed"}')
                        return
                    if LEDGER_500 is not None and not LEDGER_500.claim_once(int(uid), f"daily:{day}"):
                        self._reply(200, b'{"ok": false, "error": "claimed"}')
                        return
                    streak = (int(me.get("dailyStreak", 0) or 0) + 1) if me.get("dailyDay") == yday else 1
                    streak = min(7, max(1, streak))
                    reward = 21 if streak == 7 else streak
                    me["dailyDay"] = day
                    me["dailyStreak"] = streak
                    me["stars"] = int(me.get("stars", 0) or 0) + reward
                    _sync_ledger_balance(uid, me["stars"], reason=f"daily_{day}", req_id=data.get("reqId"))
                    me["ts"] = time.time()
                    save_players(immediate=True)
                    stars = me["stars"]
                self._reply(200, json.dumps({"ok": True, "reward": reward, "streak": streak, "stars": stars}).encode("utf-8"))

            elif self.path.startswith("/api/bonus/wheel"):
                user = validate_init_data(data.get("initData", ""))
                if not user:
                    self._reply(401, b'{"ok": false, "error": "auth"}')
                    return
                uid = str(user.get("id", ""))
                day = time.strftime("%Y-%m-%d", time.gmtime(time.time() + 3 * 3600))
                sectors = [(0, 2, 20), (1, 5, 20), (2, 1, 25), (3, 10, 8), (4, 3, 15), (5, 50, 1), (6, 15, 4), (7, 5, 7)]
                with LOCK:
                    me = PLAYERS.get(uid)
                    if not me:
                        self._reply(200, b'{"ok": false, "error": "nouser"}')
                        return
                    if me.get("wheelDay") == day:
                        self._reply(200, b'{"ok": false, "error": "claimed"}')
                        return
                    if LEDGER_500 is not None and not LEDGER_500.claim_once(int(uid), f"wheel:{day}"):
                        self._reply(200, b'{"ok": false, "error": "claimed"}')
                        return
                    r = random.random() * 100.0
                    acc = 0.0
                    pick_idx, reward = 2, 1
                    for idx_s, val_s, w_s in sectors:
                        acc += w_s
                        if r <= acc:
                            pick_idx, reward = idx_s, val_s
                            break
                    me["wheelDay"] = day
                    me["stars"] = int(me.get("stars", 0) or 0) + reward
                    _sync_ledger_balance(uid, me["stars"], reason=f"wheel_{day}", req_id=data.get("reqId"))
                    me["ts"] = time.time()
                    save_players(immediate=True)
                    stars = me["stars"]
                self._reply(200, json.dumps({"ok": True, "idx": pick_idx, "reward": reward, "stars": stars}).encode("utf-8"))
            elif self.path.startswith("/api/topup"):
                user = validate_init_data(data.get("initData", ""))
                if not user:
                    self._reply(401, b'{"ok": false, "error": "auth"}')
                    return
                try:
                    n = int(data.get("stars") or 0)
                except Exception:
                    n = 0
                if n < TOPUP_MIN or n > TOPUP_MAX:
                    self._reply(200, json.dumps({"ok": False, "error": "range", "message": "Пополнение от 1 до 500 ⭐"}, ensure_ascii=False).encode("utf-8"))
                    return
                try:
                    link = bot.create_invoice_link(
                        provider_token="",
                        title=f"Пополнение {n} ⭐",
                        description=f"{n} звёзд для Mishka App",
                        payload=f"topup_{n}",
                        currency="XTR",
                        prices=[LabeledPrice(label=f"{n} ⭐", amount=n)],
                    )
                    self._reply(200, json.dumps({"ok": True, "invoice": link}).encode("utf-8"))
                except Exception as e:
                    print("topup error:", e)
                    self._reply(200, b'{"ok": false}')

            elif self.path.startswith("/api/crash/verify"):
                try:
                    v_idx = int(data.get("idx"))
                except Exception:
                    v_idx = -1
                ms = int(time.time() * 1000)
                cur_idx, _st = cr_anchor(ms)
                if v_idx < 0 or v_idx >= cur_idx:
                    self._reply(200, json.dumps({"ok": False, "error": "pending", "message": "Раунд ещё не завершён"}, ensure_ascii=False).encode("utf-8"))
                    return
                pf = cr_proof_of(v_idx)
                _dig = hashlib.sha256(f"crash_v3:{pf['proof']}".encode()).hexdigest()
                _rv = int(_dig[:12], 16) / float(0x1000000000000)
                _band_idx = next((bi for bi, (top, _lo, _hi) in enumerate(CRASH_BANDS) if _rv < top), len(CRASH_BANDS) - 1)
                self._reply(200, json.dumps({"ok": True, "version": "v841", "idx": v_idx, "band": _band_idx, "commit": pf["commit"], "proof": pf["proof"], "crash_point": pf["crash_point"], "formula": "sha256(crash_v3:<proof>)"}, ensure_ascii=False).encode("utf-8"))
            elif self.path.startswith("/api/crash/state"):
                user = validate_init_data(data.get("initData", ""))
                if user:
                    _uid = str(user.get("id", ""))
                    with LOCK:
                        _p = PLAYERS.get(_uid)
                        if _p:
                            _p["ts"] = time.time()
                ms = int(time.time() * 1000)
                cur, _start = cr_anchor(ms)
                with LOCK:
                    for k in [k for k in CRASH_BETS if k < cur - 4]:
                        CRASH_BETS.pop(k, None)
                self._reply(200, json.dumps(cr_state_response(user, ms), ensure_ascii=False).encode("utf-8"))

            elif self.path.startswith("/api/crash/bet"):
                user = validate_init_data(data.get("initData", "") or self.headers.get("X-Init-Data", ""))
                if not user:
                    self._reply(401, b'{"ok": false, "error": "auth"}')
                    return
                uid = str(user.get("id", ""))
                ms = int(time.time() * 1000)
                idx, ph, t, left, _prev = cr_phase(ms)
                if ph != "bet":
                    self._reply(200, b'{"ok": false, "error": "closed"}')
                    return
                if left < 300:
                    self._reply(200, b'{"ok": false, "error": "closed"}')
                    return
                try:
                    amt = int(data.get("amount") or 0)
                except Exception:
                    amt = 0
                if amt < CRASH_MIN_AMT or amt > CRASH_MAX_AMT:
                    self._reply(200, json.dumps({"ok": False, "error": "range", "message": "Ставка в Краше от 1 до 500 ⭐"}, ensure_ascii=False).encode("utf-8"))
                    return
                auto = data.get("auto")
                if auto is not None:
                    try:
                        _af = float(auto)
                        auto = round(max(1.10, min(CRASH_AUTO_MAX, _af)), 2) if math.isfinite(_af) else None
                    except Exception:
                        auto = None
                if not _rate_ok(f"cbet:{uid}", 0.4):
                    self._reply(200, json.dumps({"ok": False, "error": "rate", "message": "Слишком часто — подожди 0.4 с"}, ensure_ascii=False).encode("utf-8"))
                    return
                with LOCK:
                    me = PLAYERS.get(uid)
                    if not me:
                        self._reply(200, b'{"ok": false, "error": "nouser"}')
                        return
                    if int(me.get("stars", 0) or 0) < amt:
                        self._reply(200, json.dumps({"ok": False, "error": "stars", "message": "Недостаточно звёзд на балансе"}, ensure_ascii=False).encode("utf-8"))
                        return
                    if not _claim_req_once(uid, data, f"crash_bet_{idx}"):
                        self._reply(200, json.dumps({"ok": False, "error": "already", "message": "Ставка на этот раунд уже принята"}, ensure_ascii=False).encode("utf-8"))
                        return
                    rd = CRASH_BETS.setdefault(idx, {})
                    if uid in rd:
                        self._reply(200, json.dumps({"ok": False, "error": "already", "message": "Ставка на этот раунд уже принята"}, ensure_ascii=False).encode("utf-8"))
                        return
                    me["stars"] = int(me.get("stars", 0) or 0) - amt
                    rd[uid] = {"name": display_name(user), "amt": amt, "auto": auto, "cash": None}
                    _sync_ledger_balance(uid, me["stars"], reason=f"crash_bet_{idx}", req_id=data.get("reqId"))
                    qprog(uid, "crash", 1)
                    save_players()
                    stars = me["stars"]
                self._reply(200, json.dumps({"ok": True, "stars": stars}).encode("utf-8"))

            elif self.path.startswith("/api/crash/cashout"):
                user = validate_init_data(data.get("initData", "") or self.headers.get("X-Init-Data", ""))
                if not user:
                    self._reply(401, b'{"ok": false, "error": "auth"}')
                    return
                uid = str(user.get("id", ""))
                if not _rate_ok(f"ccash:{uid}", 0.2):
                    self._reply(200, json.dumps({"ok": False, "error": "rate", "message": "Запрос уже обрабатывается"}, ensure_ascii=False).encode("utf-8"))
                    return
                ms = int(time.time() * 1000)
                idx, ph, t, left, _prev = cr_phase(ms)
                try:
                    ridx = int(data.get("idx") or 0)
                except Exception:
                    ridx = idx
                # Льготное окно 700мс на сетевой пинг при нажатии «Забрать»
                if (ph != "fly" or ridx != idx) and ridx == idx - 1:
                    _, ph_grace, t_grace, _, _ = cr_phase(ms - 750)
                    if ph_grace == "fly":
                        ms = ms - 750
                        idx, ph, t = ridx, "fly", t_grace
                if ph != "fly" or ridx != idx:
                    self._reply(200, b'{"ok": false, "error": "closed"}')
                    return
                m = cr_mult_at(ms)
                fed_crash = None
                with LOCK:
                    rd = CRASH_BETS.get(idx)
                    b = rd.get(uid) if rd else None
                    me = PLAYERS.get(uid)
                    if b and b.get("cash") is not None and me:
                        _rq = str(data.get("reqId") or "").strip()[:64]
                        _prev_c = (me.get("crashLastCash") or {}).get(_rq)
                        if isinstance(_prev_c, dict):
                            self._reply(200, json.dumps(_prev_c, ensure_ascii=False).encode("utf-8"))
                            return
                        _amx = float(b["cash"])
                        _awn = _money_mul(b["amt"], _amx)
                        _ast = int(me.get("stars", 0) or 0)
                        self._reply(200, json.dumps({"ok": True, "auto": True, "win": _awn, "mult": _amx, "stars": _ast, "wallet": _ast}, ensure_ascii=False).encode("utf-8"))
                        return
                    if not b or not me:
                        self._reply(200, json.dumps({"ok": False, "error": "nobet", "message": "Нет активной ставки в раунде"}, ensure_ascii=False).encode("utf-8"))
                        return
                    mx = m
                    win = _money_mul(b["amt"], mx)
                    me["stars"] = int(me.get("stars", 0) or 0) + win
                    me["ts"] = time.time()
                    b["cash"] = mx
                    _sync_ledger_balance(uid, me["stars"], reason=f"crash_win_{idx}", req_id=data.get("reqId"))
                    if mx >= 1.30:
                        _pass_add_xp(uid, b["amt"] * 0.2)
                    save_players()
                    if mx >= 2:
                        qprog(uid, "crashx2", 1)
                    stars = me["stars"]
                    if win >= FEED_MIN_WIN:
                        cap_x = f"×{cr_mult_of(idx):.2f}".replace(".", ",")
                        fed_crash = (uid, b.get("name") or "Игрок", int(b["amt"]), float(mx), int(win), cap_x)
                if fed_crash:
                    u_f, nm_f, amt_f, mx_f, win_f, cap_f = fed_crash
                    threading.Thread(
                        target=feed_win,
                        args=("<b>Краш</b>", u_f, nm_f, amt_f, mx_f, win_f),
                        kwargs={"img": "crash", "meta": {"auto": False, "crash_at": cap_f}},
                        daemon=True
                    ).start()
                    push_live_win("crash", f"+{win_f} ⭐", "🚀", u_f, "Краш")
                _c_resp = {"ok": True, "win": win, "mult": mx, "stars": stars, "wallet": stars}
                _rq_s = str(data.get("reqId") or "").strip()[:64]
                if _rq_s:
                    with LOCK:
                        _mp = PLAYERS.get(uid)
                        if _mp is not None:
                            _cm = dict(_mp.get("crashLastCash") or {})
                            _cm[_rq_s] = _c_resp
                            if len(_cm) > 12:
                                for _ok in list(_cm.keys())[:-12]:
                                    _cm.pop(_ok, None)
                            _mp["crashLastCash"] = _cm
                            save_players(immediate=True)
                self._reply(200, json.dumps(_c_resp, ensure_ascii=False).encode("utf-8"))

            elif self.path.startswith("/api/ach/claim"):
                user = validate_init_data(data.get("initData", ""))
                if not user:
                    self._reply(401, b'{"ok": false, "error": "auth"}')
                    return
                uid = str(user.get("id", ""))
                aid = str(data.get("id") or "")
                ach_rewards = {
                    "run1": 3, "crash1": 5, "arena1": 5, "tower1": 5,
                    "best1k": 10, "mult5": 10, "best3k": 15, "run25": 15,
                    "crash10": 20, "streak7": 20, "best5k": 25,
                }
                rew = ach_rewards.get(aid, 0)
                if not rew:
                    self._reply(200, b'{"ok": false, "error": "bad"}')
                    return
                with LOCK:
                    me = PLAYERS.get(uid)
                    if not me:
                        self._reply(200, b'{"ok": false, "error": "nouser"}')
                        return
                    done = me.setdefault("achDone", [])
                    if aid in done:
                        self._reply(200, json.dumps({"ok": True, "already": True, "stars": int(me.get("stars", 0) or 0)}).encode("utf-8"))
                        return
                    if LEDGER_500 is not None and not LEDGER_500.claim_once(int(uid), f"ach:{aid}"):
                        self._reply(200, b'{"ok": false, "error": "claimed"}')
                        return
                    done.append(aid)
                    me["stars"] = int(me.get("stars", 0) or 0) + rew
                    _sync_ledger_balance(uid, me["stars"], reason=f"ach_{aid}", req_id=data.get("reqId"))
                    me["ts"] = time.time()
                    save_players(immediate=True)
                    stars = me["stars"]
                push_live_win("ach", f"+{rew} ⭐", "🏆", uid, "Достижение")
                self._reply(200, json.dumps({"ok": True, "reward": rew, "stars": stars}).encode("utf-8"))
            else:
                self._reply(404, b'{"ok": false}')
        except Exception as e:
            print("POST error:", e)
            traceback.print_exc()
            try:
                self._reply(500, b'{"ok": false}')
            except Exception:
                pass

    def log_message(self, *args):
        pass


def run_api():
    ports = []
    try:
        env_port = int(os.environ.get("PORT", 0) or 0)
        if env_port:
            ports.append(env_port)
    except Exception:
        pass
    if 8080 not in ports:
        ports.append(8080)
    ThreadingHTTPServer.allow_reuse_address = True
    while True:
        for port in ports:
            try:
                srv = ThreadingHTTPServer(("0.0.0.0", port), ApiHandler)
                print(f"API listening on 0.0.0.0:{port}", flush=True)
                srv.serve_forever()
            except Exception as e:
                print("API port", port, "failed:", e, flush=True)
        time.sleep(1.5)


@bot.message_handler(commands=['start'])
def cmd_start(message):
    ensure_season()
    uid = str(message.from_user.id)
    if MAINTENANCE and message.from_user.id != ADMIN_ID:
        bot.send_message(message.chat.id, "🛠 Бот обновляется. Попробуй зайти чуть позже.")
        return
    uname = (message.from_user.username or "").lstrip("@")

    # Обновляем имя пользователя в базе
    with LOCK:
        p = PLAYERS.get(uid)
        if p is not None and uname and p.get("username") != uname:
            p["username"] = uname
            save_players()

        changed = False
        for r in REQUESTS:
            if r.get("uid") == uid and uname and r.get("username") != uname:
                r["username"] = uname
                changed = True
        if changed:
            save_json(REQUESTS_FILE, REQUESTS)

    # Обработка реферальной ссылки (строго 1 раз для нового игрока)
    ref = ""
    try:
        parts = message.text.split(maxsplit=1)
        if len(parts) > 1:
            ref = str(parts[1]).strip()
    except Exception:
        ref = ""

    try:
        _gw_record_start(uid, uname, message.from_user.first_name or '', ref)
    except Exception:
        pass
    reward_to_inviter = False
    with LOCK:
        is_brand_new = (uid not in PLAYERS)
        if not is_brand_new:
            _cur_p = PLAYERS[uid]
            if not _cur_p.get("refChecked"):
                _cur_p["refChecked"] = True
                save_players()
        if is_brand_new:
            PLAYERS[uid] = {
                "id": uid,
                "username": uname,
                "name": message.from_user.first_name or "Игрок",
                "stars": REF_NEWBIE_BONUS if (ref and ref.isdigit() and ref != uid and ref in PLAYERS) else 0,
                "best": 0,
                "inv": [],
                "skins": [],
                "currentSkin": "bear",
                "avatar": "snow",
                "boostUntil": 0,
                "passUntil": 0,
                "passWeek": week_num(),
                "passXp": 0.0,
                "passClaimFree": [],
                "passClaimRoyal": [],
                "refBy": ref if (ref and ref.isdigit() and ref != uid and ref in PLAYERS) else "",
                "refChecked": True,
                "refCount": 0,
                "refEarned": 0.0,
                "seasonNum": week_num(),
                "seasonStart": 0,
                "seasonPts": 0,
                "ts": time.time(),
            }
            if PLAYERS[uid]["refBy"]:
                inv = PLAYERS[ref]
                inv["stars"] = int(inv.get("stars", 0) or 0) + REF_JOIN_BONUS
                inv["refCount"] = int(inv.get("refCount", 0) or 0) + 1
                inv["refEarned"] = round(float(inv.get("refEarned", 0) or 0) + REF_JOIN_BONUS, 2)
                _sync_ledger_balance(ref, inv["stars"], reason="ref_join_bonus")
                reward_to_inviter = True
            _sync_ledger_balance(uid, PLAYERS[uid]["stars"], reason="start_init")
            save_players(immediate=True)

    if reward_to_inviter:
        try:
            bot.send_message(
                int(ref),
                f" Новый друг <b>{esc(display_name(message.from_user))}</b> зарегистрировался по твоей ссылке!\n"
                f"Начислено <b>+{REF_JOIN_BONUS} зв.</b> + 5% со всех его пополнений.",
                parse_mode="HTML"
            )
        except Exception:
            pass
        try:
            bot.send_message(
                int(uid),
                f"🎁 Ты перешёл по приглашению друга и получил приветственный бонус <b>+{REF_NEWBIE_BONUS} зв.</b>!",
                parse_mode="HTML"
            )
        except Exception:
            pass

    # Кнопка
    markup = InlineKeyboardMarkup()
    markup.add(InlineKeyboardButton(
        "🎮 Открыть игру",
         web_app=telebot.types.WebAppInfo(url=PUBLIC_URL)
    ))

    bot.send_message(
        message.chat.id,
        " С наступающим 2027 годом! Заходи в зимний мир Mishka Game по кнопке ниже 👇\n Для пополнения нажми  в самой игре",
        reply_markup=markup
    )



# ===== MISHKA UPGRADES · КЕЙСЫ =====
CASE_PRICES = {"basic": 25, "rare": 100, "legend": 500}
CASE_PRIZE_TABLE = {
    "basic": [(0.48, 0), (0.28, 5), (0.12, 10), (0.06, 20), (0.03, 40), (0.02, 100), (0.007, 300), (0.003, 1000)],
    "rare": [(0.52, 0), (0.25, 25), (0.10, 50), (0.06, 100), (0.04, 200), (0.02, 400), (0.008, 1000), (0.002, 2500)],
    "legend": [(0.55, 0), (0.22, 100), (0.10, 250), (0.06, 500), (0.04, 1000), (0.02, 2000), (0.008, 5000), (0.002, 15000)],
}



def _case_clean_cseed(raw):
    s = "".join(ch for ch in str(raw or "") if ch.isalnum() or ch in "-_")
    return s[:32] or "default"

def _case_next_seed(player_rec):
    pending = str(player_rec.get("casePendingSeed") or "")
    if len(pending) != 32:
        pending = secrets.token_hex(16)
        player_rec["casePendingSeed"] = pending
    return pending, hashlib.sha256(pending.encode()).hexdigest()

def _case_stats_norm(player_rec):
    st = player_rec.get("caseStats")
    if not isinstance(st, dict):
        st = {}
    out = {
        "opened": int(st.get("opened", 0) or 0),
        "spent": int(st.get("spent", 0) or 0),
        "won": int(st.get("won", 0) or 0),
        "bestDrop": int(st.get("bestDrop", 0) or 0),
        "streak": int(st.get("streak", 0) or 0),
        "maxStreak": int(st.get("maxStreak", 0) or 0),
    }
    out["netProfit"] = int(out["won"] - out["spent"])
    out["roi"] = round((out["netProfit"] * 100.0) / out["spent"], 1) if out["spent"] > 0 else 0.0
    player_rec["caseStats"] = out
    return out

def _case_pick_from_roll(tier, r):
    table = CASE_PRIZE_TABLE[tier]
    acc = 0.0
    for w, v in table:
        acc += w
        if r < acc:
            return int(v)
    return int(table[-1][1])

def _case_make_strip(tier, win_val, win_idx=28, total_len=38):
    table = CASE_PRIZE_TABLE[tier]
    rng = secrets.SystemRandom()
    strip = []
    for _ in range(total_len):
        strip.append(_case_pick_from_roll(tier, rng.random()))
    strip[win_idx] = int(win_val)
    return strip

# ===== /MISHKA UPGRADES · КЕЙСЫ =====
# ===== MISHKA UPGRADES · ВОЛНА 2 (ЕЖЕДНЕВНЫЕ ЗАДАНИЯ) =====
QUESTS_FILE = "/data/quests.json"
QUEST_POOL = [
    ("run3",    "Сделай 3 забега в раннере",       "run",     3,   3),
    ("run400",  "Набери 400 очков за один забег",  "runbest", 400, 4),
    ("crash3",  "Сделай 3 ставки в краше",         "crash",   3,   3),
    ("crashx2", "Забери x2.00 или выше в краше",   "crashx2", 1,   4),
    ("tower2",  "Забери выигрыш в Башне 2 раза",   "tower",   2,   4),
    ("case1",   "Вскрой 1 кейс",                   "case",    1,   3),
    ("arena1",  "Сыграй раунд в арене",            "arena",   1,   3),
    ("dice1",   "Выиграй дуэль в костях",       "dice",    1,   4),
    ("upg3",    "Сделай 3 попытки в Апгрейде",  "upgrade", 3,   4),
]
QUEST_BONUS = 3
QUESTS_MEM = {}


_QUESTS_LOADED = False

def _quests_today(uid):
    global _QUESTS_LOADED
    day = time.strftime("%Y-%m-%d", time.gmtime(time.time() + 3 * 3600))
    if not _QUESTS_LOADED:
        saved = load_json(QUESTS_FILE, {})
        if isinstance(saved, dict):
            QUESTS_MEM.update(saved)
        _QUESTS_LOADED = True
    st = QUESTS_MEM.get(uid)
    if st and st.get("day") == day:
        return st
    seed = int(hashlib.md5((day + "|" + uid).encode("utf-8")).hexdigest()[:8], 16)
    rnd = random.Random(seed)
    picks = rnd.sample(QUEST_POOL, 3)
    st = {"day": day,
          "qs": [{"id": q[0], "txt": q[1], "kind": q[2], "goal": q[3],
                  "rew": q[4], "prog": 0, "done": False} for q in picks],
          "bonus": False}
    QUESTS_MEM[uid] = st
    return st


def _quests_save(uid, st):
    try:
        with LOCK:
            QUESTS_MEM[uid] = st
            snap = dict(QUESTS_MEM)
        save_json(QUESTS_FILE, snap)
    except Exception:
        pass


def qprog(uid, kind, val=1, mode="inc"):
    try:
        uid = str(uid)
        with LOCK:
            st = _quests_today(uid)
            changed = False
            for q in st["qs"]:
                if q["done"] or q["kind"] != kind:
                    continue
                raw_new = q["prog"] + val if mode == "inc" else max(q["prog"], int(val))
                newv = min(int(q["goal"]), int(raw_new))
                if newv > q["prog"]:
                    q["prog"] = newv
                    changed = True
                if q["prog"] >= q["goal"]:
                    q["done"] = True
                    changed = True
                    p = PLAYERS.get(uid)
                    if p:
                        p["stars"] = int(p.get("stars", 0) or 0) + q["rew"]
                        _sync_ledger_balance(uid, p["stars"], reason=f"quest_{q['id']}")
                        p["ts"] = time.time()
            if changed:
                if all(q["done"] for q in st["qs"]) and not st.get("bonus"):
                    st["bonus"] = True
                    p = PLAYERS.get(uid)
                    if p:
                        p["stars"] = int(p.get("stars", 0) or 0) + QUEST_BONUS
                        _sync_ledger_balance(uid, p["stars"], reason="quest_bonus")
                _quests_save(uid, st)
                save_players(immediate=True)
    except Exception as e:
        print("quest error:", e)
# ===== /MISHKA UPGRADES · ВОЛНА 2 =====
# @V900:DICE:HELPERS
def _dice_clean_cseed(raw):
    s = "".join(ch for ch in str(raw or "") if ch.isalnum() or ch in "-_")
    return s[:32] or "d900"

def _dice_next_seed(player_rec):
    pending = str(player_rec.get("dicePendingSeed") or "")
    if len(pending) != 32:
        pending = secrets.token_hex(16)
        player_rec["dicePendingSeed"] = pending
    return pending, hashlib.sha256(pending.encode()).hexdigest()

def _dice_stats_norm(player_rec):
    st = player_rec.get("diceStats")
    if not isinstance(st, dict):
        st = dict()
    out = {
        "rolls": int(st.get("rolls", 0) or 0),
        "wins": int(st.get("wins", 0) or 0),
        "wagered": int(st.get("wagered", 0) or 0),
        "won": int(st.get("won", 0) or 0),
        "streak": int(st.get("streak", 0) or 0),
        "maxStreak": int(st.get("maxStreak", 0) or 0),
        "loseStreak": int(st.get("loseStreak", 0) or 0),
        "maxLoseStreak": int(st.get("maxLoseStreak", 0) or 0),
        "sumMe": int(st.get("sumMe", 0) or 0),
        "sumBot": int(st.get("sumBot", 0) or 0),
        "doubles": int(st.get("doubles", 0) or 0),
        "twelves": int(st.get("twelves", 0) or 0),
        "snakes": int(st.get("snakes", 0) or 0),
        "rerolls": int(st.get("rerolls", 0) or 0),
    }
    out["netProfit"] = int(out["won"] - out["wagered"])
    out["roi"] = round((out["netProfit"] * 100.0) / out["wagered"], 2) if out["wagered"] > 0 else 0.0
    out["winRate"] = round((out["wins"] * 100.0) / out["rolls"], 2) if out["rolls"] > 0 else 0.0
    player_rec["diceStats"] = out
    return out

def _dice_roll_provably_fair(seed, canonical):
    rerolls = 0
    for step in range(64):
        digest = hmac.new(seed.encode(), f"{canonical}:{step}".encode(), hashlib.sha256).hexdigest()
        d1 = (int(digest[0:4], 16) % 6) + 1
        d2 = (int(digest[4:8], 16) % 6) + 1
        b1 = (int(digest[8:12], 16) % 6) + 1
        b2 = (int(digest[12:16], 16) % 6) + 1
        if d1 + d2 != b1 + b2:
            return d1, d2, b1, b2, rerolls, digest
        rerolls += 1
    return 4, 3, 3, 2, rerolls, hashlib.sha256(canonical.encode()).hexdigest()

DICE_V900_TERMS = ["динамика", "ровность", "предсказуемость", "без кривизны", "без лишнего шума", "красивое оформление", "качество", "звук", "обработка звука", "выверенность", "работоспособность", "плавность", "оптимизация", "автономность", "эргономика", "тактильность", "стабильность", "отклик", "энергоэффективность", "производительность", "быстродействие", "равномерность", "согласованность", "целостность", "аккуратность", "чистота", "прозрачность", "детализация", "разборчивость", "баланс", "естественность", "мягкость", "четкость", "точность", "надежность", "устойчивость", "безотказность", "долговечность", "ремонтопригодность", "адаптивность", "масштабируемость", "совместимость", "универсальность", "функциональность", "практичность", "удобство", "интуитивность", "понятность", "доступность", "управляемость", "маневренность", "гибкость", "вариативность", "последовательность", "ритмичность", "синхронность", "бесшовность", "непрерывность", "бесперебойность", "своевременность", "оперативность", "мгновенность", "быстрота", "скорость", "реактивность", "чувствительность", "восприимчивость", "отзывчивость", "гладкость", "равновесность", "сбалансированность", "гармоничность", "эстетичность", "выразительность", "лаконичность", "читаемость", "различимость", "комфортность", "ресурсоэффективность", "итоговая целостность"]
# @V900:DICE:HELPERS:END
DICE_MIN = 1
DICE_MAX = 100
DICE_PAYOUT = 2.0
DICE_WIN_CHANCE = 0.50
# ===== MISHKA PASS (ПАСС РОЯЛЬ) =====
PASS_PRICE = 150
PASS_LEVELS = [
    {"lvl": 1,  "free": {"type": "stars", "val": 2,  "label": "2 ⭐"},  "royal": {"type": "stars", "val": 10, "label": "10 ⭐"}},
    {"lvl": 2,  "free": {"type": "stars", "val": 2,  "label": "2 ⭐"},  "royal": {"type": "stars", "val": 12, "label": "12 ⭐"}},
    {"lvl": 3,  "free": {"type": "stars", "val": 3,  "label": "3 ⭐"},  "royal": {"type": "stars", "val": 15, "label": "15 ⭐"}},
    {"lvl": 4,  "free": {"type": "stars", "val": 3,  "label": "3 ⭐"},  "royal": {"type": "stars", "val": 18, "label": "18 ⭐"}},
    {"lvl": 5,  "free": {"type": "stars", "val": 5,  "label": "5 ⭐"},  "royal": {"type": "gift",  "gid": "5170145012310081615", "label": "Сердечко 💝"}},
    {"lvl": 6,  "free": {"type": "stars", "val": 3,  "label": "3 ⭐"},  "royal": {"type": "stars", "val": 15, "label": "15 ⭐"}},
    {"lvl": 7,  "free": {"type": "stars", "val": 4,  "label": "4 ⭐"},  "royal": {"type": "stars", "val": 20, "label": "20 ⭐"}},
    {"lvl": 8,  "free": {"type": "stars", "val": 4,  "label": "4 ⭐"},  "royal": {"type": "stars", "val": 22, "label": "22 ⭐"}},
    {"lvl": 9,  "free": {"type": "stars", "val": 5,  "label": "5 ⭐"},  "royal": {"type": "stars", "val": 25, "label": "25 ⭐"}},
    {"lvl": 10, "free": {"type": "stars", "val": 8,  "label": "8 ⭐"},  "royal": {"type": "gift",  "gid": "5170144170496491616", "label": "Торт 🎂"}},
    {"lvl": 11, "free": {"type": "stars", "val": 4,  "label": "4 ⭐"},  "royal": {"type": "stars", "val": 25, "label": "25 ⭐"}},
    {"lvl": 12, "free": {"type": "stars", "val": 5,  "label": "5 ⭐"},  "royal": {"type": "stars", "val": 30, "label": "30 ⭐"}},
    {"lvl": 13, "free": {"type": "stars", "val": 5,  "label": "5 ⭐"},  "royal": {"type": "stars", "val": 35, "label": "35 ⭐"}},
    {"lvl": 14, "free": {"type": "stars", "val": 7,  "label": "7 ⭐"},  "royal": {"type": "stars", "val": 40, "label": "40 ⭐"}},
    {"lvl": 15, "free": {"type": "stars", "val": 25, "label": "25 ⭐"}, "royal": {"type": "gift",  "gid": "5170690322832818290", "label": "Кольцо 💍"}},
]

def _pass_req_xp(lvl):
    lvl = int(lvl)
    if lvl <= 0:
        return 0
    return 100 + (lvl - 1) * 200

def _pass_calc_lvl(xp):
    xp = float(xp or 0)
    cur = 0
    for it in PASS_LEVELS:
        if xp >= _pass_req_xp(it["lvl"]):
            cur = it["lvl"]
        else:
            break
    return cur



def _pass_ensure(p):
    wk = week_num()
    if p.get("passWeek") != wk:
        p["passWeek"] = wk
        p["passXp"] = 0.0
        p["passClaimFree"] = []
        p["passClaimRoyal"] = []
    p.setdefault("passXp", 0.0)
    p.setdefault("passClaimFree", [])
    p.setdefault("passClaimRoyal", [])

def _pass_is_royal(p):
    return int(p.get("passUntil", 0) or 0) > int(time.time() * 1000)

def _pass_add_xp(uid, base_xp):
    try:
        uid = str(uid)
        raw = float(base_xp or 0)
        if raw <= 0 or math.isnan(raw) or math.isinf(raw):
            return
        with LOCK:
            p = PLAYERS.get(uid)
            if not p:
                return
            _pass_ensure(p)
            mult = 1.25 if _pass_is_royal(p) else 1.0
            gain = round(min(125.0, raw * mult), 2)
            if gain <= 0:
                return
            max_xp = float(_pass_req_xp(len(PASS_LEVELS)))
            p["passXp"] = round(min(max_xp, float(p.get("passXp", 0) or 0) + gain), 2)
            save_players()
    except Exception as e:
        print("pass xp error:", e)
@bot.message_handler(content_types=['document'])
def admin_upload_html(message):
    global _PENDING_RESTORE
    if message.from_user.id != ADMIN_ID:
        return
    doc = message.document
    if not doc:
        return
    fname = (doc.file_name or "").lower()
    if _PENDING_RESTORE or fname.endswith(".json") or "backup" in fname:
        _PENDING_RESTORE = False
        try:
            file_info = bot.get_file(doc.file_id)
            downloaded = bot.download_file(file_info.file_path)
            snap = json.loads(downloaded.decode("utf-8"))
            if _apply_backup_dict(snap, overwrite=True):
                tg_push_backup(force=True)
                bot.send_message(message.chat.id, f" База восстановлена! Игроков в базе и лидерах: {len(PLAYERS)}.")
            else:
                bot.send_message(message.chat.id, "❌ Файл не похож на снимок mishka_backup.json.")
        except Exception as e:
            bot.send_message(message.chat.id, f"❌ Ошибка восстановления: {e}")
        return
    if not fname.startswith("index"):
        return
    try:
        file_info = bot.get_file(doc.file_id)
        downloaded = bot.download_file(file_info.file_path)
        low_html = downloaded[:4096].lower()
        if len(downloaded) < 500 or (b"<html" not in low_html and b"<body" not in low_html):
            bot.send_message(message.chat.id, "❌ Файл пустой или не похож на HTML — прежний index.html сохранён.")
            return
        os.makedirs("/data", exist_ok=True)
        with open("/data/index.html", "wb") as f:
            f.write(downloaded)
        ApiHandler._cached_html = downloaded
        ApiHandler._cached_html_path = "/data/index.html"
        ApiHandler._cached_html_mtime = os.path.getmtime("/data/index.html")
        bot.send_message(message.chat.id, " Готово! Файл index.html сохранён на сервер. Можешь открывать игру!")
    except Exception as e:
        bot.send_message(message.chat.id, f"❌ Ошибка: {e}")


ALL_USERS_FILE = "/data/all_users.json"
ALL_USERS = set()
_ALL_USERS_LOCK = threading.Lock()
_BC_LOCK = threading.Lock()
_BC_RUNNING = False
BC_SENT_FILE = "/data/bc_sent.json"
BC_DEDUP_FILE = "/data/bc_dedup.json"


def _load_all_users():
    raw = load_json(ALL_USERS_FILE, [])
    with _ALL_USERS_LOCK:
        if isinstance(raw, list):
            for x in raw:
                sx = str(x).strip()
                if sx.isdigit() and int(sx) > 0:
                    ALL_USERS.add(sx)
        with LOCK:
            for u in PLAYERS.keys():
                su = str(u).strip()
                if su.isdigit() and int(su) > 0:
                    ALL_USERS.add(su)
            for req in REQUESTS:
                su = str((req or {}).get("uid") or "").strip()
                if su.isdigit() and int(su) > 0:
                    ALL_USERS.add(su)
            for wd in WD_HISTORY:
                su = str((wd or {}).get("uid") or "").strip()
                if su.isdigit() and int(su) > 0:
                    ALL_USERS.add(su)
        save_json(ALL_USERS_FILE, sorted(ALL_USERS))


def _remember_user_id(uid):
    su = str(uid or '').strip()
    if not su.isdigit() or int(su) <= 0:
        return
    changed = False
    with _ALL_USERS_LOCK:
        if su not in ALL_USERS:
            ALL_USERS.add(su)
            snap = sorted(ALL_USERS)
            changed = True
    if changed:
        save_json(ALL_USERS_FILE, snap)


_orig_process_updates = bot.process_new_updates


def _tracked_process_updates(updates):
    for upd in updates or []:
        try:
            for attr in ('message', 'edited_message', 'callback_query', 'pre_checkout_query', 'my_chat_member'):
                obj = getattr(upd, attr, None)
                if not obj:
                    continue
                fu = getattr(obj, 'from_user', None)
                if fu and getattr(fu, 'id', None) and not getattr(fu, 'is_bot', False):
                    _remember_user_id(fu.id)
                    touch_user_throttled(fu.id)  # V837
                ch = getattr(obj, 'chat', None)
                if ch and getattr(ch, 'type', '') == 'private' and getattr(ch, 'id', None):
                    _remember_user_id(ch.id)
        except Exception:
            pass
    return _orig_process_updates(updates)


bot.process_new_updates = _tracked_process_updates


def _bc_markup():
    mk = InlineKeyboardMarkup()
    mk.add(InlineKeyboardButton(
        "🎮 Открыть игру",
        web_app=telebot.types.WebAppInfo(url=PUBLIC_URL),
    ))
    return mk


def _v912_slice_entities(raw_text, body_text, raw_entities):
    if not raw_text or not body_text or not raw_entities:
        return None
    pos = raw_text.find(body_text)
    if pos < 0:
        return None
    shift = len(raw_text[:pos].encode('utf-16-le')) // 2
    body_u16 = len(body_text.encode('utf-16-le')) // 2
    out = []
    for ent in raw_entities:
        try:
            off = int(getattr(ent, 'offset', 0)) - shift
            ln = int(getattr(ent, 'length', 0))
            if off < 0 or off + ln > body_u16 or ln <= 0:
                continue
            d = ent.to_dict() if hasattr(ent, 'to_dict') else dict(ent)
            d['offset'] = off
            d['length'] = ln
            out.append(telebot.types.MessageEntity.de_json(d))
        except Exception:
            continue
    return out or None


def _bc_send_one(target_id, src_chat_id, src_msg_id, text_body, markup, text_entities=None):
    for _attempt in range(3):
        try:
            if src_msg_id:
                bot.copy_message(int(target_id), int(src_chat_id), int(src_msg_id), reply_markup=markup)
            else:
                kw = {'disable_web_page_preview': True, 'reply_markup': markup}
                if text_entities:
                    kw['entities'] = text_entities
                try:
                    bot.send_message(int(target_id), text_body, **kw)
                except Exception as _ent_err:
                    if text_entities and 'entit' in str(_ent_err).lower():
                        bot.send_message(int(target_id), text_body, disable_web_page_preview=True, reply_markup=markup)
                    else:
                        raise
            return "ok"
        except Exception as exc:
            msg = str(exc)
            if "retry after" in msg.lower() or "429" in msg:
                m = _re_bc.search(r"retry after (\d+)", msg, _re_bc.IGNORECASE)
                wait_s = int(m.group(1)) + 1 if m else 2
                time.sleep(min(wait_s, 15))
                continue
            if "blocked" in msg.lower() or "deactivated" in msg.lower() or "chat not found" in msg.lower() or "initiated" in msg.lower():
                return "blocked"
            return "err"
    return "err"


@bot.message_handler(commands=["addusers", "users"])
def cmd_addusers(message):
    if not message.from_user or message.from_user.id != ADMIN_ID:
        return
    _load_all_users()
    chunks = [message.text or ""]
    rep = getattr(message, "reply_to_message", None)
    if rep:
        chunks.append(getattr(rep, "text", None) or "")
        chunks.append(getattr(rep, "caption", None) or "")
        doc = getattr(rep, "document", None)
        if doc:
            try:
                info = bot.get_file(doc.file_id)
                chunks.append(bot.download_file(info.file_path).decode("utf-8", errors="ignore"))
            except Exception:
                pass
    found = _re_bc.findall(r"\b\d{6,12}\b", "\n".join(chunks))
    added = 0
    with _ALL_USERS_LOCK:
        for x in found:
            if x not in ALL_USERS:
                ALL_USERS.add(x)
                added += 1
        snap = sorted(ALL_USERS)
    if added:
        save_json(ALL_USERS_FILE, snap)
    bot.send_message(
        message.chat.id,
        f"👥 В реестре рассылки: {len(snap)} ID (добавлено новых: {added})",
    )

@bot.message_handler(commands=["sendall", "send"])
def cmd_sendall(message):
    global _BC_RUNNING
    if not message.from_user or message.from_user.id != ADMIN_ID:
        return
    with _BC_LOCK:
        if _BC_RUNNING:
            bot.send_message(message.chat.id, "⏳ Предыдущая рассылка ещё идёт.")
            return
        _BC_RUNNING = True

    parts = (message.text or "").split(maxsplit=1)
    reply = getattr(message, "reply_to_message", None)
    src_chat_id = reply.chat.id if reply else None
    src_msg_id = reply.message_id if reply else None
    text_body = parts[1].strip() if len(parts) > 1 else ""
    only_new = False
    if text_body == "--new":
        only_new = True
        text_body = ""
    elif text_body.startswith("--new "):
        only_new = True
        text_body = text_body[6:].strip()

    if not src_msg_id and not text_body:
        with _BC_LOCK:
            _BC_RUNNING = False
        bot.send_message(
            message.chat.id,
            "Использование:\n"
            "• /sendall Текст сообщения\n"
            "• Или ответь /sendall на любой пост (фото, видео, кружок, стикер).",
        )
        return

    # unified dedup check handled under flock below

    import fcntl as _bc_fcntl
    os.makedirs('/data', exist_ok=True)
    _lock_fd = open('/data/bc_send.lock', 'a+')
    try:
        _bc_fcntl.flock(_lock_fd.fileno(), _bc_fcntl.LOCK_EX)
        _content_raw = f'{src_chat_id}:{src_msg_id}:{text_body.strip()}:{only_new}'
        _content_sig = hashlib.sha256(_content_raw.encode('utf-8')).hexdigest()
        _now_ts = time.time()
        _ded = load_json('/data/bc_dedup.json', {})
        if not isinstance(_ded, dict):
            _ded = {}
        if _now_ts - float(_ded.get(_content_sig, 0) or 0) < 180.0:
            with _BC_LOCK:
                _BC_RUNNING = False
            bot.send_message(message.chat.id, "⏳ Такая же рассылка уже запускалась менее 3 минут назад.")
            return
        _ded = {k: v for k, v in _ded.items() if _now_ts - float(v or 0) < 600.0}
        _ded[_content_sig] = _now_ts
        save_json('/data/bc_dedup.json', _ded)
    finally:
        try:
            _bc_fcntl.flock(_lock_fd.fileno(), _bc_fcntl.LOCK_UN)
            _lock_fd.close()
        except Exception:
            pass
    _load_all_users()
    with _ALL_USERS_LOCK:
        uids = sorted({str(u).strip() for u in ALL_USERS if str(u).strip().isdigit() and int(str(u).strip()) > 0})
    if only_new:
        already_sent = set(str(x) for x in (load_json(BC_SENT_FILE, []) or []))
        uids = [u for u in uids if u not in already_sent]

    total = len(uids)
    if total == 0:
        with _BC_LOCK:
            _BC_RUNNING = False
        bot.send_message(message.chat.id, "В базе пока нет пользователей.")
        return

    try:
        status_msg = bot.send_message(message.chat.id, f" Запускаю рассылку на {total} пользователей…")
        markup = _bc_markup()
        text_entities = _v912_slice_entities(message.text or '', text_body, getattr(message, 'entities', None))
    except Exception:
        with _BC_LOCK:
            _BC_RUNNING = False
        raise

    def _runner():
        global _BC_RUNNING
        sent_ok = 0
        blocked = 0
        failed = 0
        delivered_ids = set(str(x) for x in (load_json(BC_SENT_FILE, []) or []))
        t0 = time.time()
        rate_lock = threading.Lock()
        next_slot = [time.monotonic()]
        min_gap = 1.0 / 26.0

        def _task(uid_str):
            with rate_lock:
                now_m = time.monotonic()
                slot = max(now_m, next_slot[0])
                next_slot[0] = slot + min_gap
            delay = slot - time.monotonic()
            if delay > 0:
                time.sleep(delay)
            return _bc_send_one(uid_str, src_chat_id, src_msg_id, text_body, markup, text_entities)

        try:
            with ThreadPoolExecutor(max_workers=24) as pool:
                fut_map = {pool.submit(_task, u): u for u in uids}
                for f in as_completed(fut_map):
                    res = f.result()
                    if res == "ok":
                        sent_ok += 1
                        delivered_ids.add(fut_map[f])
                    elif res == "blocked":
                        blocked += 1
                    else:
                        failed += 1
        finally:
            if delivered_ids:
                save_json(BC_SENT_FILE, sorted(delivered_ids))
            with _BC_LOCK:
                _BC_RUNNING = False

        elapsed = round(time.time() - t0, 1)
        report = (
            f" Рассылка завершена за {elapsed} с\n"
            f"• Доставлено: {sent_ok}\n"
            f"• Заблокировали / не открыли диалог: {blocked}\n"
            f"• Ошибок: {failed}\n"
            f"• Всего в реестре: {total}"
        )
        try:
            bot.edit_message_text(report, message.chat.id, status_msg.message_id)
        except Exception:
            bot.send_message(message.chat.id, report)

    threading.Thread(target=_runner, daemon=True).start()

def run_bot():
    while True:
        try:
            try:
                bot.remove_webhook()
            except Exception:
                pass
            print("Starting Telegram polling...", flush=True)
            bot.infinity_polling(timeout=25, long_polling_timeout=25, skip_pending=True)
        except Exception as e:
            print("infinity_polling error:", e, flush=True)
            traceback.print_exc()
            time.sleep(3)

MAINT_FILE = "/data/maintenance.json"
_maint_raw = load_json(MAINT_FILE, {})
MAINTENANCE = bool(_maint_raw.get("on", False)) if isinstance(_maint_raw, dict) else False


def _set_maintenance(on):
    global MAINTENANCE
    MAINTENANCE = bool(on)
    save_json(MAINT_FILE, {"on": MAINTENANCE})


@bot.message_handler(commands=["maint_on", "update_on"])
def cmd_maint_on(message):
    if not message.from_user or message.from_user.id != ADMIN_ID:
        return
    _set_maintenance(True)
    bot.send_message(
        message.chat.id,
        "🛠 Режим обновления включён. Игроки видят «Бот обновляется», у тебя доступ открыт.",
    )


@bot.message_handler(commands=["maint_off", "update_off"])
def cmd_maint_off(message):
    if not message.from_user or message.from_user.id != ADMIN_ID:
        return
    _set_maintenance(False)
    bot.send_message(
        message.chat.id,
        " Режим обновления выключен. Бот снова открыт для всех игроков.",
    )
def _handle_sigterm(_signum, _frame):
    try:
        save_players(immediate=True)
        tw_save_state()
    except Exception:
        pass
    raise SystemExit(0)





# === V836_MENU_BTN_START ===
def _v836_sync_menu_button():
    try:
        _tg_api('setChatMenuButton', {
            'menu_button': {
                'type': 'web_app',
                'text': 'Играть',
                'web_app': {'url': PUBLIC_URL},
            }
        })
    except Exception as e:
        print('menu button sync error:', e)
# === V836_MENU_BTN_END ===

# === V837_ACTIVITY_START ===
ACTIVITY_DB = '/data/activity.db'
_ACTIVITY_LOCK = threading.Lock()
_ACTIVITY_CACHE = {}

def init_activity_db():
    try:
        os.makedirs(os.path.dirname(ACTIVITY_DB) or '.', exist_ok=True)
        now = int(time.time())
        with LOCK:
            seed_rows = []
            for _uid, _rec in PLAYERS.items():
                _s = str(_uid).strip()
                if _s.isdigit() and int(_s) > 0:
                    _ts = int(float((_rec or {}).get('ts', 0) or 0))
                    if _ts > 0:
                        seed_rows.append((int(_s), _ts, _ts))
        with _ACTIVITY_LOCK, _sqlite3_v837.connect(ACTIVITY_DB, timeout=10) as conn:
            conn.execute('PRAGMA journal_mode=WAL')
            conn.execute(
                'CREATE TABLE IF NOT EXISTS user_activity ('
                'user_id INTEGER PRIMARY KEY, '
                'first_seen INTEGER NOT NULL, '
                'last_seen INTEGER NOT NULL)'
            )
            conn.execute(
                'CREATE INDEX IF NOT EXISTS idx_user_activity_last_seen '
                'ON user_activity (last_seen)'
            )
            if seed_rows:
                conn.executemany(
                    'INSERT INTO user_activity (user_id, first_seen, last_seen) '
                    'VALUES (?, ?, ?) '
                    'ON CONFLICT(user_id) DO UPDATE SET '
                    'first_seen = MIN(user_activity.first_seen, excluded.first_seen), '
                    'last_seen = MAX(user_activity.last_seen, excluded.last_seen)',
                    seed_rows,
                )
    except Exception as e:
        print('init_activity_db error:', e)

def touch_user_throttled(user_id, min_interval=60):
    try:
        su = str(user_id or '').strip()
        if not su.isdigit() or int(su) <= 0:
            return
        uid_int = int(su)
        now = int(time.time())
        if now - _ACTIVITY_CACHE.get(uid_int, 0) < min_interval:
            return
        _ACTIVITY_CACHE[uid_int] = now
        if len(_ACTIVITY_CACHE) > 10000:
            for _ak in [k for k, v in _ACTIVITY_CACHE.items() if now - v > 3600]:
                _ACTIVITY_CACHE.pop(_ak, None)
            if len(_ACTIVITY_CACHE) > 10000:
                for _ak in list(_ACTIVITY_CACHE.keys())[:5000]:
                    _ACTIVITY_CACHE.pop(_ak, None)
        with _ACTIVITY_LOCK, _sqlite3_v837.connect(ACTIVITY_DB, timeout=10) as conn:
            conn.execute(
                'INSERT INTO user_activity (user_id, first_seen, last_seen) '
                'VALUES (?, ?, ?) '
                'ON CONFLICT(user_id) DO UPDATE SET '
                'last_seen = MAX(user_activity.last_seen, excluded.last_seen)',
                (uid_int, now, now),
            )
    except Exception as e:
        print('touch_user error:', e)

def get_activity_stats():
    now = int(time.time())
    day_ago = now - 86400
    month_ago = now - 30 * 86400
    try:
        with _ACTIVITY_LOCK, _sqlite3_v837.connect(ACTIVITY_DB, timeout=10) as conn:
            row = conn.execute(
                'SELECT COUNT(*), '
                'COALESCE(SUM(CASE WHEN last_seen >= ? THEN 1 ELSE 0 END), 0), '
                'COALESCE(SUM(CASE WHEN last_seen >= ? THEN 1 ELSE 0 END), 0) '
                'FROM user_activity',
                (day_ago, month_ago),
            ).fetchone()
        if row:
            return {
                'total': int(row[0] or 0),
                'active_24h': int(row[1] or 0),
                'active_30d': int(row[2] or 0),
            }
    except Exception as e:
        print('get_activity_stats error:', e)
    return {'total': len(PLAYERS), 'active_24h': 0, 'active_30d': 0}
# === V837_ACTIVITY_END ===


# === V840_RETENTION_START ===
def _v840_init_pings():
    try:
        with _ACTIVITY_LOCK, _sqlite3_v837.connect(ACTIVITY_DB, timeout=10) as conn:
            conn.execute(
                'CREATE TABLE IF NOT EXISTS retention_pings ('
                'user_id INTEGER NOT NULL, '
                'kind TEXT NOT NULL, '
                'sent_at INTEGER NOT NULL, '
                'PRIMARY KEY (user_id, kind))'
            )
    except Exception as e:
        print('v840 init pings error:', e)

def _v840_claim_ping(uid_int, kind, now_ts):
    try:
        with _ACTIVITY_LOCK, _sqlite3_v837.connect(ACTIVITY_DB, timeout=10) as conn:
            cur = conn.execute(
                'INSERT OR IGNORE INTO retention_pings (user_id, kind, sent_at) '
                'VALUES (?, ?, ?)',
                (int(uid_int), str(kind), int(now_ts)),
            )
            return cur.rowcount > 0
    except Exception:
        return False

def _v840_send_ping(uid_int, text):
    try:
        mk = InlineKeyboardMarkup()
        mk.add(InlineKeyboardButton(
            '🎮 Играть',
            web_app=telebot.types.WebAppInfo(url=PUBLIC_URL),
        ))
        bot.send_message(int(uid_int), text, reply_markup=mk)
        return True
    except Exception:
        return False

def _v840_retention_loop():
    _v840_init_pings()
    time.sleep(25)
    while True:
        try:
            now = int(time.time())
            msk_tm = time.gmtime(now + 3 * 3600)
            today = time.strftime('%Y-%m-%d', msk_tm)
            with _ACTIVITY_LOCK, _sqlite3_v837.connect(ACTIVITY_DB, timeout=10) as conn:
                conn.execute(
                    'DELETE FROM retention_pings '
                    'WHERE kind LIKE "sleep_%" AND user_id IN ('
                    'SELECT user_id FROM user_activity WHERE last_seen >= ?)',
                    (now - 2 * 86400,),
                )
                rows = conn.execute(
                    'SELECT user_id, last_seen FROM user_activity'
                ).fetchall()
            for uid_int, last_seen in rows:
                idle_days = (now - int(last_seen or 0)) / 86400.0
                tier = None
                if 3.0 <= idle_days < 7.0:
                    tier = ('sleep_3', '🐻 Давно не виделись! Загляни за ежедневным бонусом и бесплатным спином Колеса.')
                elif 7.0 <= idle_days < 20.0:
                    tier = ('sleep_7', '🎁 В Mishka Game обновились задания дня и бесплатное Колесо Фортуны — заходи забрать ')
                elif 20.0 <= idle_days < 30.0:
                    tier = ('sleep_20', ' Не теряй прогресс и рекорд! Зайди на пару секунд крутануть бесплатное Колесо.')
                if tier and _v840_claim_ping(uid_int, tier[0], now):
                    _v840_send_ping(uid_int, tier[1])
                    time.sleep(0.12)
            if msk_tm.tm_hour == 21:
                with LOCK:
                    streak_targets = [
                        (int(u), int((p or {}).get('dailyStreak', 0) or 0))
                        for u, p in PLAYERS.items()
                        if str(u).isdigit()
                        and int((p or {}).get('dailyStreak', 0) or 0) >= 2
                        and (p or {}).get('dailyDay') != today
                    ]
                for uid_int, st_val in streak_targets:
                    kind = f'streak_{today}'
                    if _v840_claim_ping(uid_int, kind, now):
                        _v840_send_ping(
                            uid_int,
                            f' До сброса дня осталось меньше 3 часов — успей забрать Бонус дня и сохранить серию {st_val}/7!',
                        )
                        time.sleep(0.12)
        except Exception as e:
            print('v840 retention loop error:', e)
        time.sleep(300)

@bot.message_handler(commands=['active'])
def cmd_active_v840(message):
    if not message.from_user or message.from_user.id != ADMIN_ID:
        return
    now = int(time.time())
    try:
        with _ACTIVITY_LOCK, _sqlite3_v837.connect(ACTIVITY_DB, timeout=10) as conn:
            row = conn.execute(
                'SELECT COUNT(*), '
                'COALESCE(SUM(CASE WHEN last_seen >= ? THEN 1 ELSE 0 END), 0), '
                'COALESCE(SUM(CASE WHEN last_seen >= ? THEN 1 ELSE 0 END), 0), '
                'COALESCE(SUM(CASE WHEN last_seen >= ? THEN 1 ELSE 0 END), 0), '
                'COALESCE(SUM(CASE WHEN last_seen >= ? THEN 1 ELSE 0 END), 0) '
                'FROM user_activity',
                (now - 3600, now - 86400, now - 7 * 86400, now - 30 * 86400),
            ).fetchone()
        total, h1, h24, d7, d30 = [int(x or 0) for x in (row or (0, 0, 0, 0, 0))]
    except Exception as e:
        bot.send_message(message.chat.id, f'Ошибка чтения активности: {e}')
        return
    txt = (
        ' <b>Активность игроков</b>\n\n'
        f'За 1 час: <b>{h1}</b>\n'
        f'За 24 часа: <b>{h24}</b>\n'
        f'За 7 дней: <b>{d7}</b>\n'
        f'За 30 дней: <b>{d30}</b>\n'
        f'Всего в базе активности: <b>{total}</b>'
    )
    bot.send_message(message.chat.id, txt, parse_mode='HTML')
# === V840_RETENTION_END ===


# v910_tg_photo_runtime
TG_PHOTO_DIR = "/data/tg_photos"
os.makedirs(TG_PHOTO_DIR, exist_ok=True)


def _v910_detect_ctype(raw):
    head = (raw or b"")[:64].lstrip()
    if head.startswith(b"<svg") or head.startswith(b"<?xml"):
        return "image/svg+xml; charset=utf-8"
    if head.startswith(b"\x89PNG"):
        return "image/png"
    if head.startswith(b"RIFF") and b"WEBP" in head[:16]:
        return "image/webp"
    return "image/jpeg"


def _v910_download_url(url):
    u = str(url or "").strip()
    if not (u.startswith("https://") or u.startswith("http://")):
        return b""
    if "api.telegram.org/file/bot" in u:
        return b""
    req = urllib.request.Request(u, headers={"User-Agent": "Mozilla/5.0"})
    with urllib.request.urlopen(req, timeout=8) as resp:
        data = resp.read()
    return data if data and len(data) > 64 else b""


def _v904_sync_tg_photo(uid, payload=None):
    try:
        suid = "".join(ch for ch in str(uid or "") if ch.isdigit())
        if not suid:
            return ""
        url = ""
        if isinstance(payload, dict):
            cand = str(payload.get("photo_url") or payload.get("photoUrl") or "").strip()
            if cand.startswith("https://") or cand.startswith("http://"):
                url = cand[:500]
        if url:
            with LOCK:
                rec = PLAYERS.get(suid)
                if isinstance(rec, dict) and rec.get("photo") != url:
                    rec["photo"] = url
                    save_players()
            raw = _v910_download_url(url)
            if raw:
                Path(os.path.join(TG_PHOTO_DIR, suid + ".jpg")).write_bytes(raw)
                miss = os.path.join(TG_PHOTO_DIR, suid + ".none")
                if os.path.isfile(miss):
                    os.remove(miss)
        return url
    except Exception:
        return ""


def _v907_fetch_photo_bytes(uid_str):
    suid = "".join(ch for ch in str(uid_str or "") if ch.isdigit())
    if not suid:
        return b""
    cache_file = os.path.join(TG_PHOTO_DIR, suid + ".jpg")
    miss_file = os.path.join(TG_PHOTO_DIR, suid + ".none")
    now = time.time()
    if os.path.isfile(cache_file) and os.path.getsize(cache_file) > 64 and (now - os.path.getmtime(cache_file) < 21600):
        try:
            return Path(cache_file).read_bytes()
        except Exception:
            pass
    if os.path.isfile(miss_file) and (now - os.path.getmtime(miss_file) < 60):
        return b""
    try:
        with LOCK:
            ext = str((PLAYERS.get(suid) or {}).get("photo") or "")
        raw = _v910_download_url(ext)
        if raw:
            Path(cache_file).write_bytes(raw)
            if os.path.isfile(miss_file):
                os.remove(miss_file)
            return raw
    except Exception:
        pass
    try:
        photos = bot.get_user_profile_photos(int(suid), limit=1)
        if photos and photos.total_count > 0 and photos.photos and photos.photos[0]:
            fid = photos.photos[0][-1].file_id
            info = bot.get_file(fid)
            raw = bot.download_file(info.file_path)
            if raw and len(raw) > 64:
                Path(cache_file).write_bytes(raw)
                if os.path.isfile(miss_file):
                    os.remove(miss_file)
                return raw
    except Exception:
        pass
    try:
        Path(miss_file).write_bytes(b"")
    except Exception:
        pass
    return b""


def _v911_sync_tg_color(uid_str):
    suid = ''.join(ch for ch in str(uid_str or '') if ch.isdigit())
    if not suid:
        return None
    with LOCK:
        rec = PLAYERS.get(suid)
        if isinstance(rec, dict) and rec.get('tgColor') is not None:
            return int(rec['tgColor'])
    try:
        ch = bot.get_chat(int(suid))
        cid = getattr(ch, 'accent_color_id', None)
        if cid is None:
            cid = int(suid) % 7
        cid = int(cid) % 7
        with LOCK:
            rec = PLAYERS.get(suid)
            if isinstance(rec, dict):
                rec['tgColor'] = cid
                _fn = (getattr(ch, 'first_name', None) or '').strip()
                _ln = (getattr(ch, 'last_name', None) or '').strip()
                _full_nm = ' '.join(x for x in (_fn, _ln) if x)
                if _full_nm:
                    rec['name'] = _full_nm
                save_players()
        return cid
    except Exception:
        return int(suid) % 7


def _v910_warm_photos():
    time.sleep(4)
    with LOCK:
        ranked = sorted(
            PLAYERS.values(),
            key=lambda p: (int(p.get("best", 0) or 0), int(p.get("stars", 0) or 0)),
            reverse=True,
        )
        ids = [str(p.get("id") or "") for p in ranked if str(p.get("id") or "").isdigit()]
    for suid in ids:
        try:
            _v907_fetch_photo_bytes(suid)
        except Exception:
            pass
        time.sleep(0.15)

# @GHA_REF_GIVEAWAY_V1
import glob as _gw_glob
import json as _gw_json
import os as _gw_os
import threading as _gw_threading
import time as _gw_time
from datetime import datetime as _gw_dt, timezone as _gw_tz, timedelta as _gw_td

_GW_TZ = _gw_tz(_gw_td(hours=3))
_GW_START_TS = int(_gw_dt(2027, 1, 2, 20, 0, 0, tzinfo=_GW_TZ).timestamp())
_GW_END_TS = int(_gw_dt(2027, 1, 11, 20, 0, 0, tzinfo=_GW_TZ).timestamp())
_GW_PATH = "/data/ref_giveaway.json" if _gw_os.path.isdir("/data") else "ref_giveaway.json"
_GW_LOCK = _gw_threading.Lock()
_GW_PRIZE = {
    "title": "Chill Flame #27625",
    "slug": "chillflame-27625",
    "price_stars": 500,
    "lottie_url": "/api/nft_lottie?id=chillflame-27625",
    "webp_url": "/api/nft_img?id=chillflame-27625",
}

def _gw_load():
    if _gw_os.path.exists(_GW_PATH):
        try:
            with open(_GW_PATH, "r", encoding="utf-8") as _f:
                d = _gw_json.load(_f)
            if isinstance(d, dict):
                d.setdefault("known_users", [])
                d.setdefault("invited_by", {})
                d.setdefault("events", [])
                d.setdefault("profiles", {})
                d.setdefault("winner", None)
                return d
        except Exception:
            pass
    return {
        "known_users": [],
        "invited_by": {},
        "events": [],
        "profiles": {},
        "winner": None,
    }

def _gw_save(d):
    tmp = _GW_PATH + ".tmp"
    with open(tmp, "w", encoding="utf-8") as _f:
        _gw_json.dump(d, _f, ensure_ascii=False, indent=2)
    _gw_os.replace(tmp, _GW_PATH)

def _gw_seed_existing_players():
    with _GW_LOCK:
        d = _gw_load()
        known = set(str(x) for x in d.get("known_users", []))
        for base in ("/data", "."):
            if not _gw_os.path.isdir(base):
                continue
            for path in _gw_glob.glob(_gw_os.path.join(base, "*.json")):
                if _gw_os.path.basename(path) == "ref_giveaway.json":
                    continue
                try:
                    with open(path, "r", encoding="utf-8") as _f:
                        blob = _gw_json.load(_f)
                    if isinstance(blob, dict):
                        players = blob.get("players") or blob.get("users") or {}
                        if isinstance(players, dict):
                            for k in players.keys():
                                if str(k).isdigit():
                                    known.add(str(k))
                        elif isinstance(players, list):
                            for item in players:
                                if isinstance(item, dict):
                                    uid = str(item.get("id") or item.get("user_id") or "")
                                    if uid.isdigit():
                                        known.add(uid)
                except Exception:
                    pass
        d["known_users"] = sorted(known)
        _gw_save(d)

try:
    _gw_seed_existing_players()
except Exception:
    pass

def _gw_record_start(user_id, username="", first_name="", ref_raw="", now_ts=None):
    uid = str(user_id or "").strip()
    if not uid:
        return False
    ts = int(now_ts if now_ts is not None else _gw_time.time())
    with _GW_LOCK:
        d = _gw_load()
        d["profiles"][uid] = {
            "id": uid,
            "username": str(username or "").lstrip("@"),
            "name": str(first_name or "").strip() or ("ID " + uid),
        }
        is_brand_new = uid not in d["known_users"]
        if is_brand_new:
            d["known_users"].append(uid)
        ref_clean = str(ref_raw or "").strip()
        for pref in ("ref_", "ref-", "ref", "r_"):
            if ref_clean.lower().startswith(pref):
                ref_clean = ref_clean[len(pref):].strip()
                break
        counted = False
        if (
            is_brand_new
            and ref_clean.isdigit()
            and ref_clean != uid
            and uid not in d["invited_by"]
            and _GW_START_TS <= ts <= _GW_END_TS
        ):
            d["invited_by"][uid] = ref_clean
            d["events"].append({"inviter": ref_clean, "invitee": uid, "ts": ts})
            counted = True
        _gw_save(d)
        return counted

def _gw_leaderboard():
    with _GW_LOCK:
        d = _gw_load()
        counts = {}
        for ev in d.get("events", []):
            ts = int(ev.get("ts") or 0)
            if _GW_START_TS <= ts <= _GW_END_TS:
                inv = str(ev.get("inviter") or "")
                if inv:
                    counts[inv] = counts.get(inv, 0) + 1
        rows = []
        profs = d.get("profiles", {})
        for inv, cnt in counts.items():
            p = profs.get(inv) or {}
            rows.append({
                "user_id": inv,
                "username": p.get("username", ""),
                "name": p.get("name") or ("Игрок " + inv[-4:]),
                "count": cnt,
            })
        rows.sort(key=lambda x: (-x["count"], x["user_id"]))
        return {
            "ok": True,
            "strict_new_only": True,
            "prize": _GW_PRIZE,
            "start_ts": _GW_START_TS,
            "end_ts": _GW_END_TS,
            "now_ts": int(_gw_time.time()),
            "winner": d.get("winner"),
            "leaders": rows[:100],
        }

def _gw_set_winner(query):
    q = str(query or "").strip().lstrip("@").lower()
    board = _gw_leaderboard()
    chosen = None
    for r in board["leaders"]:
        if q and (r["user_id"].lower() == q or r["username"].lower() == q):
            chosen = r
            break
    if not chosen and not q and board["leaders"]:
        chosen = board["leaders"][0]
    if not chosen and q:
        chosen = {
            "user_id": q,
            "username": q if not q.isdigit() else "",
            "name": "@" + q if not q.isdigit() else "ID " + q,
            "count": 0,
        }
    with _GW_LOCK:
        d = _gw_load()
        d["winner"] = chosen
        _gw_save(d)
    return chosen

# @GHA_GW_SEED_FLAT_V2
def _gw_seed_flat_players_dict():
    with _GW_LOCK:
        d = _gw_load()
        known = set(str(x) for x in d.get("known_users", []))
        for _u in list(PLAYERS.keys()):
            if str(_u).isdigit():
                known.add(str(_u))
        if _gw_os.path.exists(PLAYERS_FILE):
            try:
                with open(PLAYERS_FILE, "r", encoding="utf-8") as _pf:
                    raw_p = _gw_json.load(_pf)
                if isinstance(raw_p, dict):
                    for _k in raw_p.keys():
                        if str(_k).isdigit():
                            known.add(str(_k))
            except Exception:
                pass
        d["known_users"] = sorted(known)
        _gw_save(d)

try:
    _gw_seed_flat_players_dict()
except Exception:
    pass

@bot.message_handler(commands=["pick_winner"])
def cmd_pick_winner(message):
    if not message.from_user or message.from_user.id != ADMIN_ID:
        return
    parts = (message.text or "").split(maxsplit=1)
    arg = parts[1].strip() if len(parts) > 1 else ""
    if not arg:
        board = _gw_leaderboard()
        leaders = board.get("leaders") or []
        if not leaders:
            bot.send_message(message.chat.id, "Пока нет засчитанных новых приглашений за 2–11 января.")
            return
        lines = ["Топ пригласивших (только новые игроки, 2–11 января):"]
        for idx, row in enumerate(leaders[:10], 1):
            tag = ("@" + row["username"]) if row.get("username") else ("ID " + str(row["user_id"]))
            lines.append(f"{idx}. {row.get('name', '')} ({tag}) — +{row['count']}")
        lines.append("\nЗакрепить победителя: /pick_winner @username или /pick_winner user_id")
        bot.send_message(message.chat.id, "\n".join(lines))
        return
    chosen = _gw_set_winner(arg)
    tg_push_backup(force=True)
    tag = ("@" + chosen["username"]) if chosen.get("username") else ("ID " + str(chosen["user_id"]))
    bot.send_message(
        message.chat.id,
        f"Победитель розыгрыша закреплён: {chosen.get('name', '')} ({tag}), новых приглашённых: {chosen.get('count', 0)}",
    )

# @GHA_GW_LIVE_PRIZE_V3
_GW_LIVE_PRIZE_CACHE = {"ts": 0.0, "prize": None}

def _gw_resolve_live_prize():
    now = _gw_time.time()
    cached = _GW_LIVE_PRIZE_CACHE.get("prize")
    if cached and now - float(_GW_LIVE_PRIZE_CACHE.get("ts") or 0) < 45.0:
        return cached
    picked = dict(_GW_PRIZE)
    picked["lottie_url"] = "/api/nft_lottie?id=" + str(picked.get("slug") or "chillflame-27625")
    picked["webp_url"] = "/api/nft_img?id=" + str(picked.get("slug") or "chillflame-27625")
    picked["fallback_note"] = "Если лот купят до итогов — автозамена на другой NFT до 600 ⭐ или 500 ⭐."
    try:
        page = _gha_fetch_resale_page("", slug="chillflame", offset="", sort_asc=True)
        items = page.get("items") or []
        for it in items:
            pr = int(it.get("price") or 0)
            sl = str(it.get("id") or "").strip().lower()
            if 0 < pr <= 600 and sl:
                picked = {
                    "title": f"Chill Flame #{it.get('num')}",
                    "slug": sl,
                    "price_stars": pr,
                    "lottie_url": "/api/nft_lottie?id=" + sl,
                    "webp_url": "/api/nft_img?id=" + sl,
                    "bg1": it.get("bg1") or "#2b5876",
                    "bg2": it.get("bg2") or "#14273e",
                    "fallback_note": "Если этот лот купят до 11 января — автоматически подставится другой NFT до 600 ⭐.",
                }
                break
    except Exception:
        pass
    _GW_LIVE_PRIZE_CACHE["ts"] = now
    _GW_LIVE_PRIZE_CACHE["prize"] = picked
    return picked

_gw_prev_lb_v3 = _gw_leaderboard
def _gw_leaderboard():
    res = _gw_prev_lb_v3()
    res["prize"] = _gw_resolve_live_prize()
    return res

# @GHA_GW_HARDEN_JAN2_V4
_GW_START_TS = int(_gw_dt(2027, 1, 2, 20, 0, 0, tzinfo=_GW_TZ).timestamp())
_GW_END_TS = int(_gw_dt(2027, 1, 11, 20, 0, 0, tzinfo=_GW_TZ).timestamp())
_GW_BURST_LIMIT = 30
_GW_BURST_WINDOW = 60

def _gw_record_start(user_id, username="", first_name="", ref_raw="", now_ts=None):
    uid = str(user_id or "").strip()
    if not uid.isdigit():
        return False
    ts = int(now_ts if now_ts is not None else _gw_time.time())
    with _GW_LOCK:
        d = _gw_load()
        known = set(str(x) for x in d.get("known_users", []) if str(x).isdigit())
        for _existing_uid in list(PLAYERS.keys()):
            if str(_existing_uid).isdigit() and str(_existing_uid) != uid:
                known.add(str(_existing_uid))
        d["profiles"][uid] = {
            "id": uid,
            "username": str(username or "").lstrip("@")[:64],
            "name": (str(first_name or "").strip() or ("ID " + uid))[:64],
        }
        already_invitee = uid in d["invited_by"] or any(
            str(ev.get("invitee") or "") == uid for ev in d.get("events", [])
        )
        is_brand_new = (uid not in known) and (not already_invitee)
        known.add(uid)
        d["known_users"] = sorted(known)

        ref_clean = str(ref_raw or "").strip()
        for pref in ("ref_", "ref-", "ref", "r_"):
            if ref_clean.lower().startswith(pref):
                ref_clean = ref_clean[len(pref):].strip()
                break

        counted = False
        if (
            is_brand_new
            and ref_clean.isdigit()
            and ref_clean != uid
            and _GW_START_TS <= ts <= _GW_END_TS
        ):
            recent_for_inv = sum(
                1
                for ev in d.get("events", [])
                if str(ev.get("inviter") or "") == ref_clean
                and (ts - int(ev.get("ts") or 0)) <= _GW_BURST_WINDOW
            )
            if recent_for_inv < _GW_BURST_LIMIT:
                d["invited_by"][uid] = ref_clean
                d["events"].append({
                    "inviter": ref_clean,
                    "invitee": uid,
                    "ts": ts,
                })
                counted = True
        _gw_save(d)
        return counted

_gw_prev_lb_v4 = _gw_leaderboard
def _gw_leaderboard():
    res = _gw_prev_lb_v4()
    res["start_ts"] = _GW_START_TS
    res["end_ts"] = _GW_END_TS
    leaders = res.get("leaders") or []
    res["total_counted"] = sum(int(r.get("count") or 0) for r in leaders)
    return res

# @GHA_GW_LIVE_PRIZE_V5
_GW_LIVE_V5 = {"ts": 0.0, "prize": None}

def _gw_resolve_live_prize():
    now = _gw_time.time()
    cached = _GW_LIVE_V5.get("prize")
    if cached and (now - float(_GW_LIVE_V5.get("ts") or 0)) < 5.0:
        return cached
    picked = None
    for q_slug in ("chillflame", "candycane", "bigyear"):
        try:
            page = _gha_fetch_resale_page("", slug=q_slug, offset="", sort_asc=True)
            items = (page or {}).get("items") or []
            for it in items:
                pr = int(it.get("price") or 0)
                sl = str(it.get("id") or "").strip().lower()
                if 0 < pr <= 600 and sl and sl != "chillflame-27625":
                    raw_name = str(it.get("name") or sl.split("-")[0].title()).strip()
                    num = str(it.get("num") or sl.split("-")[-1])
                    picked = {
                        "title": f"{raw_name} #{num}",
                        "slug": sl,
                        "price_stars": pr,
                        "lottie_url": "/api/nft_lottie?id=" + sl,
                        "webp_url": "/api/nft_img?id=" + sl,
                        "bg1": it.get("bg1") or "#2b5876",
                        "bg2": it.get("bg2") or "#14273e",
                        "fallback_note": "Обновляется в реальном времени — при покупке лота сразу ставится следующий доступный NFT до 600.",
                    }
                    break
            if picked:
                break
        except Exception:
            pass
    if not picked and cached:
        picked = cached
    if not picked:
        picked = {
            "title": "NFT до 600",
            "slug": "",
            "price_stars": 500,
            "lottie_url": "",
            "webp_url": "",
            "bg1": "#2b5876",
            "bg2": "#14273e",
            "fallback_note": "Подбираем актуальный свободный NFT до 600 на маркете Telegram…",
        }
    _GW_LIVE_V5["ts"] = now
    _GW_LIVE_V5["prize"] = picked
    return picked

_gw_prev_lb_v5 = _gw_leaderboard
def _gw_leaderboard():
    res = _gw_prev_lb_v5()
    res["prize"] = _gw_resolve_live_prize()
    return res

# @GHA_GW_LIVE_PRIZE_V6
_GW_LIVE_V6 = {"ts": 0.0, "prize": None}
_GW_V6_COLLECTIONS = ("candycane", "bigyear", "jinglebells", "xmasstocking", "santahat")
_GW_V6_MAX_STARS = 800

def _gw_resolve_live_prize():
    now = _gw_time.time()
    cached = _GW_LIVE_V6.get("prize")
    if cached and (now - float(_GW_LIVE_V6.get("ts") or 0)) < 5.0:
        return cached
    picked = None
    for col_slug in _GW_V6_COLLECTIONS:
        try:
            page = _gha_fetch_resale_page("", slug=col_slug, offset="", sort_asc=True)
            items = (page or {}).get("items") or []
            for it in items:
                pr = int(it.get("price") or 0)
                sl = str(it.get("id") or "").strip().lower()
                if 0 < pr <= _GW_V6_MAX_STARS and sl and not sl.startswith("chillflame-"):
                    raw_name = str(it.get("name") or col_slug.title()).strip()
                    num = str(it.get("num") or sl.rsplit("-", 1)[-1])
                    picked = {
                        "title": f"{raw_name} #{num}",
                        "slug": sl,
                        "collection": col_slug,
                        "price_stars": pr,
                        "lottie_url": "/api/nft_lottie?id=" + sl,
                        "webp_url": "/api/nft_img?id=" + sl,
                        "bg1": it.get("bg1") or "#1e3a5f",
                        "bg2": it.get("bg2") or "#0f172a",
                        "fallback_note": "Реальный лот за звёзды (до 800). Если купят в Telegram — автозамена за 5 сек.",
                    }
                    break
            if picked:
                break
        except Exception:
            pass
    if not picked:
        picked = {
            "title": "Подбор NFT до 800",
            "slug": "",
            "collection": "",
            "price_stars": 0,
            "lottie_url": "",
            "webp_url": "",
            "bg1": "#1e3a5f",
            "bg2": "#0f172a",
            "fallback_note": "Ищем свободный коллекционный подарок за звёзды до 800 в Telegram…",
        }
    _GW_LIVE_V6["ts"] = now
    _GW_LIVE_V6["prize"] = picked
    return picked

_gw_prev_lb_v6 = _gw_leaderboard
def _gw_leaderboard():
    res = _gw_prev_lb_v6()
    res["prize"] = _gw_resolve_live_prize()
    res["max_prize_stars"] = _GW_V6_MAX_STARS
    return res

# @GHA_GW_LIVE_PRIZE_V7
_GW_LIVE_V7 = {"ts": 0.0, "prize": None}
_GW_V7_MAX_STARS = 800
_GW_V7_FALLBACK_COLS = (
    ("candycane", "Candy Cane"),
    ("bigyear", "Big Year"),
    ("jinglebells", "Jingle Bells"),
    ("xmasstocking", "Xmas Stocking"),
    ("santahat", "Santa Hat"),
    ("lolpop", "Lol Pop"),
    ("homemade", "Homemade Cake"),
    ("spicedwine", "Spiced Wine"),
)

def _gw_scan_live_resale_ids():
    loop, client = _gha_ensure_mtproto()
    if not (loop and client):
        return []
    from telethon import functions
    async def _get_ids():
        res = await client(functions.payments.GetStarGiftsRequest(hash=0))
        out = []
        for g in (getattr(res, "gifts", None) or []):
            if bool(getattr(g, "can_upgrade", False)) or int(getattr(g, "availability_resale", 0) or 0) > 0:
                gid = int(getattr(g, "id", 0) or 0)
                title = str(getattr(g, "title", "") or "").strip()
                if gid > 0:
                    out.append((gid, title))
        return out
    try:
        fut = _gha_aio.run_coroutine_threadsafe(_get_ids(), loop)
        return fut.result(timeout=7.0) or []
    except Exception:
        return []

def _gw_resolve_live_prize():
    now = _gw_time.time()
    cached = _GW_LIVE_V7.get("prize")
    if cached and cached.get("slug") and (now - float(_GW_LIVE_V7.get("ts") or 0)) < 5.0:
        return cached
    picked = None
    live_cols = _gw_scan_live_resale_ids()
    for gid, title in live_cols[:18]:
        col_slug = "".join(ch for ch in title.lower() if ch.isalnum())
        if col_slug == "chillflame":
            continue
        try:
            page = _gha_fetch_resale_page(str(gid), slug=col_slug, offset="", sort_asc=True)
            for it in ((page or {}).get("items") or []):
                pr = int(it.get("price") or 0)
                sl = str(it.get("id") or "").strip().lower()
                if 0 < pr <= _GW_V7_MAX_STARS and sl and not sl.startswith("chillflame-"):
                    num = str(it.get("num") or sl.rsplit("-", 1)[-1])
                    show_name = title or str(it.get("slug") or col_slug).title()
                    picked = {
                        "title": f"{show_name} #{num}",
                        "slug": sl,
                        "collection": str(it.get("slug") or col_slug),
                        "price_stars": pr,
                        "lottie_url": "/api/nft_lottie?id=" + sl,
                        "webp_url": "/api/nft_img?id=" + sl,
                        "bg1": it.get("bg1") or "#1e3a5f",
                        "bg2": it.get("bg2") or "#0f172a",
                        "fallback_note": "Живой лот за звёзды из Telegram (до 800). При покупке — автозамена за 5 сек.",
                    }
                    break
            if picked:
                break
        except Exception:
            continue
    if not picked:
        for col_slug, col_title in _GW_V7_FALLBACK_COLS:
            try:
                page = _gha_fetch_resale_page("", slug=col_slug, offset="", sort_asc=True)
                for it in ((page or {}).get("items") or []):
                    pr = int(it.get("price") or 0)
                    sl = str(it.get("id") or "").strip().lower()
                    if 0 < pr <= _GW_V7_MAX_STARS and sl and not sl.startswith("chillflame-"):
                        num = str(it.get("num") or sl.rsplit("-", 1)[-1])
                        picked = {
                            "title": f"{col_title} #{num}",
                            "slug": sl,
                            "collection": col_slug,
                            "price_stars": pr,
                            "lottie_url": "/api/nft_lottie?id=" + sl,
                            "webp_url": "/api/nft_img?id=" + sl,
                            "bg1": it.get("bg1") or "#1e3a5f",
                            "bg2": it.get("bg2") or "#0f172a",
                            "fallback_note": "Живой лот за звёзды из Telegram (до 800). При покупке — автозамена за 5 сек.",
                        }
                        break
                if picked:
                    break
            except Exception:
                continue
    if not picked and cached and cached.get("slug"):
        picked = cached
    if not picked:
        picked = {
            "title": "NFT до 800",
            "slug": "",
            "collection": "",
            "price_stars": 800,
            "lottie_url": "",
            "webp_url": "",
            "bg1": "#1e3a5f",
            "bg2": "#0f172a",
            "fallback_note": "Обновляем актуальный лот за звёзды до 800 в Telegram…",
        }
    _GW_LIVE_V7["ts"] = now
    _GW_LIVE_V7["prize"] = picked
    return picked

_gw_prev_lb_v7 = _gw_leaderboard
def _gw_leaderboard():
    res = _gw_prev_lb_v7()
    res["prize"] = _gw_resolve_live_prize()
    res["max_prize_stars"] = _GW_V7_MAX_STARS
    return res

# @GHA_GW_LIVE_PRIZE_V8
_GW_LIVE_V8 = {"ts": 0.0, "prize": None}
_GW_V8_MAX_STARS = 800
_GW_V8_VERIFIED_POOL = (
    {
        "title": "Stellar Rocket #10726",
        "slug": "stellarrocket-10726",
        "collection": "stellarrocket",
        "price_stars": 450,
        "bg1": "#1f4e78",
        "bg2": "#0d2238",
    },
    {
        "title": "Stellar Rocket #117000",
        "slug": "stellarrocket-117000",
        "collection": "stellarrocket",
        "price_stars": 480,
        "bg1": "#1b5e5a",
        "bg2": "#0c2b2c",
    },
    {
        "title": "Stellar Rocket #68951",
        "slug": "stellarrocket-68951",
        "collection": "stellarrocket",
        "price_stars": 520,
        "bg1": "#5c2038",
        "bg2": "#240c18",
    },
)

def _gw_v8_live_collections():
    loop, client = _gha_ensure_mtproto()
    if not (loop and client):
        return []
    from telethon import functions
    async def _fetch():
        res = await client(functions.payments.GetStarGiftsRequest(hash=0))
        rows = []
        for g in (getattr(res, "gifts", None) or []):
            resale_cnt = int(getattr(g, "availability_resale", 0) or 0)
            can_upg = bool(getattr(g, "can_upgrade", False))
            if resale_cnt <= 0 and not can_upg:
                continue
            gid = int(getattr(g, "id", 0) or 0)
            title = str(getattr(g, "title", "") or "").strip()
            col = "".join(ch for ch in title.lower() if ch.isalnum())
            if gid > 0 and col != "chillflame":
                rows.append((resale_cnt, gid, title or col.title(), col))
        rows.sort(key=lambda x: -x[0])
        return rows
    try:
        fut = _gha_aio.run_coroutine_threadsafe(_fetch(), loop)
        return fut.result(timeout=6.0) or []
    except Exception:
        return []

def _gw_resolve_live_prize():
    now = _gw_time.time()
    cached = _GW_LIVE_V8.get("prize")
    if cached and cached.get("slug") and (now - float(_GW_LIVE_V8.get("ts") or 0)) < 15.0:
        return cached
    picked = None
    cols = _gw_v8_live_collections()
    for _cnt, gid, title, col_slug in cols[:12]:
        try:
            page = _gha_fetch_resale_page(str(gid), slug=col_slug, offset="", sort_asc=True)
            for it in ((page or {}).get("items") or []):
                pr = int(it.get("price") or 0)
                sl = str(it.get("id") or "").strip().lower()
                if 0 < pr <= _GW_V8_MAX_STARS and sl and not sl.startswith("chillflame-"):
                    num = str(it.get("num") or sl.rsplit("-", 1)[-1])
                    picked = {
                        "title": f"{title} #{num}",
                        "slug": sl,
                        "collection": str(it.get("slug") or col_slug),
                        "price_stars": pr,
                        "lottie_url": "/api/nft_lottie?id=" + sl,
                        "webp_url": "/api/nft_img?id=" + sl,
                        "bg1": it.get("bg1") or "#1f4e78",
                        "bg2": it.get("bg2") or "#0d2238",
                        "source": "mtproto_live",
                        "fallback_note": "Живой лот за звёзды из Telegram (до 800). При покупке — автозамена.",
                    }
                    break
            if picked:
                break
        except Exception:
            continue
    if not picked:
        base = dict(_GW_V8_VERIFIED_POOL[int(now // 300) % len(_GW_V8_VERIFIED_POOL)])
        sl = base["slug"]
        base["lottie_url"] = "/api/nft_lottie?id=" + sl
        base["webp_url"] = "/api/nft_img?id=" + sl
        base["source"] = "verified_fallback"
        base["fallback_note"] = "Приз до 800 звёзд. Если лот купят до 11 января — замена на свободный NFT до 800."
        picked = base
    _GW_LIVE_V8["ts"] = now
    _GW_LIVE_V8["prize"] = picked
    return picked

_gw_prev_lb_v8 = _gw_leaderboard
def _gw_leaderboard():
    res = _gw_prev_lb_v8()
    res["prize"] = _gw_resolve_live_prize()
    res["max_prize_stars"] = _GW_V8_MAX_STARS
    return res

# @GHA_GW_LIVE_PRIZE_V9
_GW_LIVE_V9 = {"ts": 0.0, "prize": None}
_GW_V9_MAX_STARS = 800
_GW_V9_CATALOG = {"ts": 0.0, "cols": []}

def _gw_v9_catalog_collections():
    now = _gw_time.time()
    if _GW_V9_CATALOG["cols"] and (now - _GW_V9_CATALOG["ts"]) < 600.0:
        return _GW_V9_CATALOG["cols"]
    cols = []
    seen = set()
    try:
        url = "https://" + "cdn.jsdelivr.net" + "/gh/ssamy2/TG_Photos@main/Gifts_Details.json"
        req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"})
        with urllib.request.urlopen(req, timeout=6) as resp:
            jj = _gw_json.loads(resp.read().decode("utf-8"))
        upg = list((jj or {}).get("upgraded") or [])
        upg.sort(key=lambda x: int(x.get("floor_price") or x.get("price") or 999999))
        for it in upg:
            gid = str(it.get("regular_id") or it.get("id") or "").strip()
            full_name = str(it.get("full_name") or it.get("short_name") or "").strip()
            slug = "".join(
                ch for ch in str(it.get("short_name") or full_name).lower() if ch.isalnum()
            )
            if not gid.isdigit() or not slug or gid in seen:
                continue
            seen.add(gid)
            cols.append((gid, slug, full_name or slug))
    except Exception as exc:
        print("gw v9 catalog load error:", exc)
    if cols:
        _GW_V9_CATALOG["ts"] = now
        _GW_V9_CATALOG["cols"] = cols
    return _GW_V9_CATALOG["cols"]

def _gw_invalidate_prize_cache():
    _GW_LIVE_V9["ts"] = 0.0
    _GW_LIVE_V9["prize"] = None
    try:
        _GHA_NFT_LIST_CACHE.clear()
    except Exception:
        pass

def _gw_resolve_live_prize():
    now = _gw_time.time()
    cached = _GW_LIVE_V9.get("prize")
    if cached and cached.get("slug") and (now - float(_GW_LIVE_V9.get("ts") or 0)) < 5.0:
        return cached
    picked = None
    cols = _gw_v9_catalog_collections()
    for gid, slug, full_name in cols[:40]:
        try:
            page = _gha_fetch_resale_page(gid, slug=slug, offset="", sort_asc=True)
            items = (page or {}).get("items") or []
            for it in items:
                pr = int(it.get("price") or 0)
                lot_id = str(it.get("id") or "").strip().lower()
                if 0 < pr <= _GW_V9_MAX_STARS and lot_id:
                    num = str(it.get("num") or lot_id.rsplit("-", 1)[-1])
                    picked = {
                        "title": f"{full_name} #{num}",
                        "slug": lot_id,
                        "gift_id": gid,
                        "collection": slug,
                        "price_stars": pr,
                        "lottie_url": "/api/nft_lottie?id=" + lot_id,
                        "webp_url": "/api/nft_img?id=" + lot_id,
                        "bg1": it.get("bg1") or "#1e3a5f",
                        "bg2": it.get("bg2") or "#0f172a",
                        "source": "catalog_live",
                        "fallback_note": "Реальный лот из каталога «Подарки» (до 800). При покупке сразу заменяется на другой.",
                    }
                    break
            if picked:
                break
        except Exception:
            continue
    if not picked:
        picked = {
            "title": "Нет свободного лота до 800",
            "slug": "",
            "gift_id": "",
            "collection": "",
            "price_stars": 0,
            "lottie_url": "",
            "webp_url": "",
            "bg1": "#1e3a5f",
            "bg2": "#0f172a",
            "source": "empty",
            "fallback_note": "Ждём свободный лот за звёзды до 800 в каталоге «Подарки».",
        }
    _GW_LIVE_V9["ts"] = now
    _GW_LIVE_V9["prize"] = picked
    return picked

_gw_prev_lb_v9 = _gw_leaderboard
def _gw_leaderboard():
    res = _gw_prev_lb_v9()
    res["prize"] = _gw_resolve_live_prize()
    res["max_prize_stars"] = _GW_V9_MAX_STARS
    return res

# @GHA_GW_LIVE_PRIZE_V10
_GW_LIVE_V10 = {"ts": 0.0, "prize": None}
_GW_V10_MAX_STARS = 800
_GW_V10_LOCK = _gw_threading.Lock()

def _gw_v10_pick_from_cache():
    best = None
    try:
        for _ck, entry in list(_GHA_NFT_LIST_CACHE.items()):
            payload = (entry or {}).get("payload") or {}
            for it in (payload.get("items") or []):
                pr = int(it.get("price") or 0)
                lot_id = str(it.get("id") or "").strip().lower()
                if 0 < pr <= _GW_V10_MAX_STARS and lot_id:
                    if best is None or pr < int(best["price_stars"]):
                        col_slug = str(it.get("slug") or lot_id.rsplit("-", 1)[0])
                        num = str(it.get("num") or lot_id.rsplit("-", 1)[-1])
                        title = col_slug.title()
                        for _gid, _sl, _fn in _gw_v9_catalog_collections():
                            if _sl == col_slug:
                                title = _fn
                                break
                        best = {
                            "title": f"{title} #{num}",
                            "slug": lot_id,
                            "collection": col_slug,
                            "price_stars": pr,
                            "lottie_url": "/api/nft_lottie?id=" + lot_id,
                            "webp_url": "/api/nft_img?id=" + lot_id,
                            "bg1": it.get("bg1") or "#1e3a5f",
                            "bg2": it.get("bg2") or "#0f172a",
                            "source": "catalog_cache",
                            "fallback_note": "Реальный лот из каталога «Подарки» (до 800). При покупке сразу заменяется на другой.",
                        }
    except Exception:
        pass
    return best

def _gw_resolve_live_prize():
    now = _gw_time.time()
    with _GW_V10_LOCK:
        cached = _GW_LIVE_V10.get("prize")
        if cached and cached.get("slug") and (now - float(_GW_LIVE_V10.get("ts") or 0)) < 6.0:
            return cached

    from_mem = _gw_v10_pick_from_cache()
    if from_mem:
        with _GW_V10_LOCK:
            _GW_LIVE_V10["ts"] = now
            _GW_LIVE_V10["prize"] = from_mem
        return from_mem

    cols = list(_gw_v9_catalog_collections() or [])
    priority = (
        "candycane", "bigyear", "jinglebells", "xmasstocking",
        "santahat", "lolpop", "homemadecake", "spicedwine",
        "gingercookie", "lunarSnake", "lunarsnake", "deskcalendar",
        "bdaycandle", "hexpot", "evileye", "hypnolollipop",
    )
    cols.sort(key=lambda c: (0 if c[1] in priority else 1, priority.index(c[1]) if c[1] in priority else 999))

    picked = None
    def _probe(row):
        gid, slug, full_name = row
        try:
            page = _gha_fetch_resale_page(gid, slug=slug, offset="", sort_asc=True)
            for it in ((page or {}).get("items") or []):
                pr = int(it.get("price") or 0)
                lot_id = str(it.get("id") or "").strip().lower()
                if 0 < pr <= _GW_V10_MAX_STARS and lot_id:
                    num = str(it.get("num") or lot_id.rsplit("-", 1)[-1])
                    return {
                        "title": f"{full_name} #{num}",
                        "slug": lot_id,
                        "gift_id": gid,
                        "collection": slug,
                        "price_stars": pr,
                        "lottie_url": "/api/nft_lottie?id=" + lot_id,
                        "webp_url": "/api/nft_img?id=" + lot_id,
                        "bg1": it.get("bg1") or "#1e3a5f",
                        "bg2": it.get("bg2") or "#0f172a",
                        "source": "catalog_live",
                        "fallback_note": "Реальный лот из каталога «Подарки» (до 800). При покупке сразу заменяется на другой.",
                    }
        except Exception:
            return None
        return None

    pool = ThreadPoolExecutor(max_workers=6)
    try:
        futs = [pool.submit(_probe, r) for r in cols[:18]]
        for fut in as_completed(futs, timeout=3.5):
            got = fut.result()
            if got:
                picked = got
                break
    except Exception:
        pass
    finally:
        pool.shutdown(wait=False, cancel_futures=True)

    with _GW_V10_LOCK:
        if not picked and _GW_LIVE_V10.get("prize") and _GW_LIVE_V10["prize"].get("slug"):
            picked = _GW_LIVE_V10["prize"]
        if not picked:
            picked = {
                "title": "Нет свободного лота до 800",
                "slug": "",
                "gift_id": "",
                "collection": "",
                "price_stars": 0,
                "lottie_url": "",
                "webp_url": "",
                "bg1": "#1e3a5f",
                "bg2": "#0f172a",
                "source": "empty",
                "fallback_note": "Обновляем каталог «Подарки» — как только появится лот до 800, он отобразится здесь.",
            }
        _GW_LIVE_V10["ts"] = now
        _GW_LIVE_V10["prize"] = picked
        return picked

def _gw_invalidate_prize_cache():
    with _GW_V10_LOCK:
        _GW_LIVE_V10["ts"] = 0.0
        _GW_LIVE_V10["prize"] = None
    try:
        _GHA_NFT_LIST_CACHE.clear()
    except Exception:
        pass

_gw_prev_lb_v10 = _gw_leaderboard
def _gw_leaderboard():
    res = _gw_prev_lb_v10()
    res["prize"] = _gw_resolve_live_prize()
    res["max_prize_stars"] = _GW_V10_MAX_STARS
    return res

# @GHA_MARKET_V12
_MKT_V12_CACHE = {"ts": 0.0, "items": [], "facets": {}}
_MKT_V12_LOCK = _gw_threading.Lock()

def _mkt_v12_collect(force=False):
    now = _gw_time.time()
    with _MKT_V12_LOCK:
        if not force and _MKT_V12_CACHE["items"] and (now - _MKT_V12_CACHE["ts"]) < 15.0:
            return _MKT_V12_CACHE["items"], _MKT_V12_CACHE["facets"]
    cols = list(_gw_v9_catalog_collections() or [])[:24]
    items = []
    def _load_col(row):
        gid, slug, full_name = row
        try:
            pg = _gha_fetch_resale_page(gid, slug=slug, offset="", sort_asc=True)
            out = []
            for it in ((pg or {}).get("items") or []):
                pr = int(it.get("price") or 0)
                if pr <= 0:
                    continue
                rec = dict(it)
                rec["collection"] = slug
                rec["collectionTitle"] = full_name
                rec["gift_id"] = gid
                out.append(rec)
            return out
        except Exception:
            return []
    pool = ThreadPoolExecutor(max_workers=6)
    try:
        for chunk in pool.map(_load_col, cols, timeout=6.0):
            items.extend(chunk)
    except Exception:
        pass
    finally:
        pool.shutdown(wait=False, cancel_futures=True)

    col_cnt, bg_cnt, pat_cnt = {}, {}, {}
    for it in items:
        ct = str(it.get("collectionTitle") or it.get("slug") or "")
        if ct:
            col_cnt[ct] = col_cnt.get(ct, 0) + 1
        bg = str(it.get("backdrop") or "").strip()
        if bg:
            bg_cnt[bg] = bg_cnt.get(bg, 0) + 1
        pt = str(it.get("symbol") or "").strip()
        if pt:
            pat_cnt[pt] = pat_cnt.get(pt, 0) + 1
    facets = {
        "collections": sorted(col_cnt.items(), key=lambda x: -x[1]),
        "backdrops": sorted(bg_cnt.items(), key=lambda x: -x[1]),
        "patterns": sorted(pat_cnt.items(), key=lambda x: -x[1]),
    }
    if items:
        with _MKT_V12_LOCK:
            _MKT_V12_CACHE["ts"] = now
            _MKT_V12_CACHE["items"] = items
            _MKT_V12_CACHE["facets"] = facets
    return items, facets

def _mkt_v12_query(data):
    items, facets = _mkt_v12_collect(force=bool(data.get("force")))
    q = str(data.get("q") or "").strip().lower()
    col_f = str(data.get("collection") or "").strip().lower()
    bg_f = str(data.get("backdrop") or "").strip().lower()
    pat_f = str(data.get("pattern") or "").strip().lower()
    sort_by = str(data.get("sort") or "price").strip().lower()
    out = []
    for it in items:
        pr = int(it.get("price") or 0)
        if pr <= 0:
            continue
        if col_f and col_f not in (
            str(it.get("collection") or "").lower(),
            str(it.get("collectionTitle") or "").lower(),
        ):
            continue
        if bg_f and str(it.get("backdrop") or "").lower() != bg_f:
            continue
        if pat_f and str(it.get("symbol") or "").lower() != pat_f:
            continue
        if q:
            hay = f"{it.get('collectionTitle','')} {it.get('id','')} #{it.get('num','')} {it.get('model','')} {it.get('backdrop','')} {it.get('symbol','')}".lower()
            if q not in hay:
                continue
        out.append(it)
    if sort_by == "num":
        out.sort(key=lambda x: int(x.get("num") or 0))
    elif sort_by == "date":
        out.sort(key=lambda x: -int(x.get("num") or 0))
    else:
        out.sort(key=lambda x: int(x.get("price") or 0))
    return {
        "ok": True,
        "starsOnly": True,
        "total": len(out),
        "items": out[:120],
        "facets": facets,
    }

# @GHA_PHOTO_BROADCAST_V1
@bot.message_handler(content_types=["photo"])
def cmd_admin_photo_broadcast(message):
    if not message.from_user or message.from_user.id != ADMIN_ID:
        return
    if not message.photo:
        return
    file_id = message.photo[-1].file_id
    caption = (message.caption or "").strip()
    if caption.lower().startswith("/broadcast_photo"):
        caption = caption[len("/broadcast_photo"):].strip()
    sent = 0
    failed = 0
    for raw_uid in list(PLAYERS.keys()):
        if not str(raw_uid).isdigit():
            continue
        try:
            bot.send_photo(int(raw_uid), file_id, caption=caption[:1024] if caption else None)
            sent += 1
            _gw_time.sleep(0.04)
        except Exception:
            failed += 1
    bot.send_message(message.chat.id, f"Рассылка с фото завершена: доставлено {sent}, ошибок {failed}.")

# @GHA_RESET_RECORDS_V1
_RECORDS_RESET_FILE = "/data/records_reset_epoch.txt"

def _get_records_reset_epoch():
    try:
        with open(_RECORDS_RESET_FILE, "r", encoding="utf-8") as _rf:
            return int((_rf.read() or "0").strip() or "0")
    except Exception:
        return 0

def _set_records_reset_epoch(val):
    try:
        _gw_os.makedirs(_gw_os.path.dirname(_RECORDS_RESET_FILE), exist_ok=True)
        with open(_RECORDS_RESET_FILE, "w", encoding="utf-8") as _rf:
            _rf.write(str(int(val)))
    except Exception:
        pass

@bot.message_handler(commands=["reset_records"])
def cmd_reset_records(message):
    if not message.from_user or message.from_user.id != ADMIN_ID:
        return
    epoch = int(_gw_time.time())
    _set_records_reset_epoch(epoch)
    count = 0
    for _uid, _pdata in list(PLAYERS.items()):
        if isinstance(_pdata, dict):
            _pdata["best"] = 0
            _pdata["reset_epoch"] = epoch
    for _ak in (str(ADMIN_ID), ADMIN_ID):
        if _ak in PLAYERS and isinstance(PLAYERS[_ak], dict):
            PLAYERS[_ak]["best"] = 0
            PLAYERS[_ak]["reset_epoch"] = epoch
            _pdata["reset_epoch"] = epoch
            count += 1
    try:
        save_all()
    except Exception:
        pass
    try:
        tg_push_backup(force=True)
    except Exception:
        pass
    bot.send_message(
        message.chat.id,
        f"Рекорды Раннера сброшены в 0 у {count} игроков (метка {epoch}). Новые рекорды будут записываться сразу.",
    )

# @GHA_GW_LIVE_PRIZE_V11
_GW_LIVE_V11 = {"ts": 0.0, "prize": None}
_GW_V11_LOCK = _gw_threading.Lock()
_GW_V11_MAX_STARS = 800
_GW_SOLD_SLUGS = set()

def _gw_invalidate_prize_cache(sold_slug=""):
    sl = str(sold_slug or "").strip().lower()
    with _GW_V11_LOCK:
        if sl:
            _GW_SOLD_SLUGS.add(sl)
        _GW_LIVE_V11["ts"] = 0.0
        _GW_LIVE_V11["prize"] = None
    try:
        _GHA_NFT_LIST_CACHE.clear()
    except Exception:
        pass

def _gw_v11_fetch_fresh_col(gid, slug, full_name):
    try:
        _GHA_NFT_LIST_CACHE.pop((str(gid), str(slug), "", True), None)
        _GHA_NFT_LIST_CACHE.pop(f"{gid}:{slug}::1", None)
    except Exception:
        pass
    try:
        page = _gha_fetch_resale_page(str(gid), slug=str(slug), offset="", sort_asc=True)
        items = (page or {}).get("items") or []
        valid = []
        for it in items:
            pr = int(it.get("price") or 0)
            lot_id = str(it.get("id") or "").strip().lower()
            if 0 < pr <= _GW_V11_MAX_STARS and lot_id and lot_id not in _GW_SOLD_SLUGS:
                num = str(it.get("num") or lot_id.rsplit("-", 1)[-1])
                valid.append({
                    "title": f"{full_name} #{num}",
                    "slug": lot_id,
                    "gift_id": str(gid),
                    "collection": str(slug),
                    "price_stars": pr,
                    "lottie_url": "/api/nft_lottie?id=" + lot_id,
                    "webp_url": "/api/nft_img?id=" + lot_id,
                    "bg1": it.get("bg1") or "#1e3a5f",
                    "bg2": it.get("bg2") or "#0f172a",
                    "source": "telegram_live_verified",
                    "fallback_note": "Проверено в Telegram: лот в продаже за звёзды (до 800). При покупке меняется автоматически.",
                })
        return valid
    except Exception:
        return []

def _gw_resolve_live_prize():
    now = _gw_time.time()
    with _GW_V11_LOCK:
        cached = _GW_LIVE_V11.get("prize")
        if cached and cached.get("slug") and (now - float(_GW_LIVE_V11.get("ts") or 0)) < 8.0:
            return cached

    cols = list(_gw_v9_catalog_collections() or [])
    priority = (
        "candycane", "bigyear", "jinglebells", "xmasstocking",
        "santahat", "lolpop", "homemadecake", "spicedwine",
        "gingercookie", "lunarsnake", "deskcalendar",
        "bdaycandle", "hexpot", "evileye", "hypnolollipop",
    )
    cols.sort(key=lambda c: (0 if c[1] in priority else 1, priority.index(c[1]) if c[1] in priority else 999))

    if cached and cached.get("slug") and cached.get("gift_id") and cached.get("collection"):
        still_live = _gw_v11_fetch_fresh_col(
            cached["gift_id"], cached["collection"], cached["title"].rsplit(" #", 1)[0]
        )
        cur_slug = cached["slug"]
        match = next((x for x in still_live if x["slug"] == cur_slug), None)
        if match:
            with _GW_V11_LOCK:
                _GW_LIVE_V11["ts"] = now
                _GW_LIVE_V11["prize"] = match
            return match
        with _GW_V11_LOCK:
            _GW_SOLD_SLUGS.add(cur_slug)
        if still_live:
            nxt = still_live[0]
            with _GW_V11_LOCK:
                _GW_LIVE_V11["ts"] = now
                _GW_LIVE_V11["prize"] = nxt
            return nxt

    picked = None
    pool = ThreadPoolExecutor(max_workers=6)
    try:
        futs = [pool.submit(_gw_v11_fetch_fresh_col, gid, slug, fn) for gid, slug, fn in cols[:20]]
        for fut in as_completed(futs, timeout=4.5):
            lst = fut.result() or []
            if lst:
                picked = lst[0]
                break
    except Exception:
        pass
    finally:
        pool.shutdown(wait=False, cancel_futures=True)

    if not picked:
        picked = {
            "title": "Нет свободного лота до 800",
            "slug": "",
            "gift_id": "",
            "collection": "",
            "price_stars": 0,
            "lottie_url": "",
            "webp_url": "",
            "bg1": "#1e3a5f",
            "bg2": "#0f172a",
            "source": "empty",
            "fallback_note": "Сейчас в Telegram нет свободного лота за звёзды до 800 — проверяем каждые 8 сек.",
        }
    with _GW_V11_LOCK:
        _GW_LIVE_V11["ts"] = now
        _GW_LIVE_V11["prize"] = picked
    return picked

_gw_prev_lb_v11 = _gw_leaderboard
def _gw_leaderboard():
    res = _gw_prev_lb_v11()
    res["prize"] = _gw_resolve_live_prize()
    res["max_prize_stars"] = _GW_V11_MAX_STARS
    return res

# @GHA_FORCE_ZERO_V17
_V17_RESET_TAG = "20270102_2042"
_V17_DONE_FILE = "/data/reset_done_20270102_2042.flag"

def _v17_apply_once():
    try:
        if _gw_os.path.exists(_V17_DONE_FILE):
            return
        for _k, _v in list(PLAYERS.items()):
            if isinstance(_v, dict):
                _v["best"] = 0
        _gw_os.makedirs(_gw_os.path.dirname(_V17_DONE_FILE), exist_ok=True)
        with open(_V17_DONE_FILE, "w", encoding="utf-8") as _f:
            _f.write(_V17_RESET_TAG)
        try:
            save_all()
        except Exception:
            pass
        try:
            tg_push_backup(force=True)
        except Exception:
            pass
    except Exception:
        pass

if __name__ == "__main__":
    _v17_apply_once()
    print("BOOT: main entered", flush=True)
    for _sig in (signal.SIGTERM, signal.SIGINT):
        try:
            signal.signal(_sig, _handle_sigterm)
        except Exception:
            pass
    threading.Thread(target=run_api, daemon=True).start()
    threading.Thread(target=_players_flush_loop, daemon=True).start()
    def _boot_bg():
        try:
            load_all()
            _load_all_users()
            feed_load()
            tw_load_state()
            init_activity_db()
            ensure_season()
        except Exception as _be:
            print("boot_bg error:", _be, flush=True)
        if not PLAYERS:
            threading.Thread(target=tg_restore_backup, daemon=True).start()
        threading.Thread(target=_v840_retention_loop, daemon=True).start()
        threading.Thread(target=_v836_sync_menu_button, daemon=True).start()
        threading.Thread(target=_backup_loop, daemon=True).start()
        threading.Thread(target=_ensure_fonts, daemon=True).start()
        threading.Thread(target=refresh_gift_market, args=(True,), daemon=True).start()
        threading.Thread(target=crash_auto_loop, daemon=True).start()
        threading.Thread(target=arena_loop, daemon=True).start()
        threading.Thread(target=_v910_warm_photos, daemon=True).start()
    threading.Thread(target=_boot_bg, daemon=True).start()
    run_bot()
