#!/usr/bin/env python3
"""Toolvia Bot - tek dosyalik Discord botu + hesap API'si.

Iki isi ayni anda yapar:
  1) Discord botu (slash komutlari) - kullanici yonetimi, paketler,
     indirme kayitlari, /toolvia-setup kurulumu.
  2) Yerel HTTP API (aiohttp) - Toolvia masaustu uygulamasinin
     kayit/giris/profil/indirme haklarini yonetmesini saglar.

Tum kullanici verileri Discord'daki gizli kanallarda JSON olarak tutulur;
diskte dosya yazilmaz.

.env dosyasini doldurup baslatin:  python toolvia_bot.py
"""
from __future__ import annotations

import asyncio
import hashlib
import hmac
import json
import logging
import os
import re
import secrets
import time
import uuid
from datetime import datetime, timezone

import discord
from aiohttp import web
from discord import app_commands

HERE = os.path.dirname(os.path.abspath(__file__))


# ------------------------------------------------------------------ .env
def _load_env(path: str) -> dict:
    values = {}
    if os.path.isfile(path):
        with open(path, "r", encoding="utf-8") as fh:
            for raw in fh:
                line = raw.strip()
                if not line or line.startswith("#") or "=" not in line:
                    continue
                key, _, val = line.partition("=")
                values[key.strip()] = val.strip().strip('"').strip("'")
    return values


ENV = {**_load_env(os.path.join(HERE, ".env")), **os.environ}

# ---------------------------------------------------------------- config
DISCORD_TOKEN = ENV.get("DISCORD_TOKEN", "")
GUILD_ID = int(ENV.get("GUILD_ID", "0") or 0)
SETUP_USER_ID = int(ENV.get("SETUP_USER_ID", "0") or 0)
API_HOST = ENV.get("API_HOST", "127.0.0.1")
API_PORT = int(ENV.get("API_PORT", "5081") or 5081)
DB_CHANNEL_NAME = ENV.get("DB_CHANNEL_NAME", "toolvia-db")
LOG_CHANNEL_NAME = ENV.get("LOG_CHANNEL_NAME", "toolvia-logs")

OWNER_ROLE = "Owner"
TESTER_ROLE = "Tester"
SUPPORT_ROLE = "Support"

PLANS = {
    "free": {"label": "Free", "limit": 5},
    "pro": {"label": "Pro", "limit": 15},
    "ultra": {"label": "Ultra", "limit": 25},
}
PLAN_CHOICES = [app_commands.Choice(name=v["label"], value=k)
                for k, v in PLANS.items()]

USERNAME_RE = re.compile(r"^[A-Za-z0-9_.\-]{3,20}$")
PASSWORD_MIN = 6

DB_MARK = "toolvia-db:v1"
CHUNK_SIZE = 1700
LOGIN_WINDOW = 60
LOGIN_MAX_FAILS = 5

logging.basicConfig(
    level=logging.INFO,
    format="%(asctime)s | %(levelname)-7s | %(message)s",
)
log = logging.getLogger("toolvia-bot")


# ------------------------------------------------------------------- db
def _blank_db() -> dict:
    return {
        "version": 1,
        "users": {},
        "counters": {"downloads_started": 0, "downloads_done": 0,
                     "logins": 0},
    }


DB = _blank_db()
DB_READY = False
TOKENS: dict = {}
DOWNLOADS: dict = {}
LOGIN_FAILS: dict = {}
_save_lock = asyncio.Lock()
_save_task = None
_db_channel = None
_log_channel = None
_chunk_msgs: list = []
_index_msg = None


def _now() -> str:
    return datetime.now(timezone.utc).isoformat()


def _key(username: str) -> str:
    return username.strip().lower()


def find_user(username: str):
    return DB["users"].get(_key(username))


def _public_user(user: dict) -> dict:
    plan = PLANS.get(user.get("plan", "free"), PLANS["free"])
    unlimited = user.get("role") in ("owner", "tester", "support")
    limit = plan["limit"]
    used = int(user.get("used_downloads", 0))
    return {
        "username": user["username"],
        "discord_id": user.get("discord_id") or "",
        "plan": user.get("plan", "free"),
        "plan_label": plan["label"],
        "status": user.get("status", "pending"),
        "role": user.get("role", "member"),
        "used_downloads": used,
        "download_limit": None if unlimited else limit,
        "remaining": None if unlimited else max(limit - used, 0),
        "created_at": user.get("created_at", ""),
        "last_login": user.get("last_login") or "",
    }


# ------------------------------------------------------------- passwords
def _hash_password(password: str, salt: str | None = None):
    salt = salt or secrets.token_hex(16)
    digest = hashlib.pbkdf2_hmac("sha256", password.encode("utf-8"),
                                 bytes.fromhex(salt), 120000).hex()
    return digest, salt


def verify_password(password: str, digest: str, salt: str) -> bool:
    candidate, _ = _hash_password(password, salt)
    return hmac.compare_digest(candidate, digest)


# ------------------------------------------------------------- db persist
def _serialize_db() -> str:
    return json.dumps(DB, ensure_ascii=False, separators=(",", ":"))


def _chunks(text: str, size: int = CHUNK_SIZE) -> list:
    return [text[i:i + size] for i in range(0, len(text), size)] or [""]


async def load_db():
    global DB, DB_READY, _index_msg
    DB = _blank_db()
    _chunk_msgs.clear()
    _index_msg = None
    channel = _db_channel
    if channel is None:
        return
    chunk_map = {}
    try:
        async for msg in channel.history(limit=200, oldest_first=True):
            content = msg.content or ""
            if content.startswith(DB_MARK + ":chunk:"):
                try:
                    idx = int(content.split(":", 2)[2].split("\n", 1)[0])
                except (ValueError, IndexError):
                    continue
                chunk_map[idx] = (content.split("\n", 1)[1]
                                  if "\n" in content else "")
                _chunk_msgs.append(msg)
            elif content.startswith(DB_MARK + ":index"):
                _index_msg = msg
        _chunk_msgs.sort(key=lambda m: m.content or "")
    except discord.Forbidden:
        log.error("DB kanali okunamiyor - izinleri kontrol edin")
        return
    parts = [chunk_map[i] for i in sorted(chunk_map)]
    if parts:
        try:
            data = json.loads("".join(parts))
            if isinstance(data, dict) and isinstance(data.get("users"), dict):
                DB = data
        except ValueError:
            log.error("DB bozuk - yeni veritabani baslatiliyor")
    DB_READY = True
    log.info("veritabani yuklendi: %d kullanici", len(DB["users"]))


def _schedule_save():
    global _save_task

    async def _run():
        await asyncio.sleep(0.6)
        try:
            await save_db()
        except Exception as exc:  # noqa: BLE001
            log.warning("db kaydedilemedi: %s", exc)

    if _save_task and not _save_task.done():
        _save_task.cancel()
    try:
        loop = asyncio.get_running_loop()
        _save_task = loop.create_task(_run())
    except RuntimeError:
        pass


async def save_db():
    channel = _db_channel
    if channel is None:
        return
    async with _save_lock:
        payload = _serialize_db()
        parts = _chunks(payload)
        for msg in _chunk_msgs[len(parts):]:
            try:
                await msg.delete()
            except discord.HTTPException:
                pass
        del _chunk_msgs[len(parts):]
        for i, part in enumerate(parts):
            body = f"{DB_MARK}:chunk:{i}\n{part}"
            if i < len(_chunk_msgs):
                msg = _chunk_msgs[i]
                if msg.content != body:
                    try:
                        await msg.edit(content=body)
                    except discord.HTTPException:
                        pass
            else:
                try:
                    _chunk_msgs.append(await channel.send(body))
                except discord.HTTPException:
                    return
        _chunk_msgs.sort(key=lambda m: m.content or "")
        index_body = (f"{DB_MARK}:index chunks={len(parts)} "
                      f"updated={_now()}")
        try:
            if _index_msg is None:
                _index_msg = await channel.send(index_body)
            elif _index_msg.content != index_body:
                await _index_msg.edit(content=index_body)
        except discord.HTTPException:
            pass


# --------------------------------------------------------------- discord log
async def send_log(text: str):
    channel = _log_channel
    if channel is None:
        return
    try:
        stamp = datetime.now().strftime("%d.%m %H:%M")
        await channel.send(f"`{stamp}` {text}")
    except discord.HTTPException:
        pass


# ---------------------------------------------------------------- http api
def _json(data, status: int = 200):
    return web.json_response(data, status=status)


def _bearer(request) -> str:
    header = request.headers.get("Authorization", "")
    return header[7:].strip() if header.startswith("Bearer ") else ""


def _auth(request):
    entry = TOKENS.get(_bearer(request))
    if not entry or entry["expires"] < time.time():
        return None, _json({"error": "Yetkilendirme gerekli"}, 401)
    user = find_user(entry["user"])
    if user is None:
        return None, _json({"error": "Hesap bulunamadi"}, 401)
    return user, None


def _login_blocked(username: str) -> bool:
    now = time.time()
    fails = [t for t in LOGIN_FAILS.get(username, [])
             if now - t < LOGIN_WINDOW]
    LOGIN_FAILS[username] = fails
    return len(fails) >= LOGIN_MAX_FAILS


def _note_login_fail(username: str):
    LOGIN_FAILS.setdefault(username, []).append(time.time())


def _can(user: dict, *roles: str) -> bool:
    return user.get("role", "member").lower() in roles


async def _start_download(user: dict, game: str, appid: int) -> dict:
    if user.get("status") != "active":
        raise ValueError("Hesabiniz aktif degil - yonetici onayi bekleniyor")
    pub = _public_user(user)
    if pub["remaining"] == 0:
        raise ValueError("Indirme hakkiniz doldu - paketinizi yukseltin")
    job_id = uuid.uuid4().hex[:12]
    record = {
        "id": job_id,
        "username": _key(user["username"]),
        "game": game,
        "appid": int(appid or 0),
        "status": "running",
        "started_at": _now(),
        "finished_at": None,
        "error": None,
    }
    DOWNLOADS[job_id] = record
    DB["counters"]["downloads_started"] = \
        DB["counters"].get("downloads_started", 0) + 1
    user.setdefault("downloads", []).append(dict(record))
    _schedule_save()
    return {"job_id": job_id, "quota": pub}


async def _finish_download(user: dict, job_id: str, status: str,
                           error: str = "") -> dict:
    job = DOWNLOADS.get(job_id)
    if job is None or job["username"] != _key(user["username"]):
        raise ValueError("Indirme kaydi bulunamadi")
    if job["status"] != "running":
        raise ValueError("Bu kayit zaten sonlanmis")
    job["status"] = status
    job["finished_at"] = _now()
    job["error"] = error or None
    for entry in user.get("downloads", []):
        if entry.get("id") == job_id:
            entry["status"] = status
            entry["finished_at"] = job["finished_at"]
            entry["error"] = job["error"]
            break
    if status == "done":
        user["used_downloads"] = int(user.get("used_downloads", 0)) + 1
        DB["counters"]["downloads_done"] = \
            DB["counters"].get("downloads_done", 0) + 1
    _schedule_save()
    return {"job_id": job_id, "status": status,
            "quota": _public_user(user)}


async def handle_health(request):
    return _json({"status": "ok", "service": "toolvia-bot",
                  "db_ready": DB_READY})


async def handle_register(request):
    try:
        data = await request.json()
    except Exception:  # noqa: BLE001
        return _json({"error": "Gecersiz istek"}, 400)
    username = str(data.get("username") or "").strip()
    password = str(data.get("password") or "")
    discord_id = str(data.get("discord_id") or "").strip()
    if not USERNAME_RE.match(username):
        return _json({"error": "Kullanici adi 3-20 karakter; harf, "
                               "rakam, . _ - kullanilabilir"}, 400)
    if len(password) < PASSWORD_MIN:
        return _json({"error": f"Sifre en az {PASSWORD_MIN} karakter"}, 400)
    if discord_id and not re.fullmatch(r"\d{15,20}", discord_id):
        return _json({"error": "Discord ID sadece rakamlardan olusur"}, 400)
    if find_user(username):
        return _json({"error": "Bu kullanici adi kayitli"}, 409)
    digest, salt = _hash_password(password)
    DB["users"][_key(username)] = {
        "username": username,
        "password_hash": digest,
        "salt": salt,
        "discord_id": discord_id,
        "plan": "free",
        "status": "pending",
        "role": "member",
        "used_downloads": 0,
        "created_at": _now(),
        "last_login": None,
        "downloads": [],
        "notes": "",
    }
    _schedule_save()
    await send_log(f"Kayit olustu: `{username}` (onay bekliyor)")
    return _json({"status": "pending",
                  "message": "Kayit alindi. Yonetici onayi bekleniyor."},
                 201)


async def handle_login(request):
    try:
        data = await request.json()
    except Exception:  # noqa: BLE001
        return _json({"error": "Gecersiz istek"}, 400)
    username = str(data.get("username") or "").strip()
    password = str(data.get("password") or "")
    if _login_blocked(_key(username)):
        return _json({"error": "Cok fazla deneme - biraz bekleyin"}, 429)
    user = find_user(username)
    if user is None or not verify_password(
            password, user.get("password_hash", ""),
            user.get("salt", "")):
        _note_login_fail(_key(username))
        return _json({"error": "Kullanici adi veya sifre hatali"}, 401)
    LOGIN_FAILS.pop(_key(username), None)
    if user.get("status") == "banned":
        return _json({"error": "Hesabiniz engellendi"}, 403)
    if user.get("status") == "suspended":
        return _json({"error": "Hesabiniz askiya alindi"}, 403)
    user["last_login"] = _now()
    DB["counters"]["logins"] = DB["counters"].get("logins", 0) + 1
    _schedule_save()
    token = secrets.token_urlsafe(32)
    TOKENS[token] = {"user": _key(username),
                     "expires": time.time() + 30 * 86400}
    await send_log(f"Giris: `{username}`")
    return _json({"token": token, "user": _public_user(user)})


async def handle_logout(request):
    entry = TOKENS.pop(_bearer(request), None)
    if entry:
        await send_log(f"Cikis: `{entry['user']}`")
    return _json({"ok": True})


async def handle_me(request):
    user, err = _auth(request)
    if err:
        return err
    pub = _public_user(user)
    pub["downloads"] = list(user.get("downloads", []))[-50:]
    return _json({"user": pub})


async def handle_change_password(request):
    user, err = _auth(request)
    if err:
        return err
    try:
        data = await request.json()
    except Exception:  # noqa: BLE001
        return _json({"error": "Gecersiz istek"}, 400)
    old = str(data.get("old_password") or "")
    new = str(data.get("new_password") or "")
    if not verify_password(old, user.get("password_hash", ""),
                           user.get("salt", "")):
        return _json({"error": "Mevcut sifre hatali"}, 403)
    if len(new) < PASSWORD_MIN:
        return _json({"error": f"Sifre en az {PASSWORD_MIN} karakter"}, 400)
    digest, salt = _hash_password(new)
    user["password_hash"] = digest
    user["salt"] = salt
    _schedule_save()
    await send_log(f"Sifre degisti: `{user['username']}`")
    return _json({"ok": True})


async def handle_download_start(request):
    user, err = _auth(request)
    if err:
        return err
    try:
        data = await request.json()
    except Exception:  # noqa: BLE001
        return _json({"error": "Gecersiz istek"}, 400)
    game = str(data.get("game") or "").strip()[:80]
    appid = int(data.get("appid") or 0)
    if not game:
        return _json({"error": "Oyun adi gerekli"}, 400)
    try:
        result = await _start_download(user, game, appid)
    except ValueError as exc:
        status = 403 if "onay" in str(exc) else 429
        return _json({"error": str(exc)}, status)
    await send_log(f"Indirme basladi: `{user['username']}` -> {game}")
    return _json(result, 201)


async def handle_download_action(request):
    user, err = _auth(request)
    if err:
        return err
    job_id = request.match_info.get("job_id", "")
    action = request.match_info.get("action", "")
    status = "done" if action == "complete" else "cancelled"
    error = "Kullanici iptal etti" if action != "complete" else ""
    try:
        result = await _finish_download(user, job_id, status, error)
    except ValueError as exc:
        return _json({"error": str(exc)}, 404)
    if action == "complete":
        await send_log(f"Indirme tamam: `{user['username']}`")
    else:
        await send_log(f"Indirme iptal: `{user['username']}`")
    return _json(result)


async def handle_downloads(request):
    user, err = _auth(request)
    if err:
        return err
    items = list(user.get("downloads", []))
    items.reverse()
    return _json({"items": items[-50:]})


async def handle_admin_users(request):
    user, err = _auth(request)
    if err:
        return err
    if not _can(user, OWNER_ROLE.lower(), TESTER_ROLE.lower(),
                SUPPORT_ROLE.lower()):
        return _json({"error": "Bu islem icin yetkiniz yok"}, 403)
    users = sorted(DB["users"].values(),
                   key=lambda u: u.get("created_at", ""))
    return _json({"users": [_public_user(u) for u in users]})


async def handle_admin_action(request):
    user, err = _auth(request)
    if err:
        return err
    target = DB["users"].get(_key(request.match_info.get("username", "")))
    if target is None:
        return _json({"error": "Kullanici bulunamadi"}, 404)
    try:
        data = await request.json()
    except Exception:  # noqa: BLE001
        data = {}
    action = request.match_info.get("action", "")
    actor = user.get("role", "member").lower()

    if action == "approve":
        if actor not in (OWNER_ROLE.lower(), TESTER_ROLE.lower()):
            return _json({"error": "Yetki yok"}, 403)
        target["status"] = "active"
        target["plan"] = str(data.get("plan") or
                             target.get("plan") or "free")
    elif action == "plan":
        if actor != OWNER_ROLE.lower():
            return _json({"error": "Paket degisimi owner yetkisi"}, 403)
        plan = str(data.get("plan") or "")
        if plan not in PLANS:
            return _json({"error": "Gecersiz paket"}, 400)
        target["plan"] = plan
        target["used_downloads"] = 0
    elif action == "status":
        if actor not in (OWNER_ROLE.lower(), TESTER_ROLE.lower()):
            return _json({"error": "Yetki yok"}, 403)
        status = str(data.get("status") or "")
        if status not in ("pending", "active", "suspended", "banned"):
            return _json({"error": "Gecersiz durum"}, 400)
        if status == "banned" and actor != OWNER_ROLE.lower():
            return _json({"error": "Ban owner yetkisi"}, 403)
        target["status"] = status
    elif action == "role":
        if actor != OWNER_ROLE.lower():
            return _json({"error": "Rol degisimi owner yetkisi"}, 403)
        role = str(data.get("role") or "")
        if role not in ("member", "tester", "support", "owner"):
            return _json({"error": "Gecersiz rol"}, 400)
        target["role"] = role
    elif action == "reset":
        if actor not in (OWNER_ROLE.lower(), TESTER_ROLE.lower()):
            return _json({"error": "Yetki yok"}, 403)
        target["used_downloads"] = 0
    else:
        return _json({"error": "Bilinmeyen islem"}, 404)

    _schedule_save()
    await send_log(f"Yonetim islemi: {user['username']} -> "
                   f"{target['username']} ({action})")
    return _json({"user": _public_user(target)})


async def handle_admin_delete(request):
    user, err = _auth(request)
    if err:
        return err
    if user.get("role", "member").lower() != OWNER_ROLE.lower():
        return _json({"error": "Silme owner yetkisi"}, 403)
    key = _key(request.match_info.get("username", ""))
    if key not in DB["users"]:
        return _json({"error": "Kullanici bulunamadi"}, 404)
    DB["users"].pop(key, None)
    _schedule_save()
    await send_log(f"Kullanici silindi: `{key}`")
    return _json({"ok": True})


async def handle_admin_stats(request):
    user, err = _auth(request)
    if err:
        return err
    if not _can(user, OWNER_ROLE.lower(), TESTER_ROLE.lower(),
                SUPPORT_ROLE.lower()):
        return _json({"error": "Bu islem icin yetkiniz yok"}, 403)
    plans, statuses = {}, {}
    for record in DB["users"].values():
        plan = record.get("plan", "free")
        plans[plan] = plans.get(plan, 0) + 1
        status = record.get("status", "?")
        statuses[status] = statuses.get(status, 0) + 1
    return _json({
        "counters": DB["counters"],
        "users": len(DB["users"]),
        "plans": plans,
        "statuses": statuses,
        "active_downloads": sum(1 for j in DOWNLOADS.values()
                                if j["status"] == "running"),
    })


@web.middleware
async def cors_middleware(request, handler):
    if request.method == "OPTIONS":
        return web.Response(text="", status=200)
    response = await handler(request)
    response.headers["Access-Control-Allow-Origin"] = "*"
    response.headers["Access-Control-Allow-Methods"] = \
        "GET, POST, DELETE, OPTIONS"
    response.headers["Access-Control-Allow-Headers"] = \
        "Content-Type, Authorization"
    return response


def make_web_app() -> web.Application:
    app = web.Application(middlewares=[cors_middleware])
    app.add_routes([
        web.get("/api/health", handle_health),
        web.post("/api/auth/register", handle_register),
        web.post("/api/auth/login", handle_login),
        web.post("/api/auth/logout", handle_logout),
        web.get("/api/me", handle_me),
        web.post("/api/me/password", handle_change_password),
        web.post("/api/downloads", handle_download_start),
        web.get("/api/downloads", handle_downloads),
        web.post("/api/downloads/{job_id}/{action}",
                 handle_download_action),
        web.get("/api/admin/users", handle_admin_users),
        web.get("/api/admin/stats", handle_admin_stats),
        web.post("/api/admin/users/{username}/{action}",
                 handle_admin_action),
        web.delete("/api/admin/users/{username}", handle_admin_delete),
    ])
    return app


# ------------------------------------------------------------------ discord
STATUS_LABELS = {
    "pending": "Onay bekliyor",
    "active": "Aktif",
    "suspended": "Askida",
    "banned": "Engelli",
}
ROLE_LABELS = {
    "owner": "Owner",
    "tester": "Tester",
    "support": "Support",
    "member": "Uye",
}
TV_BLUE = 0x66C0F4
TV_GREEN = 0x5C7E10
TV_RED = 0xC74536

intents = discord.Intents.default()
intents.members = True
intents.message_content = True
bot = discord.Client(intents=intents)
tree = app_commands.CommandTree(bot)


def requires(*roles: str):
    """Owner/Tester/Support kontrollu slash komut dekoratoru."""
    async def predicate(interaction: discord.Interaction) -> bool:
        if SETUP_USER_ID and interaction.user.id == SETUP_USER_ID:
            return True
        names = {r.name.lower() for r in
                 getattr(interaction.user, "roles", [])}
        return bool(names & {r.lower() for r in roles})
    return app_commands.check(predicate)


def member_line(user: dict) -> str:
    pub = _public_user(user)
    return (f"`{pub['username']}` | {pub['plan_label']} | "
            f"{STATUS_LABELS.get(pub['status'], pub['status'])} | "
            f"{ROLE_LABELS.get(pub['role'], 'Uye')} | "
            f"{pub['used_downloads']}/{pub['download_limit'] or 'sinirsiz'}")


async def reply(interaction: discord.Interaction, content: str = "",
                embed=None):
    """Tum yanitlar gizli (ephemeral) - hicbir uye goremez."""
    await interaction.response.send_message(content=content, embed=embed,
                                            ephemeral=True)


async def fail(interaction: discord.Interaction, message: str):
    embed = discord.Embed(title="Islem tamamlanamadi", description=message,
                          color=TV_RED)
    await reply(interaction, embed=embed)


async def ok(interaction: discord.Interaction, title: str, message: str):
    embed = discord.Embed(title=title, description=message, color=TV_GREEN)
    await reply(interaction, embed=embed)


def _plan_choices():
    return [app_commands.Choice(name=v["label"], value=k)
            for k, v in PLANS.items()]


# ---------------------------------------------------------------- setup cmd
@tree.command(name="toolvia-setup",
              description="Sunucuyu Toolvia icin hazirlar: roller, "
                          "gizli kanallar, veritabani.")
async def toolvia_setup(interaction: discord.Interaction):
    if SETUP_USER_ID and interaction.user.id != SETUP_USER_ID:
        return await fail(interaction,
                          "Bu komutu yalnizca yetkili kullanici "
                          "calistirabilir.")
    if interaction.guild is None:
        return await fail(interaction, "Bu komut bir sunucuda calisir.")
    guild = interaction.guild
    created = []

    roles = {}
    for name in (OWNER_ROLE, TESTER_ROLE, SUPPORT_ROLE):
        role = discord.utils.get(guild.roles, name=name)
        if role is None:
            role = await guild.create_role(name=name, color=TV_BLUE,
                                           reason="Toolvia kurulum")
            created.append(f"{name} rolu")
        roles[name] = role

    setup_member = guild.get_member(interaction.user.id)
    if setup_member and roles[OWNER_ROLE] not in setup_member.roles:
        await setup_member.add_roles(roles[OWNER_ROLE],
                                     reason="Toolvia kurulumu")
        created.append(f"{interaction.user.name} -> Owner")

    overwrites = {
        guild.default_role: discord.PermissionOverwrite(view_channel=False),
        roles[OWNER_ROLE]: discord.PermissionOverwrite(view_channel=True),
        guild.me: discord.PermissionOverwrite(view_channel=True,
                                              send_messages=True),
    }
    for channel_name in (DB_CHANNEL_NAME, LOG_CHANNEL_NAME):
        channel = discord.utils.get(guild.text_channels, name=channel_name)
        if channel is None:
            await guild.create_text_channel(
                channel_name, overwrites=overwrites,
                reason="Toolvia kurulum")
            created.append(f"{channel_name} kanali")

    global _db_channel, _log_channel
    _db_channel = discord.utils.get(guild.text_channels, name=DB_CHANNEL_NAME)
    _log_channel = discord.utils.get(guild.text_channels,
                                     name=LOG_CHANNEL_NAME)
    _chunk_msgs.clear()
    await load_db()
    await save_db()

    if GUILD_ID:
        try:
            synced = await tree.sync(guild=discord.Object(id=GUILD_ID))
            created.append(f"{len(synced)} komut senkronlandi")
        except discord.HTTPException as exc:
            created.append(f"komut senkronlanamadi: {exc}")

    embed = discord.Embed(title="Toolvia kurulumu tamam", color=TV_GREEN)
    embed.description = (
        "Roller: Owner, Tester, Support\n"
        "Kanallar: toolvia-db (gizli), toolvia-logs (gizli)\n"
        "Veritabani hazir - kullanicilari /kullanici-ekle ile onaylayin.")
    embed.add_field(name="Yapilan islemler",
                    value="\n".join(created) or "Her sey zaten hazirdi",
                    inline=False)
    await reply(interaction, embed=embed)
    await send_log(f"Kurulum tamamlandi: {interaction.user.name}")


# --------------------------------------------------------- user management
@tree.command(name="kullanici-ekle",
              description="Kayitli kullaniciyi onaylar ve paket atar.")
@app_commands.describe(kullanici="Kullanici adi", paket="Paket")
@app_commands.choices(paket=PLAN_CHOICES)
@requires(TESTER_ROLE)
async def add_user(interaction: discord.Interaction, kullanici: str,
                   paket: app_commands.Choice[str]):
    target = find_user(kullanici)
    if target is None:
        return await fail(interaction,
                          "Kullanici bulunamadi - kayit basvurusu "
                          "gelmemis olabilir.")
    target["status"] = "active"
    target["plan"] = paket.value
    _schedule_save()
    limit = PLANS[paket.value]["limit"]
    await ok(interaction, "Kullanici onaylandi",
             f"`{target['username']}` -> {PLANS[paket.value]['label']} "
             f"(limit {limit})")
    await send_log(f"Onay: `{target['username']}` -> {paket.value}")


@tree.command(name="kullanici-sil",
              description="Kullaniciyi sistemden tamamen siler.")
@app_commands.describe(kullanici="Kullanici adi")
@requires(OWNER_ROLE)
async def del_user(interaction: discord.Interaction, kullanici: str):
    key = _key(kullanici)
    if key not in DB["users"]:
        return await fail(interaction, "Kullanici bulunamadi.")
    DB["users"].pop(key)
    _schedule_save()
    await ok(interaction, "Kullanici silindi",
             f"`{kullanici}` kaldirildi.")
    await send_log(f"Silindi: `{kullanici}`")


@tree.command(name="askiya-al",
              description="Kullaniciyi gecici olarak durdurur.")
@app_commands.describe(kullanici="Kullanici adi")
@requires(TESTER_ROLE)
async def suspend_user(interaction: discord.Interaction, kullanici: str):
    target = find_user(kullanici)
    if target is None:
        return await fail(interaction, "Kullanici bulunamadi.")
    target["status"] = "suspended"
    _schedule_save()
    await ok(interaction, "Kullanici askiya alindi",
             f"`{target['username']}` gecici olarak durduruldu.")
    await send_log(f"Askiya: `{target['username']}`")


@tree.command(name="aktiflestir",
              description="Askiya alinmis kullaniciyi geri getirir.")
@app_commands.describe(kullanici="Kullanici adi")
@requires(TESTER_ROLE)
async def activate_user(interaction: discord.Interaction, kullanici: str):
    target = find_user(kullanici)
    if target is None:
        return await fail(interaction, "Kullanici bulunamadi.")
    target["status"] = "active"
    _schedule_save()
    await ok(interaction, "Kullanici aktif",
             f"`{target['username']}` yeniden kullanima acildi.")
    await send_log(f"Aktiflestirildi: `{target['username']}`")


@tree.command(name="ban", description="Kullaniciyi kalici engeller.")
@app_commands.describe(kullanici="Kullanici adi")
@requires(OWNER_ROLE)
async def ban_user(interaction: discord.Interaction, kullanici: str):
    target = find_user(kullanici)
    if target is None:
        return await fail(interaction, "Kullanici bulunamadi.")
    target["status"] = "banned"
    _schedule_save()
    await ok(interaction, "Kullanici engellendi",
             f"`{target['username']}` artik giris yapamaz.")
    await send_log(f"Ban: `{target['username']}`")


@tree.command(name="unban", description="Banli kullaniciyi geri getirir.")
@app_commands.describe(kullanici="Kullanici adi")
@requires(OWNER_ROLE)
async def unban_user(interaction: discord.Interaction, kullanici: str):
    target = find_user(kullanici)
    if target is None:
        return await fail(interaction, "Kullanici bulunamadi.")
    target["status"] = "active"
    _schedule_save()
    await ok(interaction, "Ban kaldirildi",
             f"`{target['username']}` geri getirildi.")
    await send_log(f"Unban: `{target['username']}`")


@tree.command(name="paket-ver",
              description="Kullanici paketini degistirir: Free 5, "
                          "Pro 15, Ultra 25 indirme.")
@app_commands.describe(kullanici="Kullanici adi", paket="Yeni paket")
@app_commands.choices(paket=PLAN_CHOICES)
@requires(OWNER_ROLE)
async def set_plan(interaction: discord.Interaction, kullanici: str,
                   paket: app_commands.Choice[str]):
    target = find_user(kullanici)
    if target is None:
        return await fail(interaction, "Kullanici bulunamadi.")
    target["plan"] = paket.value
    target["used_downloads"] = 0
    _schedule_save()
    limit = PLANS[paket.value]["limit"]
    await ok(interaction, "Paket guncellendi",
             f"`{target['username']}` -> {PLANS[paket.value]['label']} "
             f"(limit {limit}, sayaç sifirlandi)")
    await send_log(f"Paket: `{target['username']}` -> {paket.value}")


@tree.command(name="sifirla",
              description="Kullanicinin indirme sayacini sifirlar.")
@app_commands.describe(kullanici="Kullanici adi")
@requires(TESTER_ROLE)
async def reset_counter(interaction: discord.Interaction, kullanici: str):
    target = find_user(kullanici)
    if target is None:
        return await fail(interaction, "Kullanici bulunamadi.")
    target["used_downloads"] = 0
    _schedule_save()
    await ok(interaction, "Sayaç sifirlandi",
             f"`{target['username']}` icin indirme haklari yenilendi.")
    await send_log(f"Sifirla: `{target['username']}`")


# ------------------------------------------------------------------- roles
@tree.command(name="yetki-ver",
              description="Owner/Tester/Support yetkisi verir.")
@app_commands.describe(kullanici="Kullanici adi", rol="Rol")
@app_commands.choices(rol=[
    app_commands.Choice(name="Tester", value=TESTER_ROLE),
    app_commands.Choice(name="Support", value=SUPPORT_ROLE),
])
@requires(OWNER_ROLE)
async def grant_role(interaction: discord.Interaction, kullanici: str,
                     rol: app_commands.Choice[str]):
    target = find_user(kullanici)
    if target is None:
        return await fail(interaction, "Kullanici bulunamadi.")
    target["role"] = rol.value.lower()
    _schedule_save()
    guild_role = discord.utils.get(interaction.guild.roles, name=rol.value)
    discord_id = target.get("discord_id")
    member = None
    if guild_role and discord_id:
        try:
            member = interaction.guild.get_member(int(discord_id))
        except ValueError:
            member = None
        if member:
            await member.add_roles(guild_role, reason="Toolvia yetki")
    await ok(interaction, "Yetki verildi",
             f"`{target['username']}` -> {rol.value}" +
             ("" if member else "\n(Discord rolu atanamadi - kullanici "
                           "sunucuda olmayabilir)"))
    await send_log(f"Yetki: `{target['username']}` -> {rol.value}")


@tree.command(name="yetki-al",
              description="Kullanicidan yetkiyi geri alir.")
@app_commands.describe(kullanici="Kullanici adi")
@requires(OWNER_ROLE)
async def revoke_role(interaction: discord.Interaction, kullanici: str):
    target = find_user(kullanici)
    if target is None:
        return await fail(interaction, "Kullanici bulunamadi.")
    target["role"] = "member"
    _schedule_save()
    await ok(interaction, "Yetki kaldirildi",
             f"`{target['username']}` artik normal uye.")
    await send_log(f"Yetki alindi: `{target['username']}`")


# ---------------------------------------------------------------- info cmds
@tree.command(name="kullanici-bilgi",
              description="Kullanici ozetini gosterir.")
@app_commands.describe(kullanici="Kullanici adi")
@requires(OWNER_ROLE, TESTER_ROLE, SUPPORT_ROLE)
async def user_info(interaction: discord.Interaction, kullanici: str):
    target = find_user(kullanici)
    if target is None:
        return await fail(interaction, "Kullanici bulunamadi.")
    pub = _public_user(target)
    embed = discord.Embed(title=f"Kullanici: {pub['username']}",
                          color=TV_BLUE)
    embed.add_field(name="Durum",
                    value=STATUS_LABELS.get(pub["status"], pub["status"]),
                    inline=True)
    embed.add_field(name="Paket", value=pub["plan_label"], inline=True)
    embed.add_field(name="Yetki",
                    value=ROLE_LABELS.get(pub["role"], pub["role"]),
                    inline=True)
    embed.add_field(name="Indirme hakki",
                    value=f"{pub['used_downloads']} / "
                          f"{pub['download_limit'] or 'sinirsiz'}",
                    inline=True)
    embed.add_field(name="Discord ID", value=pub["discord_id"] or "-",
                    inline=True)
    embed.add_field(name="Kayit", value=(pub["created_at"] or "-")[:10],
                    inline=True)
    recent = list(target.get("downloads", []))[-5:]
    if recent:
        lines = [f"- {d.get('game', '?')} "
                 f"({STATUS_LABELS.get(d.get('status'), '?')})"
                 for d in reversed(recent)]
        embed.add_field(name="Son indirmeler", value="\n".join(lines),
                        inline=False)
    await reply(interaction, embed=embed)


@tree.command(name="kullanici-listesi", description="Tum kullanicilari "
                                                    "listeler.")
@requires(OWNER_ROLE, TESTER_ROLE, SUPPORT_ROLE)
async def user_list(interaction: discord.Interaction):
    users = sorted(DB["users"].values(),
                   key=lambda u: u.get("created_at", ""))
    if not users:
        return await ok(interaction, "Kullanici listesi",
                        "Henuz kayitli kullanici yok.")
    lines = [member_line(u) for u in users[:25]]
    if len(users) > 25:
        lines.append(f"... ve {len(users) - 25} kullanici daha")
    embed = discord.Embed(title=f"Kullanicilar ({len(users)})",
                          color=TV_BLUE)
    embed.description = "\n".join(lines)
    await reply(interaction, embed=embed)


@tree.command(name="istatistik", description="Sistem ozetini gosterir.")
@requires(OWNER_ROLE, TESTER_ROLE, SUPPORT_ROLE)
async def stats_cmd(interaction: discord.Interaction):
    counters = DB["counters"]
    embed = discord.Embed(title="Toolvia istatistik", color=TV_BLUE)
    embed.add_field(name="Kullanici", value=str(len(DB["users"])),
                    inline=True)
    embed.add_field(name="Toplam giris",
                    value=str(counters.get("logins", 0)), inline=True)
    embed.add_field(name="Baslatilan indirme",
                    value=str(counters.get("downloads_started", 0)),
                    inline=True)
    embed.add_field(name="Tamamlanan indirme",
                    value=str(counters.get("downloads_done", 0)),
                    inline=True)
    embed.add_field(name="Devam eden",
                    value=str(sum(1 for j in DOWNLOADS.values()
                                  if j["status"] == "running")), inline=True)
    await reply(interaction, embed=embed)


# ------------------------------------------------------------------- events
@bot.event
async def on_ready():
    global _db_channel, _log_channel
    for guild in bot.guilds:
        _db_channel = discord.utils.get(guild.text_channels,
                                        name=DB_CHANNEL_NAME)
        _log_channel = discord.utils.get(guild.text_channels,
                                         name=LOG_CHANNEL_NAME)
        if _db_channel is not None:
            break
    await load_db()
    if GUILD_ID:
        try:
            await tree.sync(guild=discord.Object(id=GUILD_ID))
        except discord.HTTPException as exc:
            log.warning("komut senkronlanamadi: %s", exc)
    runner = web.AppRunner(make_web_app())
    await runner.setup()
    site = web.TCPSite(runner, API_HOST, API_PORT)
    await site.start()
    log.info("Toolvia bot hazir: %s | API http://%s:%d",
             bot.user, API_HOST, API_PORT)
    if _db_channel is None:
        log.warning("DB kanali bulunamadi - /toolvia-setup calistirin")
    else:
        await send_log("Bot baslatildi")


@tree.error
async def on_error(interaction: discord.Interaction,
                   error: app_commands.AppCommandError):
    log.warning("komut hatasi: %s", error)
    try:
        if not interaction.response.is_done():
            await fail(interaction,
                       "Yetkiniz yok veya komut gerceklestirilemedi.")
    except discord.HTTPException:
        pass


# --------------------------------------------------------------------- main
def run_test_server():
    """Discord baglantisi olmadan yalnizca HTTP API (gelistirme testi)."""
    global DB_READY
    DB_READY = True
    app = make_web_app()
    log.info("TEST modu — bot olmadan API: http://%s:%d",
             API_HOST, API_PORT)
    web.run_app(app, host=API_HOST, port=API_PORT)
    return 0


def main():
    if os.environ.get("TOOLVIA_BOT_TEST"):
        return run_test_server()
    if not DISCORD_TOKEN:
        log.error(".env dosyasinda DISCORD_TOKEN tanimli degil")
        return 1
    if not SETUP_USER_ID:
        log.warning("SETUP_USER_ID bos - kurulum komutu yetkisiz "
                    "calisabilir (guvenli degil)")
    log.info("Toolvia bot baslatiliyor...")
    bot.run(DISCORD_TOKEN, log_handler=None)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())