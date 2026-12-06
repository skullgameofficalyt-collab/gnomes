import asyncio
import hashlib
import hmac
import html
import io
import json
import logging
import os
import re
import secrets
import threading
import time
import uuid
from datetime import datetime, timezone

import discord
from discord import app_commands
from flask import (Flask, jsonify, redirect, request,
                   render_template_string, session)

CONFIG = {
    "DISCORD_TOKEN": "",
    "GUILD_ID": 1579222228464312502,
    "SETUP_USER_ID": 1500870707964412039,
    "PANEL_PASSWORD": "toolvia2026",
    "PANEL_SECRET": "b67d3b829232f851063f9a40c6998ddca7ad2aea24793e1d0e2e67103bbf8d09",
    "API_HOST": "0.0.0.0",
    "API_PORT": 5081,
    "DB_CHANNEL_NAME": "toolvia-db",
    "LOG_CHANNEL_NAME": "toolvia-logs",
}

for _k in list(CONFIG.keys()):
    if _k in os.environ and os.environ[_k] != "":
        CONFIG[_k] = os.environ[_k]

DISCORD_TOKEN = str(CONFIG["DISCORD_TOKEN"] or "")
GUILD_ID = int(CONFIG["GUILD_ID"] or 0)
SETUP_USER_ID = int(CONFIG["SETUP_USER_ID"] or 0)
PANEL_PASSWORD = str(CONFIG["PANEL_PASSWORD"] or "toolvia2026")
PANEL_SECRET = str(CONFIG["PANEL_SECRET"] or
                   hashlib.sha256(PANEL_PASSWORD.encode()).hexdigest())
API_HOST = str(CONFIG["API_HOST"])
API_PORT = int(CONFIG["API_PORT"] or 5081)
DB_CHANNEL_NAME = str(CONFIG["DB_CHANNEL_NAME"])
LOG_CHANNEL_NAME = str(CONFIG["LOG_CHANNEL_NAME"])

OWNER_ROLE = "Owner"
TESTER_ROLE = "Tester"
SUPPORT_ROLE = "Support"
VETERAN_ROLE = "Veteran"
MEMBER_ROLE = "Üye"
ALL_ROLES = (OWNER_ROLE, TESTER_ROLE, SUPPORT_ROLE, VETERAN_ROLE,
             MEMBER_ROLE)
UNLIMITED_ROLES = ("owner", "tester", "support", "veteran")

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
TICKET_LIMIT = 1
TICKET_WARN_HOURS = 24
TICKET_CLOSE_HOURS = 48

CATEGORY_LABELS = {
    "destek": "Destek",
    "sikayet": "Şikayet",
    "oneri": "Öneri",
    "diger": "Diğer",
}

STATUS_LABELS = {
    "pending": "Onay bekliyor",
    "active": "Aktif",
    "suspended": "Askıda",
    "banned": "Engelli",
}
ROLE_LABELS = {
    "owner": "Owner",
    "tester": "Tester",
    "support": "Support",
    "veteran": "Veteran",
    "member": "Üye",
}
TV_BLUE = 0x66C0F4
TV_GREEN = 0x5C7E10
TV_RED = 0xC74536

RULES_TEXT = (
    "**📜 Toolvia Sunucu Kuralları**\n\n"
    "**1.** Saygılı olun — hakaret, ayrımcılık, taciz yasaktır.\n"
    "**2.** Spam, flood, reklam yapmayın.\n"
    "**3.** Konu dışına çıkmayın; her kanalın amacına uygun yazın.\n"
    "**4.** Yetkililerin talimatlarına uyun.\n"
    "**5.** Kişisel bilgi (adres, telefon, TC, kart) paylaşmayın.\n"
    "**6.** Toolvia hesabınızı başkasıyla paylaşmayın.\n"
    "**7.** Siyaset, din, yetişkin içerik tartışmaları yasaktır.\n"
    "**8.** Yaş sınırı: 13+.\n\n"
    "**Yaptırımlar:** Uyarı → Askıya alma → Ban\n\n"
    "Kurallara uyduğunuz için teşekkürler! 🎮"
)

logging.basicConfig(
    level=logging.INFO,
    format="%(asctime)s | %(levelname)-7s | %(message)s",
)
log = logging.getLogger("toolvia-bot")

DB = {"version": 2, "users": {}, "tickets": {},
      "counters": {"downloads_started": 0, "downloads_done": 0, "logins": 0,
                   "tickets_opened": 0, "tickets_closed": 0}}
DB_READY = False
TOKENS = {}
DOWNLOADS = {}
LOGIN_FAILS = {}
_save_lock = asyncio.Lock()
_save_pending = False
_db_channel = None
_log_channel = None
_transcript_channel = None
_rating_channel = None
_audit_channel = None
_ticket_notes_channel = None
_chunk_msgs = []
_index_msg = None
_views_registered = False
_main_loop = None
_member_role = None


def _blank_db():
    return {"version": 2, "users": {}, "tickets": {},
            "counters": {"downloads_started": 0, "downloads_done": 0,
                         "logins": 0, "tickets_opened": 0,
                         "tickets_closed": 0}}


def _now():
    return datetime.now(timezone.utc).isoformat()


def _key(username):
    return username.strip().lower()


def find_user(username):
    return DB["users"].get(_key(username))


def _public_user(user):
    plan = PLANS.get(user.get("plan", "free"), PLANS["free"])
    unlimited = user.get("role") in UNLIMITED_ROLES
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


def _hash_password(password, salt=None):
    salt = salt or secrets.token_hex(16)
    digest = hashlib.pbkdf2_hmac("sha256", password.encode("utf-8"),
                                 bytes.fromhex(salt), 120000).hex()
    return digest, salt


def verify_password(password, digest, salt):
    candidate, _ = _hash_password(password, salt)
    return hmac.compare_digest(candidate, digest)


def _serialize_db():
    return json.dumps(DB, ensure_ascii=False, separators=(",", ":"))


def _chunks(text, size=CHUNK_SIZE):
    return [text[i:i + size] for i in range(0, len(text), size)] or [""]


def _chunk_index(msg):
    content = msg.content or ""
    prefix = DB_MARK + ":chunk:"
    if not content.startswith(prefix):
        return -1
    try:
        return int(content[len(prefix):].split("\n", 1)[0])
    except (ValueError, IndexError):
        return -1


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
        async for msg in channel.history(limit=300, oldest_first=True):
            content = msg.content or ""
            idx = _chunk_index(msg)
            if idx >= 0:
                chunk_map[idx] = (content.split("\n", 1)[1]
                                  if "\n" in content else "")
                _chunk_msgs.append(msg)
            elif content.startswith(DB_MARK + ":index"):
                _index_msg = msg
    except discord.Forbidden:
        log.error("DB kanalı okunamıyor - izinleri kontrol edin")
        return
    _chunk_msgs.sort(key=_chunk_index)
    parts = [chunk_map[i] for i in sorted(chunk_map)]
    if parts:
        try:
            data = json.loads("".join(parts))
            if isinstance(data, dict) and isinstance(data.get("users"), dict):
                DB = data
                for k, v in _blank_db().items():
                    if k not in DB:
                        DB[k] = v
        except ValueError:
            log.error("DB bozuk - yeni veritabanı başlatılıyor")
    DB_READY = True
    log.info("veritabanı yüklendi: %d kullanıcı, %d ticket",
             len(DB["users"]), len(DB.get("tickets", {})))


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
        index_body = (f"{DB_MARK}:index chunks={len(parts)} "
                      f"updated={_now()}")
        try:
            if _index_msg is None:
                _index_msg = await channel.send(index_body)
            elif _index_msg.content != index_body:
                await _index_msg.edit(content=index_body)
        except discord.HTTPException:
            pass


async def _do_save_later():
    global _save_pending
    try:
        await asyncio.sleep(0.6)
        await save_db()
    except Exception as exc:
        log.warning("db kaydedilemedi: %s", exc)
    finally:
        _save_pending = False


def _schedule_save():
    global _save_pending
    if _save_pending:
        return
    _save_pending = True
    if _main_loop and _main_loop.is_running():
        try:
            asyncio.run_coroutine_threadsafe(_do_save_later(), _main_loop)
            return
        except RuntimeError:
            pass
    _save_pending = False


async def _send_log_async(text):
    channel = _log_channel
    if channel is None:
        return
    try:
        stamp = datetime.now().strftime("%d.%m %H:%M")
        await channel.send(f"`{stamp}` {text}")
    except discord.HTTPException:
        pass


def send_log(text):
    if _main_loop and _main_loop.is_running():
        try:
            asyncio.run_coroutine_threadsafe(_send_log_async(text), _main_loop)
            return
        except RuntimeError:
            pass


async def _send_audit_async(text):
    channel = _audit_channel
    if channel is None:
        return
    try:
        stamp = datetime.now().strftime("%d.%m %H:%M")
        await channel.send(f"`{stamp}` {text}")
    except discord.HTTPException:
        pass


def send_audit(text):
    if _main_loop and _main_loop.is_running():
        try:
            asyncio.run_coroutine_threadsafe(_send_audit_async(text),
                                             _main_loop)
            return
        except RuntimeError:
            pass


def _json(data, status=200):
    return jsonify(data), status


def _token_from_headers():
    header = request.headers.get("Authorization", "")
    return header[7:].strip() if header.startswith("Bearer ") else ""


def _auth_sync():
    entry = TOKENS.get(_token_from_headers())
    if not entry or entry["expires"] < time.time():
        return None, ({"error": "Yetkilendirme gerekli"}, 401)
    user = find_user(entry["user"])
    if user is None:
        return None, ({"error": "Hesap bulunamadı"}, 401)
    return user, None


def _login_blocked(username):
    now = time.time()
    fails = [t for t in LOGIN_FAILS.get(username, [])
             if now - t < LOGIN_WINDOW]
    LOGIN_FAILS[username] = fails
    return len(fails) >= LOGIN_MAX_FAILS


def _note_login_fail(username):
    LOGIN_FAILS.setdefault(username, []).append(time.time())


def _can(user, *roles):
    return user.get("role", "member").lower() in roles


async def _try_assign_role(discord_id, role_name):
    if not discord_id or not bot.is_ready():
        return False
    try:
        guild = bot.get_guild(GUILD_ID) if GUILD_ID else None
        if guild is None:
            return False
        member = guild.get_member(int(discord_id))
        if not member:
            return False
        role = discord.utils.get(guild.roles, name=role_name)
        if role and role not in member.roles:
            await member.add_roles(role, reason="Toolvia")
            return True
    except (ValueError, discord.HTTPException):
        pass
    return False


async def _try_remove_role(discord_id, role_name):
    if not discord_id or not bot.is_ready():
        return False
    try:
        guild = bot.get_guild(GUILD_ID) if GUILD_ID else None
        if guild is None:
            return False
        member = guild.get_member(int(discord_id))
        if not member:
            return False
        role = discord.utils.get(guild.roles, name=role_name)
        if role and role in member.roles:
            await member.remove_roles(role, reason="Toolvia")
            return True
    except (ValueError, discord.HTTPException):
        pass
    return False


def _start_download(user, game, appid):
    if user.get("status") != "active":
        raise ValueError("Hesabınız aktif değil - yönetici onayı bekleniyor")
    pub = _public_user(user)
    if pub["remaining"] == 0:
        raise ValueError("İndirme hakkınız doldu - paketinizi yükseltin")
    job_id = uuid.uuid4().hex[:12]
    record = {"id": job_id, "username": _key(user["username"]),
              "game": game, "appid": int(appid or 0), "status": "running",
              "started_at": _now(), "finished_at": None, "error": None}
    DOWNLOADS[job_id] = record
    DB["counters"]["downloads_started"] = \
        DB["counters"].get("downloads_started", 0) + 1
    user.setdefault("downloads", []).append(dict(record))
    _schedule_save()
    return {"job_id": job_id, "quota": pub}


def _finish_download(user, job_id, status, error=""):
    job = DOWNLOADS.get(job_id)
    if job is None or job["username"] != _key(user["username"]):
        raise ValueError("İndirme kaydı bulunamadı")
    if job["status"] != "running":
        raise ValueError("Bu kayıt zaten sonlanmış")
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


def _ticket_stats():
    tickets = DB.get("tickets", {})
    open_count = sum(1 for t in tickets.values() if not t.get("closed"))
    closed_with_response = [
        t for t in tickets.values()
        if t.get("closed") and t.get("first_response_at")
    ]
    sla_seconds = None
    if closed_with_response:
        deltas = []
        for t in closed_with_response:
            try:
                opened = datetime.fromisoformat(t["opened_at"])
                first = datetime.fromisoformat(t["first_response_at"])
                deltas.append((first - opened).total_seconds())
            except (ValueError, KeyError):
                pass
        if deltas:
            sla_seconds = sum(deltas) / len(deltas)
    ratings = [t["rating"] for t in tickets.values()
               if t.get("rating") is not None]
    avg_rating = round(sum(ratings) / len(ratings), 2) if ratings else None
    return {"open": open_count, "sla_seconds": sla_seconds,
            "avg_rating": avg_rating, "ratings_count": len(ratings)}


def _format_sla(seconds):
    if seconds is None:
        return "—"
    if seconds < 3600:
        return f"{int(seconds // 60)} dk"
    if seconds < 86400:
        return f"{seconds / 3600:.1f} sa"
    return f"{seconds / 86400:.1f} gün"


flask_app = Flask(__name__)
flask_app.secret_key = PANEL_SECRET


def _panel_auth():
    return session.get("panel_owner") is True


@flask_app.route("/health")
@flask_app.route("/api/health")
def api_health():
    return jsonify({"status": "ok", "service": "toolvia-bot",
                    "db_ready": DB_READY, "bot": bot.is_ready()})


@flask_app.route("/api/auth/register", methods=["POST"])
def api_register():
    try:
        data = request.get_json(force=True, silent=True) or {}
    except Exception:
        return _json({"error": "Geçersiz istek"}, 400)
    username = str(data.get("username") or "").strip()
    password = str(data.get("password") or "")
    discord_id = str(data.get("discord_id") or "").strip()
    if not USERNAME_RE.match(username):
        return _json({"error": "Kullanıcı adı 3-20 karakter; harf, "
                               "rakam, . _ - kullanılabilir"}, 400)
    if len(password) < PASSWORD_MIN:
        return _json({"error": f"Şifre en az {PASSWORD_MIN} karakter"}, 400)
    if discord_id and not re.fullmatch(r"\d{15,20}", discord_id):
        return _json({"error": "Discord ID sadece rakamlardan oluşur"}, 400)
    if find_user(username):
        return _json({"error": "Bu kullanıcı adı kayıtlı"}, 409)
    digest, salt = _hash_password(password)
    DB["users"][_key(username)] = {
        "username": username, "password_hash": digest, "salt": salt,
        "discord_id": discord_id, "plan": "free", "status": "pending",
        "role": "member", "used_downloads": 0, "created_at": _now(),
        "last_login": None, "downloads": [], "notes": "",
    }
    _schedule_save()
    send_log(f"Kayıt oluştu: `{username}` (onay bekliyor)")
    if discord_id and _main_loop and _main_loop.is_running():
        try:
            asyncio.run_coroutine_threadsafe(
                _try_assign_role(discord_id, MEMBER_ROLE), _main_loop)
        except RuntimeError:
            pass
    return _json({"status": "pending",
                  "message": "Kayıt alındı. Yönetici onayı bekleniyor."},
                 201)


@flask_app.route("/api/auth/login", methods=["POST"])
def api_login():
    data = request.get_json(force=True, silent=True) or {}
    username = str(data.get("username") or "").strip()
    password = str(data.get("password") or "")
    if _login_blocked(_key(username)):
        return _json({"error": "Çok fazla deneme - biraz bekleyin"}, 429)
    user = find_user(username)
    if user is None or not verify_password(
            password, user.get("password_hash", ""),
            user.get("salt", "")):
        _note_login_fail(_key(username))
        return _json({"error": "Kullanıcı adı veya şifre hatalı"}, 401)
    LOGIN_FAILS.pop(_key(username), None)
    if user.get("status") == "banned":
        return _json({"error": "Hesabınız engellendi"}, 403)
    if user.get("status") == "suspended":
        return _json({"error": "Hesabınız askıya alındı"}, 403)
    user["last_login"] = _now()
    DB["counters"]["logins"] = DB["counters"].get("logins", 0) + 1
    _schedule_save()
    token = secrets.token_urlsafe(32)
    TOKENS[token] = {"user": _key(username),
                     "expires": time.time() + 30 * 86400}
    send_log(f"Giriş: `{username}`")
    return _json({"token": token, "user": _public_user(user)})


@flask_app.route("/api/auth/logout", methods=["POST"])
def api_logout():
    entry = TOKENS.pop(_token_from_headers(), None)
    if entry:
        send_log(f"Çıkış: `{entry['user']}`")
    return _json({"ok": True})


@flask_app.route("/api/me")
def api_me():
    user, err = _auth_sync()
    if err:
        return _json(*err)
    pub = _public_user(user)
    pub["downloads"] = list(user.get("downloads", []))[-50:]
    return _json({"user": pub})


@flask_app.route("/api/me/password", methods=["POST"])
def api_change_password():
    user, err = _auth_sync()
    if err:
        return _json(*err)
    data = request.get_json(force=True, silent=True) or {}
    old = str(data.get("old_password") or "")
    new = str(data.get("new_password") or "")
    if not verify_password(old, user.get("password_hash", ""),
                           user.get("salt", "")):
        return _json({"error": "Mevcut şifre hatalı"}, 403)
    if len(new) < PASSWORD_MIN:
        return _json({"error": f"Şifre en az {PASSWORD_MIN} karakter"}, 400)
    digest, salt = _hash_password(new)
    user["password_hash"] = digest
    user["salt"] = salt
    _schedule_save()
    send_log(f"Şifre değişti: `{user['username']}`")
    return _json({"ok": True})


@flask_app.route("/api/downloads", methods=["POST"])
def api_download_start():
    user, err = _auth_sync()
    if err:
        return _json(*err)
    data = request.get_json(force=True, silent=True) or {}
    game = str(data.get("game") or "").strip()[:80]
    try:
        appid = int(data.get("appid") or 0)
    except (TypeError, ValueError):
        return _json({"error": "Geçersiz appid"}, 400)
    if not game:
        return _json({"error": "Oyun adı gerekli"}, 400)
    try:
        result = _start_download(user, game, appid)
    except ValueError as exc:
        status = 403 if "onay" in str(exc) else 429
        return _json({"error": str(exc)}, status)
    send_log(f"İndirme başladı: `{user['username']}` -> {game}")
    return _json(result, 201)


@flask_app.route("/api/downloads")
def api_downloads():
    user, err = _auth_sync()
    if err:
        return _json(*err)
    items = list(user.get("downloads", []))
    items.reverse()
    return _json({"items": items[:50]})


@flask_app.route("/api/downloads/<job_id>/<action>", methods=["POST"])
def api_download_action(job_id, action):
    user, err = _auth_sync()
    if err:
        return _json(*err)
    if action not in ("complete", "cancel"):
        return _json({"error": "Geçersiz işlem"}, 400)
    status = "done" if action == "complete" else "cancelled"
    error = "Kullanıcı iptal etti" if action != "complete" else ""
    try:
        result = _finish_download(user, job_id, status, error)
    except ValueError as exc:
        return _json({"error": str(exc)}, 404)
    if action == "complete":
        send_log(f"İndirme tamam: `{user['username']}`")
    else:
        send_log(f"İndirme iptal: `{user['username']}`")
    return _json(result)


@flask_app.route("/api/admin/users")
def api_admin_users():
    user, err = _auth_sync()
    if err:
        return _json(*err)
    if not _can(user, "owner", "tester", "support"):
        return _json({"error": "Bu işlem için yetkiniz yok"}, 403)
    users = sorted(DB["users"].values(),
                   key=lambda u: u.get("created_at", ""))
    return _json({"users": [_public_user(u) for u in users]})


@flask_app.route("/api/admin/stats")
def api_admin_stats():
    user, err = _auth_sync()
    if err:
        return _json(*err)
    if not _can(user, "owner", "tester", "support"):
        return _json({"error": "Bu işlem için yetkiniz yok"}, 403)
    plans, statuses = {}, {}
    for record in DB["users"].values():
        plans[record.get("plan", "free")] = \
            plans.get(record.get("plan", "free"), 0) + 1
        statuses[record.get("status", "?")] = \
            statuses.get(record.get("status", "?"), 0) + 1
    return _json({"counters": DB["counters"], "users": len(DB["users"]),
                  "plans": plans, "statuses": statuses,
                  "active_downloads": sum(1 for j in DOWNLOADS.values()
                                          if j["status"] == "running"),
                  "tickets": _ticket_stats()})


@flask_app.route("/api/admin/users/<username>/<action>", methods=["POST"])
def api_admin_action(username, action):
    user, err = _auth_sync()
    if err:
        return _json(*err)
    target = find_user(username)
    if target is None:
        return _json({"error": "Kullanıcı bulunamadı"}, 404)
    data = request.get_json(force=True, silent=True) or {}
    actor = user.get("role", "member").lower()

    if action == "approve":
        if actor not in ("owner", "tester"):
            return _json({"error": "Yetki yok"}, 403)
        target["status"] = "active"
        target["plan"] = str(data.get("plan") or
                             target.get("plan") or "free")
    elif action == "plan":
        if actor != "owner":
            return _json({"error": "Paket değişimi owner yetkisi"}, 403)
        plan = str(data.get("plan") or "")
        if plan not in PLANS:
            return _json({"error": "Geçersiz paket"}, 400)
        target["plan"] = plan
        target["used_downloads"] = 0
    elif action == "status":
        if actor not in ("owner", "tester"):
            return _json({"error": "Yetki yok"}, 403)
        status = str(data.get("status") or "")
        if status not in ("pending", "active", "suspended", "banned"):
            return _json({"error": "Geçersiz durum"}, 400)
        if status == "banned" and actor != "owner":
            return _json({"error": "Ban owner yetkisi"}, 403)
        target["status"] = status
    elif action == "role":
        if actor != "owner":
            return _json({"error": "Rol değişimi owner yetkisi"}, 403)
        role = str(data.get("role") or "")
        if role not in ("member", "tester", "support", "owner", "veteran"):
            return _json({"error": "Geçersiz rol"}, 400)
        target["role"] = role
    elif action == "reset":
        if actor not in ("owner", "tester"):
            return _json({"error": "Yetki yok"}, 403)
        target["used_downloads"] = 0
    else:
        return _json({"error": "Bilinmeyen işlem"}, 404)

    _schedule_save()
    send_log(f"Yönetim: {user['username']} -> "
             f"{target['username']} ({action})")
    return _json({"user": _public_user(target)})


@flask_app.route("/api/admin/users/<username>", methods=["DELETE"])
def api_admin_delete(username):
    user, err = _auth_sync()
    if err:
        return _json(*err)
    if user.get("role", "member").lower() != "owner":
        return _json({"error": "Silme owner yetkisi"}, 403)
    key = _key(username)
    if key not in DB["users"]:
        return _json({"error": "Kullanıcı bulunamadı"}, 404)
    DB["users"].pop(key, None)
    _schedule_save()
    send_log(f"Kullanıcı silindi: `{key}`")
    return _json({"ok": True})


@flask_app.after_request
def _cors(response):
    response.headers["Access-Control-Allow-Origin"] = "*"
    response.headers["Access-Control-Allow-Methods"] = \
        "GET, POST, DELETE, OPTIONS"
    response.headers["Access-Control-Allow-Headers"] = \
        "Content-Type, Authorization"
    return response


LOGIN_HTML = """<!DOCTYPE html><html lang="tr"><head>
<meta charset="utf-8"><title>Toolvia Panel — Giriş</title>
<meta name="viewport" content="width=device-width,initial-scale=1">
<style>
*{box-sizing:border-box;margin:0;padding:0}
body{font-family:system-ui,-apple-system,"Segoe UI",Roboto,sans-serif;
background:linear-gradient(135deg,#0f1419 0%,#1a2332 100%);
min-height:100vh;display:flex;align-items:center;justify-content:center;
color:#e6edf3}
.card{background:#161b22;border:1px solid #30363d;border-radius:12px;
padding:40px;width:100%;max-width:380px;box-shadow:0 20px 60px rgba(0,0,0,.5)}
h1{color:#66c0f4;font-size:28px;margin-bottom:8px}
p{color:#8b949e;font-size:14px;margin-bottom:24px}
input{width:100%;padding:12px;background:#0d1117;border:1px solid #30363d;
border-radius:6px;color:#e6edf3;font-size:14px;margin-bottom:16px}
input:focus{outline:none;border-color:#66c0f4}
button{width:100%;padding:12px;background:#238636;border:none;
border-radius:6px;color:white;font-size:14px;font-weight:600;cursor:pointer}
button:hover{background:#2ea043}
.error{color:#f85149;font-size:13px;margin-bottom:16px}
</style></head><body>
<form class="card" method="POST" action="/panel">
<h1>🎮 Toolvia Panel</h1>
<p>Yönetici girişi</p>
{% if error %}<div class="error">{{ error }}</div>{% endif %}
<input type="password" name="password" placeholder="Şifre" autofocus required>
<button type="submit">Giriş Yap</button>
</form></body></html>"""


DASHBOARD_HTML = """<!DOCTYPE html><html lang="tr"><head>
<meta charset="utf-8"><title>Toolvia Panel</title>
<meta name="viewport" content="width=device-width,initial-scale=1">
<style>
*{box-sizing:border-box;margin:0;padding:0}
body{font-family:system-ui,-apple-system,"Segoe UI",Roboto,sans-serif;
background:#0d1117;color:#e6edf3;padding:24px}
header{display:flex;justify-content:space-between;align-items:center;
margin-bottom:32px;padding-bottom:16px;border-bottom:1px solid #30363d}
h1{color:#66c0f4;font-size:24px}
.logout{color:#8b949e;text-decoration:none;font-size:14px}
.logout:hover{color:#f85149}
.grid{display:grid;grid-template-columns:repeat(auto-fit,minmax(180px,1fr));
gap:16px;margin-bottom:32px}
.stat{background:#161b22;border:1px solid #30363d;border-radius:8px;
padding:20px}
.stat-label{color:#8b949e;font-size:12px;text-transform:uppercase;
letter-spacing:.5px;margin-bottom:8px}
.stat-value{color:#66c0f4;font-size:28px;font-weight:700}
.stat-sub{color:#8b949e;font-size:12px;margin-top:4px}
h2{color:#e6edf3;font-size:18px;margin:24px 0 16px;
padding-bottom:8px;border-bottom:1px solid #30363d}
table{width:100%;border-collapse:collapse;background:#161b22;
border:1px solid #30363d;border-radius:8px;overflow:hidden;font-size:13px}
th{background:#0d1117;color:#8b949e;text-align:left;padding:12px;
font-weight:600;text-transform:uppercase;font-size:11px;letter-spacing:.5px}
td{padding:12px;border-top:1px solid #21262d}
tr:hover td{background:#1c2128}
.badge{display:inline-block;padding:3px 8px;border-radius:4px;
font-size:11px;font-weight:600}
.badge-active{background:#238636;color:white}
.badge-pending{background:#9e6a03;color:white}
.badge-suspended{background:#9a3412;color:white}
.badge-banned{background:#da3633;color:white}
.badge-owner{background:#a371f7;color:white}
.badge-tester{background:#f0883e;color:white}
.badge-support{background:#58a6ff;color:white}
.badge-veteran{background:#db61a2;color:white}
.badge-member{background:#484f58;color:white}
.badge-free{background:#30363d;color:#8b949e}
.badge-pro{background:#1f6feb;color:white}
.badge-ultra{background:#8957e5;color:white}
footer{margin-top:32px;text-align:center;color:#484f58;font-size:12px}
</style></head><body>
<header><h1>🎮 Toolvia Panel</h1>
<a class="logout" href="/panel/logout">Çıkış</a></header>
<div class="grid">
<div class="stat"><div class="stat-label">Toplam Kullanıcı</div>
<div class="stat-value">{{ stats.total_users }}</div></div>
<div class="stat"><div class="stat-label">Aktif</div>
<div class="stat-value">{{ stats.active }}</div></div>
<div class="stat"><div class="stat-label">Bekleyen</div>
<div class="stat-value">{{ stats.pending }}</div></div>
<div class="stat"><div class="stat-label">İndirmeler</div>
<div class="stat-value">{{ stats.downloads }}</div>
<div class="stat-sub">{{ stats.downloads_done }} tamamlandı</div></div>
<div class="stat"><div class="stat-label">Açık Ticket</div>
<div class="stat-value">{{ stats.open_tickets }}</div></div>
<div class="stat"><div class="stat-label">Ort. Puan</div>
<div class="stat-value">{{ stats.avg_rating or "—" }}</div>
<div class="stat-sub">{{ stats.ratings_count }} değerlendirme</div></div>
<div class="stat"><div class="stat-label">Ort. SLA</div>
<div class="stat-value" style="font-size:20px">{{ stats.sla }}</div></div>
<div class="stat"><div class="stat-label">Girişler</div>
<div class="stat-value">{{ stats.logins }}</div></div>
</div>
<h2>👥 Kullanıcılar</h2>
<table><thead><tr>
<th>Kullanıcı</th><th>Discord ID</th><th>Paket</th><th>Durum</th>
<th>Rol</th><th>İndirme</th><th>Kayıt</th>
</tr></thead><tbody>
{% for u in users %}
<tr>
<td><strong>{{ u.username }}</strong></td>
<td style="color:#8b949e">{{ u.discord_id or "—" }}</td>
<td><span class="badge badge-{{ u.plan }}">{{ u.plan_label }}</span></td>
<td><span class="badge badge-{{ u.status }}">{{ u.status }}</span></td>
<td><span class="badge badge-{{ u.role }}">{{ u.role }}</span></td>
<td>{{ u.used_downloads }}/{{ u.download_limit or "∞" }}</td>
<td style="color:#8b949e">{{ u.created_at[:10] }}</td>
</tr>
{% endfor %}
</tbody></table>
<h2>🎫 Son Ticketlar</h2>
<table><thead><tr>
<th>Kanal</th><th>Kategori</th><th>Açan</th><th>Durum</th>
<th>Puan</th><th>Açılış</th>
</tr></thead><tbody>
{% for t in tickets %}
<tr>
<td>#{{ t.name or t.channel_id }}</td>
<td>{{ t.category_label }}</td>
<td>{{ t.opener_name or "—" }}</td>
<td>{% if t.closed %}<span class="badge badge-banned">Kapalı</span>
{% else %}<span class="badge badge-active">Açık</span>{% endif %}</td>
<td>{{ t.rating or "—" }}{% if t.rating %} ⭐{% endif %}</td>
<td style="color:#8b949e">{{ t.opened_at[:16] }}</td>
</tr>
{% endfor %}
</tbody></table>
<footer>Toolvia Bot • {{ now }}</footer>
</body></html>"""


@flask_app.route("/")
def index():
    return redirect("/panel")


@flask_app.route("/panel", methods=["GET", "POST"])
def panel():
    if request.method == "POST":
        if request.form.get("password") == PANEL_PASSWORD:
            session["panel_owner"] = True
            return redirect("/panel")
        return render_template_string(LOGIN_HTML, error="Şifre hatalı")
    if not _panel_auth():
        return render_template_string(LOGIN_HTML, error=None)
    stats = _panel_stats()
    return render_template_string(
        DASHBOARD_HTML, stats=stats, users=stats["users"],
        tickets=stats["tickets_recent"],
        now=datetime.now().strftime("%d.%m.%Y %H:%M"))


@flask_app.route("/panel/logout")
def panel_logout():
    session.pop("panel_owner", None)
    return redirect("/panel")


def _panel_stats():
    users = sorted(DB["users"].values(),
                   key=lambda u: u.get("created_at", ""), reverse=True)
    statuses = {}
    for u in users:
        statuses[u.get("status", "?")] = \
            statuses.get(u.get("status", "?"), 0) + 1
    ts = _ticket_stats()
    recent_tickets = []
    for cid, t in sorted(DB.get("tickets", {}).items(),
                         key=lambda kv: kv[1].get("opened_at", ""),
                         reverse=True)[:15]:
        recent_tickets.append({
            "channel_id": cid, "name": t.get("channel_name", ""),
            "category_label": CATEGORY_LABELS.get(t.get("category"),
                                                  t.get("category", "?")),
            "opener_name": t.get("opener_name", ""),
            "closed": t.get("closed", False),
            "rating": t.get("rating"),
            "opened_at": t.get("opened_at", ""),
        })
    return {
        "total_users": len(users),
        "active": statuses.get("active", 0),
        "pending": statuses.get("pending", 0),
        "downloads": DB["counters"].get("downloads_started", 0),
        "downloads_done": DB["counters"].get("downloads_done", 0),
        "logins": DB["counters"].get("logins", 0),
        "open_tickets": ts["open"],
        "avg_rating": ts["avg_rating"],
        "ratings_count": ts["ratings_count"],
        "sla": _format_sla(ts["sla_seconds"]),
        "users": [_public_user(u) for u in users[:100]],
        "tickets_recent": recent_tickets,
    }


def run_flask():
    port = int(os.environ.get("PORT", 8080))
    try:
        flask_app.run(host="0.0.0.0", port=port, threaded=True,
                      use_reloader=False)
    except OSError as exc:
        log.error("Flask başlatılamadı: %s", exc)


intents = discord.Intents.default()
intents.members = True
intents.message_content = True
bot = discord.Client(intents=intents)
tree = app_commands.CommandTree(bot)


def requires(*roles):
    async def predicate(interaction: discord.Interaction) -> bool:
        if SETUP_USER_ID and interaction.user.id == SETUP_USER_ID:
            return True
        if interaction.guild is None:
            return False
        names = {r.name.lower() for r in
                 getattr(interaction.user, "roles", [])}
        return bool(names & {r.lower() for r in roles})
    return app_commands.check(predicate)


def member_line(user):
    pub = _public_user(user)
    return (f"`{pub['username']}` | {pub['plan_label']} | "
            f"{STATUS_LABELS.get(pub['status'], pub['status'])} | "
            f"{ROLE_LABELS.get(pub['role'], 'Üye')} | "
            f"{pub['used_downloads']}/{pub['download_limit'] or '∞'}")


async def reply(interaction: discord.Interaction, content="", embed=None):
    await interaction.response.send_message(content=content, embed=embed,
                                            ephemeral=True)


async def fail(interaction: discord.Interaction, message):
    embed = discord.Embed(title="İşlem tamamlanamadı", description=message,
                          color=TV_RED)
    await reply(interaction, embed=embed)


async def ok(interaction: discord.Interaction, title, message):
    embed = discord.Embed(title=title, description=message, color=TV_GREEN)
    await reply(interaction, embed=embed)


async def _ensure_channel(guild, name, category, ch_type, overwrites):
    if ch_type == "voice":
        existing = discord.utils.get(category.voice_channels, name=name)
    else:
        existing = discord.utils.get(category.text_channels, name=name)
    if existing is not None:
        return existing
    if ch_type == "voice":
        return await guild.create_voice_channel(
            name, category=category, overwrites=overwrites,
            reason="Toolvia kurulum")
    return await guild.create_text_channel(
        name, category=category, overwrites=overwrites,
        reason="Toolvia kurulum")


async def _post_once(channel, content=None, embed=None, view=None):
    try:
        async for _ in channel.history(limit=1):
            return
    except discord.HTTPException:
        return
    try:
        await channel.send(content=content, embed=embed, view=view)
    except discord.HTTPException:
        pass


async def _setup_server(guild, setup_user_id):
    created = []
    roles = {}
    role_colors = {OWNER_ROLE: 0xE74C3C, TESTER_ROLE: 0xF39C12,
                   SUPPORT_ROLE: 0x3498DB, VETERAN_ROLE: 0x9B59B6,
                   MEMBER_ROLE: 0x95A5A6}
    for name in ALL_ROLES:
        role = discord.utils.get(guild.roles, name=name)
        if role is None:
            role = await guild.create_role(
                name=name, color=role_colors[name],
                reason="Toolvia kurulum")
            created.append(f"`{name}` rolü")
        roles[name] = role

    setup_member = guild.get_member(setup_user_id)
    if setup_member and roles[OWNER_ROLE] not in setup_member.roles:
        await setup_member.add_roles(roles[OWNER_ROLE],
                                     reason="Toolvia kurulum")
        created.append(f"{setup_member.name} → Owner")

    def _owner_only():
        return {
            guild.default_role: discord.PermissionOverwrite(
                view_channel=False),
            roles[OWNER_ROLE]: discord.PermissionOverwrite(
                view_channel=True, send_messages=True),
            guild.me: discord.PermissionOverwrite(
                view_channel=True, send_messages=True),
        }

    def _staff_only():
        o = {guild.default_role: discord.PermissionOverwrite(
                view_channel=False),
             guild.me: discord.PermissionOverwrite(
                view_channel=True, send_messages=True)}
        for r in (OWNER_ROLE, SUPPORT_ROLE, TESTER_ROLE):
            o[roles[r]] = discord.PermissionOverwrite(
                view_channel=True, send_messages=True,
                read_message_history=True)
        return o

    def _announce_only():
        o = {guild.default_role: discord.PermissionOverwrite(
                view_channel=True, send_messages=False,
                read_message_history=True),
             guild.me: discord.PermissionOverwrite(
                view_channel=True, send_messages=True)}
        for r in (OWNER_ROLE, SUPPORT_ROLE, TESTER_ROLE):
            o[roles[r]] = discord.PermissionOverwrite(
                view_channel=True, send_messages=True,
                read_message_history=True)
        return o

    def _public():
        return {
            guild.default_role: discord.PermissionOverwrite(
                view_channel=True, send_messages=True,
                read_message_history=True),
            guild.me: discord.PermissionOverwrite(
                view_channel=True, send_messages=True),
        }

    cat_specs = [
        ("BİLGİLENDİRME", _announce_only),
        ("TOPLULUK", _public),
        ("DESTEK", _public),
        ("EKİP", _staff_only),
        ("YÖNETİM", _owner_only),
    ]
    cats = {}
    for cat_name, fn in cat_specs:
        cat = discord.utils.get(guild.categories, name=cat_name)
        if cat is None:
            cat = await guild.create_category(
                cat_name, overwrites=fn(), reason="Toolvia kurulum")
            created.append(f"`{cat_name}` kategorisi")
        cats[cat_name] = cat

    channel_specs = [
        ("duyurular", "BİLGİLENDİRME", "text", _announce_only),
        ("kurallar", "BİLGİLENDİRME", "text", _announce_only),
        ("hos-geldin", "BİLGİLENDİRME", "text", _announce_only),
        ("sohbet", "TOPLULUK", "text", _public),
        ("medya", "TOPLULUK", "text", _public),
        ("Genel Sohbet", "TOPLULUK", "voice", _public),
        ("ticket-panel", "DESTEK", "text", _public),
        ("ekip-sohbet", "EKİP", "text", _staff_only),
        ("ticket-notlar", "EKİP", "text", _staff_only),
        (DB_CHANNEL_NAME, "YÖNETİM", "text", _owner_only),
        (LOG_CHANNEL_NAME, "YÖNETİM", "text", _owner_only),
        ("audit-log", "YÖNETİM", "text", _owner_only),
        ("ticket-transcripts", "YÖNETİM", "text", _owner_only),
        ("ticket-ratings", "YÖNETİM", "text", _owner_only),
    ]
    channels = {}
    for name, cat_name, ch_type, fn in channel_specs:
        ch = await _ensure_channel(guild, name, cats[cat_name], ch_type, fn())
        channels[name] = ch

    if "kurallar" in channels:
        embed = discord.Embed(description=RULES_TEXT, color=TV_BLUE)
        await _post_once(channels["kurallar"], embed=embed)

    if "hos-geldin" in channels:
        kurallar_ch = channels.get("kurallar")
        panel_ch = channels.get("ticket-panel")
        desc = ("Sunucumuza katıldığın için teşekkürler!\n"
                "Kuralları okumayı unutma")
        if kurallar_ch:
            desc += f": {kurallar_ch.mention}"
        desc += "\n"
        if panel_ch:
            desc += f"Destek için: {panel_ch.mention}"
        embed = discord.Embed(
            title="🎮 Toolvia'ya Hoş Geldin!",
            description=desc, color=TV_BLUE)
        await _post_once(channels["hos-geldin"], embed=embed)

    if "ticket-panel" in channels:
        embed = discord.Embed(
            title="🎫 Toolvia Destek Sistemi",
            description=("Aşağıdaki butona tıklayarak ticket açabilirsiniz.\n"
                         "Ekibimiz en kısa sürede ilgilenecektir.\n\n"
                         "**Kurallar:**\n"
                         "• Kişi başı en fazla 1 açık ticket\n"
                         "• 24 saat cevap yoksa uyarı, 48 saatte kapatma\n"
                         "• Kapatınca 5 yıldız üzerinden puanlayabilirsiniz"),
            color=TV_BLUE)
        try:
            has_any = False
            async for _ in channels["ticket-panel"].history(limit=1):
                has_any = True
                break
            if not has_any:
                await channels["ticket-panel"].send(
                    embed=embed, view=TicketPanelView())
        except discord.HTTPException:
            pass

    return channels, cats, created


@tree.command(name="toolvia-setup",
              description="Sunucuyu Toolvia için tamamen hazırlar.")
async def toolvia_setup(interaction: discord.Interaction):
    if SETUP_USER_ID and interaction.user.id != SETUP_USER_ID:
        return await fail(interaction,
                          "Bu komutu yalnızca yetkili çalıştırabilir.")
    if interaction.guild is None:
        return await fail(interaction, "Bu komut sunucuda çalışır.")
    await interaction.response.defer(ephemeral=True, thinking=True)
    guild = interaction.guild
    try:
        channels, cats, created = await _setup_server(
            guild, interaction.user.id)
    except discord.Forbidden:
        return await interaction.followup.send(
            "❌ İzin yok — botun `Yönetici` yetkisi olmalı.",
            ephemeral=True)
    except discord.HTTPException as exc:
        return await interaction.followup.send(
            f"❌ Kurulum hatası: {exc}", ephemeral=True)

    global _db_channel, _log_channel, _transcript_channel
    global _rating_channel, _audit_channel, _ticket_notes_channel
    global _member_role

    _db_channel = channels.get(DB_CHANNEL_NAME)
    _log_channel = channels.get(LOG_CHANNEL_NAME)
    _transcript_channel = channels.get("ticket-transcripts")
    _rating_channel = channels.get("ticket-ratings")
    _audit_channel = channels.get("audit-log")
    _ticket_notes_channel = channels.get("ticket-notlar")
    _member_role = discord.utils.get(guild.roles, name=MEMBER_ROLE)

    _chunk_msgs.clear()
    await load_db()
    await save_db()

    if GUILD_ID:
        try:
            synced = await tree.sync(guild=discord.Object(id=GUILD_ID))
            created.append(f"{len(synced)} komut senkronlandı")
        except discord.HTTPException as exc:
            created.append(f"komut senkronu hata: {exc}")

    embed = discord.Embed(title="✅ Toolvia kurulumu tamam", color=TV_GREEN)
    embed.description = (
        f"**Roller:** {', '.join(ALL_ROLES)}\n"
        f"**Kategoriler:** 5 adet oluşturuldu\n"
        f"**Kanallar:** 14 kanal + ticket sistemi hazır\n"
        f"**Panel:** `/panel` (Owner şifresi ile)\n"
        f"**DB:** {DB_CHANNEL_NAME} • {DB_READY and 'hazır' or 'hata'}")
    embed.add_field(name="Yapılanlar",
                    value="\n".join(created) or "Her şey hazırdı",
                    inline=False)
    await interaction.followup.send(embed=embed, ephemeral=True)
    await _send_log_async(f"Kurulum tamamlandı: {interaction.user.name}")
    await _send_audit_async(f"SETUP: {interaction.user.name} "
                            f"({interaction.user.id})")


@tree.command(name="kullanici-ekle",
              description="Kayıtlı kullanıcıyı onaylar ve paket atar.")
@app_commands.describe(kullanici="Kullanıcı adı", paket="Paket")
@app_commands.choices(paket=PLAN_CHOICES)
@requires(TESTER_ROLE)
async def add_user(interaction: discord.Interaction, kullanici: str,
                   paket: app_commands.Choice[str]):
    target = find_user(kullanici)
    if target is None:
        return await fail(interaction, "Kullanıcı bulunamadı.")
    target["status"] = "active"
    target["plan"] = paket.value
    _schedule_save()
    await ok(interaction, "Kullanıcı onaylandı",
             f"`{target['username']}` → {PLANS[paket.value]['label']} "
             f"(limit {PLANS[paket.value]['limit']})")
    await _send_log_async(f"Onay: `{target['username']}` → {paket.value}")
    await _send_audit_async(f"APPROVE: {interaction.user.name} → "
                            f"{target['username']} ({paket.value})")


@tree.command(name="kullanici-sil",
              description="Kullanıcıyı tamamen siler.")
@app_commands.describe(kullanici="Kullanıcı adı")
@requires(OWNER_ROLE)
async def del_user(interaction: discord.Interaction, kullanici: str):
    key = _key(kullanici)
    if key not in DB["users"]:
        return await fail(interaction, "Kullanıcı bulunamadı.")
    DB["users"].pop(key)
    _schedule_save()
    await ok(interaction, "Kullanıcı silindi", f"`{kullanici}` kaldırıldı.")
    await _send_log_async(f"Silindi: `{kullanici}`")
    await _send_audit_async(f"DELETE_USER: {interaction.user.name} → "
                            f"{kullanici}")


@tree.command(name="askiya-al", description="Kullanıcıyı geçici durdurur.")
@app_commands.describe(kullanici="Kullanıcı adı")
@requires(TESTER_ROLE)
async def suspend_user(interaction: discord.Interaction, kullanici: str):
    target = find_user(kullanici)
    if target is None:
        return await fail(interaction, "Kullanıcı bulunamadı.")
    target["status"] = "suspended"
    _schedule_save()
    await ok(interaction, "Askıya alındı",
             f"`{target['username']}` durduruldu.")
    await _send_log_async(f"Askıya: `{target['username']}`")


@tree.command(name="aktiflestir", description="Askıdaki kullanıcıyı açar.")
@app_commands.describe(kullanici="Kullanıcı adı")
@requires(TESTER_ROLE)
async def activate_user(interaction: discord.Interaction, kullanici: str):
    target = find_user(kullanici)
    if target is None:
        return await fail(interaction, "Kullanıcı bulunamadı.")
    target["status"] = "active"
    _schedule_save()
    await ok(interaction, "Aktif", f"`{target['username']}` açıldı.")
    await _send_log_async(f"Aktif: `{target['username']}`")


@tree.command(name="ban", description="Kullanıcıyı engeller.")
@app_commands.describe(kullanici="Kullanıcı adı")
@requires(OWNER_ROLE)
async def ban_user(interaction: discord.Interaction, kullanici: str):
    target = find_user(kullanici)
    if target is None:
        return await fail(interaction, "Kullanıcı bulunamadı.")
    target["status"] = "banned"
    _schedule_save()
    await ok(interaction, "Engellendi",
             f"`{target['username']}` artık giriş yapamaz.")
    await _send_log_async(f"BAN: `{target['username']}`")
    await _send_audit_async(f"BAN: {interaction.user.name} → "
                            f"{target['username']}")


@tree.command(name="unban", description="Banı kaldırır.")
@app_commands.describe(kullanici="Kullanıcı adı")
@requires(OWNER_ROLE)
async def unban_user(interaction: discord.Interaction, kullanici: str):
    target = find_user(kullanici)
    if target is None:
        return await fail(interaction, "Kullanıcı bulunamadı.")
    target["status"] = "active"
    _schedule_save()
    await ok(interaction, "Ban kaldırıldı", f"`{target['username']}` açıldı.")
    await _send_log_async(f"UNBAN: `{target['username']}`")


@tree.command(name="paket-ver", description="Kullanıcı paketini değiştirir.")
@app_commands.describe(kullanici="Kullanıcı adı", paket="Yeni paket")
@app_commands.choices(paket=PLAN_CHOICES)
@requires(OWNER_ROLE)
async def set_plan(interaction: discord.Interaction, kullanici: str,
                   paket: app_commands.Choice[str]):
    target = find_user(kullanici)
    if target is None:
        return await fail(interaction, "Kullanıcı bulunamadı.")
    target["plan"] = paket.value
    target["used_downloads"] = 0
    _schedule_save()
    await ok(interaction, "Paket güncellendi",
             f"`{target['username']}` → {PLANS[paket.value]['label']} "
             f"(sayaç sıfırlandı)")
    await _send_log_async(f"Paket: `{target['username']}` → {paket.value}")


@tree.command(name="sifirla", description="İndirme sayacını sıfırlar.")
@app_commands.describe(kullanici="Kullanıcı adı")
@requires(TESTER_ROLE)
async def reset_counter(interaction: discord.Interaction, kullanici: str):
    target = find_user(kullanici)
    if target is None:
        return await fail(interaction, "Kullanıcı bulunamadı.")
    target["used_downloads"] = 0
    _schedule_save()
    await ok(interaction, "Sayaç sıfırlandı",
             f"`{target['username']}` indirme hakları yenilendi.")
    await _send_log_async(f"Sıfırla: `{target['username']}`")


async def _sync_discord_role(interaction: discord.Interaction, target,
                             role_name, add=True):
    guild_role = discord.utils.get(interaction.guild.roles, name=role_name)
    discord_id = target.get("discord_id")
    if not guild_role or not discord_id:
        return False
    try:
        member = interaction.guild.get_member(int(discord_id))
    except ValueError:
        return False
    if not member:
        return False
    try:
        if add and guild_role not in member.roles:
            await member.add_roles(guild_role, reason="Toolvia")
        elif not add and guild_role in member.roles:
            await member.remove_roles(guild_role, reason="Toolvia")
        return True
    except discord.HTTPException:
        return False


@tree.command(name="veteran-ver",
              description="Kullanıcıya Veteran rolü verir (Owner).")
@app_commands.describe(kullanici="Kullanıcı adı")
@requires(OWNER_ROLE)
async def grant_veteran(interaction: discord.Interaction, kullanici: str):
    target = find_user(kullanici)
    if target is None:
        return await fail(interaction, "Kullanıcı bulunamadı.")
    target["role"] = "veteran"
    _schedule_save()
    synced = await _sync_discord_role(interaction, target,
                                      VETERAN_ROLE, True)
    msg = f"`{target['username']}` → Veteran (sınırsız)"
    if not synced:
        msg += "\n(Discord rolü atanamadı)"
    await ok(interaction, "Veteran verildi", msg)
    await _send_log_async(f"Veteran: `{target['username']}`")
    await _send_audit_async(f"GRANT_VETERAN: {interaction.user.name} → "
                            f"{target['username']}")


@tree.command(name="veteran-al", description="Veteran rolünü kaldırır.")
@app_commands.describe(kullanici="Kullanıcı adı")
@requires(OWNER_ROLE)
async def revoke_veteran(interaction: discord.Interaction, kullanici: str):
    target = find_user(kullanici)
    if target is None:
        return await fail(interaction, "Kullanıcı bulunamadı.")
    target["role"] = "member"
    _schedule_save()
    await _sync_discord_role(interaction, target, VETERAN_ROLE, False)
    await ok(interaction, "Veteran kaldırıldı",
             f"`{target['username']}` normal üye.")
    await _send_log_async(f"Veteran alındı: `{target['username']}`")


@tree.command(name="yetki-ver", description="Tester/Support yetkisi verir.")
@app_commands.describe(kullanici="Kullanıcı adı", rol="Rol")
@app_commands.choices(rol=[
    app_commands.Choice(name="Tester", value=TESTER_ROLE),
    app_commands.Choice(name="Support", value=SUPPORT_ROLE),
])
@requires(OWNER_ROLE)
async def grant_role(interaction: discord.Interaction, kullanici: str,
                     rol: app_commands.Choice[str]):
    target = find_user(kullanici)
    if target is None:
        return await fail(interaction, "Kullanıcı bulunamadı.")
    target["role"] = rol.value.lower()
    _schedule_save()
    synced = await _sync_discord_role(interaction, target, rol.value, True)
    await ok(interaction, "Yetki verildi",
             f"`{target['username']}` → {rol.value}" +
             ("" if synced else "\n(Discord rolü atanamadı)"))
    await _send_log_async(f"Yetki: `{target['username']}` → {rol.value}")


@tree.command(name="yetki-al", description="Yetkiyi geri alır.")
@app_commands.describe(kullanici="Kullanıcı adı")
@requires(OWNER_ROLE)
async def revoke_role(interaction: discord.Interaction, kullanici: str):
    target = find_user(kullanici)
    if target is None:
        return await fail(interaction, "Kullanıcı bulunamadı.")
    old = target.get("role", "member")
    target["role"] = "member"
    _schedule_save()
    if old in ("tester", "support"):
        name = TESTER_ROLE if old == "tester" else SUPPORT_ROLE
        await _sync_discord_role(interaction, target, name, False)
    await ok(interaction, "Yetki kaldırıldı",
             f"`{target['username']}` artık üye.")
    await _send_log_async(f"Yetki alındı: `{target['username']}`")


@tree.command(name="kullanici-bilgi", description="Kullanıcı özetini göster.")
@app_commands.describe(kullanici="Kullanıcı adı")
@requires(OWNER_ROLE, TESTER_ROLE, SUPPORT_ROLE)
async def user_info(interaction: discord.Interaction, kullanici: str):
    target = find_user(kullanici)
    if target is None:
        return await fail(interaction, "Kullanıcı bulunamadı.")
    pub = _public_user(target)
    embed = discord.Embed(title=f"Kullanıcı: {pub['username']}",
                          color=TV_BLUE)
    embed.add_field(name="Durum",
                    value=STATUS_LABELS.get(pub["status"], pub["status"]))
    embed.add_field(name="Paket", value=pub["plan_label"])
    embed.add_field(name="Yetki",
                    value=ROLE_LABELS.get(pub["role"], pub["role"]))
    embed.add_field(name="İndirme",
                    value=f"{pub['used_downloads']} / "
                          f"{pub['download_limit'] or '∞'}")
    embed.add_field(name="Discord ID", value=pub["discord_id"] or "—")
    embed.add_field(name="Kayıt", value=(pub["created_at"] or "—")[:10])
    recent = list(target.get("downloads", []))[-5:]
    if recent:
        lines = [f"- {d.get('game', '?')} "
                 f"({STATUS_LABELS.get(d.get('status'), '?')})"
                 for d in reversed(recent)]
        embed.add_field(name="Son indirmeler", value="\n".join(lines),
                        inline=False)
    await reply(interaction, embed=embed)


@tree.command(name="kullanici-listesi", description="Tüm kullanıcılar.")
@requires(OWNER_ROLE, TESTER_ROLE, SUPPORT_ROLE)
async def user_list(interaction: discord.Interaction):
    users = sorted(DB["users"].values(),
                   key=lambda u: u.get("created_at", ""))
    if not users:
        return await ok(interaction, "Kullanıcılar", "Henüz yok.")
    lines = [member_line(u) for u in users[:25]]
    if len(users) > 25:
        lines.append(f"... ve {len(users) - 25} daha")
    embed = discord.Embed(title=f"Kullanıcılar ({len(users)})",
                          description="\n".join(lines), color=TV_BLUE)
    await reply(interaction, embed=embed)


@tree.command(name="istatistik", description="Sistem özeti.")
@requires(OWNER_ROLE, TESTER_ROLE, SUPPORT_ROLE)
async def stats_cmd(interaction: discord.Interaction):
    ts = _ticket_stats()
    c = DB["counters"]
    embed = discord.Embed(title="Toolvia İstatistik", color=TV_BLUE)
    embed.add_field(name="Kullanıcı", value=str(len(DB["users"])))
    embed.add_field(name="Girişler", value=str(c.get("logins", 0)))
    embed.add_field(name="Başlatılan indirme",
                    value=str(c.get("downloads_started", 0)))
    embed.add_field(name="Tamamlanan", value=str(c.get("downloads_done", 0)))
    embed.add_field(name="Açık ticket", value=str(ts["open"]))
    embed.add_field(name="Ort. SLA", value=_format_sla(ts["sla_seconds"]))
    embed.add_field(name="Ort. puan",
                    value=(f"{ts['avg_rating']} ⭐"
                           if ts["avg_rating"] else "—"))
    embed.add_field(name="Toplam ticket",
                    value=str(c.get("tickets_opened", 0)))
    await reply(interaction, embed=embed)


@tree.command(name="yardim", description="Bot komutlarını gösterir.")
async def yardim(interaction: discord.Interaction):
    embed = discord.Embed(
        title="🎫 Toolvia Bot — Komutlar",
        description="Sunucu yönetimi + ticket sistemi.",
        color=TV_BLUE)
    embed.add_field(name="🛠️ Kurulum",
                    value="`/toolvia-setup` — tüm sunucuyu hazırlar",
                    inline=False)
    embed.add_field(name="👥 Kullanıcı (Tester+)",
                    value="`/kullanici-ekle` `/askiya-al` `/aktiflestir` "
                          "`/sifirla`", inline=False)
    embed.add_field(name="👑 Owner",
                    value="`/kullanici-sil` `/ban` `/unban` `/paket-ver` "
                          "`/yetki-ver` `/yetki-al` `/veteran-ver` "
                          "`/veteran-al`", inline=False)
    embed.add_field(name="📊 Bilgi",
                    value="`/kullanici-bilgi` `/kullanici-listesi` "
                          "`/istatistik`", inline=False)
    embed.add_field(name="🎫 Ticket",
                    value="`/ticket-panel` — panel gönderir\n"
                          "`/ticket-ekle` `/ticket-cikar` — kişi ekle/çıkar\n"
                          "`/not` `/notlar` — iç notlar", inline=False)
    embed.add_field(name="🌐 Web Panel",
                    value="`/panel` — Owner şifresi ile giriş",
                    inline=False)
    await reply(interaction, embed=embed)


class TicketPanelView(discord.ui.View):
    def __init__(self):
        super().__init__(timeout=None)

    @discord.ui.button(label="Ticket Aç", style=discord.ButtonStyle.primary,
                       emoji="🎫", custom_id="toolvia:ticket:open")
    async def open_btn(self, interaction: discord.Interaction,
                       button: discord.ui.Button):
        open_count = sum(1 for t in DB.get("tickets", {}).values()
                         if not t.get("closed") and
                         t.get("opener_id") == interaction.user.id)
        if open_count >= TICKET_LIMIT:
            return await interaction.response.send_message(
                f"❌ Zaten {open_count} açık ticketınız var.",
                ephemeral=True)
        embed = discord.Embed(
            title="Kategori Seçin",
            description="Hangi konuda yardım istiyorsunuz?",
            color=TV_BLUE)
        await interaction.response.send_message(
            embed=embed, view=TicketCategorySelect(), ephemeral=True)


class TicketCategorySelect(discord.ui.View):
    def __init__(self):
        super().__init__(timeout=180)

    @discord.ui.select(
        placeholder="Kategori seçin...",
        custom_id="toolvia:ticket:cat",
        options=[
            discord.SelectOption(label="Destek", value="destek",
                                 emoji="🛠️", description="Teknik destek"),
            discord.SelectOption(label="Şikayet", value="sikayet",
                                 emoji="⚠️", description="Şikayet"),
            discord.SelectOption(label="Öneri", value="oneri",
                                 emoji="💡", description="Öneri"),
            discord.SelectOption(label="Diğer", value="diger",
                                 emoji="📝", description="Diğer"),
        ])
    async def select_cat(self, interaction: discord.Interaction,
                         select: discord.ui.Select):
        await interaction.response.defer(ephemeral=True, thinking=True)
        try:
            channel = await _create_ticket(
                interaction.guild, interaction.user, select.values[0])
            await interaction.followup.send(
                f"✅ Ticket açıldı: {channel.mention}", ephemeral=True)
        except ValueError as exc:
            await interaction.followup.send(f"❌ {exc}", ephemeral=True)
        except discord.HTTPException as exc:
            log.warning("ticket: %s", exc)
            await interaction.followup.send(
                "❌ Ticket oluşturulamadı.", ephemeral=True)


class TicketCloseView(discord.ui.View):
    def __init__(self):
        super().__init__(timeout=None)

    @discord.ui.button(label="Ticket'ı Kapat",
                       style=discord.ButtonStyle.danger,
                       emoji="🔒", custom_id="toolvia:ticket:close")
    async def close_btn(self, interaction: discord.Interaction,
                        button: discord.ui.Button):
        channel_id = str(interaction.channel_id)
        ticket = DB.get("tickets", {}).get(channel_id)
        if not ticket or ticket.get("closed"):
            return await interaction.response.send_message(
                "❌ Bu ticket zaten kapalı.", ephemeral=True)
        allowed = bool(SETUP_USER_ID and interaction.user.id == SETUP_USER_ID)
        if not allowed:
            perms = getattr(interaction.user, "guild_permissions", None)
            if perms and perms.manage_channels:
                allowed = True
        if not allowed:
            names = {r.name.lower()
                     for r in getattr(interaction.user, "roles", [])}
            allowed = bool(names & {OWNER_ROLE.lower(), SUPPORT_ROLE.lower(),
                                    TESTER_ROLE.lower()})
        if not allowed:
            return await interaction.response.send_message(
                "❌ Bu ticketı kapatma yetkiniz yok.", ephemeral=True)
        await interaction.response.send_message(
            "🔒 Ticket kapatılıyor... 5 saniye içinde silinecek.")
        await _close_ticket(interaction.channel, "manual",
                            closer=interaction.user)


async def _ensure_ticket_category(guild):
    cat = discord.utils.get(guild.categories, name="DESTEK")
    if cat is not None:
        return cat
    return await guild.create_category(
        "DESTEK",
        overwrites={guild.default_role: discord.PermissionOverwrite(
            view_channel=True, send_messages=False,
            read_message_history=True)},
        reason="Toolvia ticket")


async def _create_ticket(guild, user, category):
    open_count = sum(1 for t in DB.get("tickets", {}).values()
                     if not t.get("closed") and
                     t.get("opener_id") == user.id)
    if open_count >= TICKET_LIMIT:
        raise ValueError(f"Zaten {open_count} açık ticketınız var.")

    cat = await _ensure_ticket_category(guild)
    overwrites = {
        guild.default_role: discord.PermissionOverwrite(view_channel=False),
        user: discord.PermissionOverwrite(
            view_channel=True, send_messages=True,
            read_message_history=True, attach_files=True),
        guild.me: discord.PermissionOverwrite(
            view_channel=True, send_messages=True, manage_channels=True),
    }
    for role_name in (OWNER_ROLE, SUPPORT_ROLE, TESTER_ROLE):
        role = discord.utils.get(guild.roles, name=role_name)
        if role:
            overwrites[role] = discord.PermissionOverwrite(
                view_channel=True, send_messages=True,
                read_message_history=True, manage_messages=True)

    name = f"ticket-{user.name.lower()[:15]}"
    channel = await guild.create_text_channel(
        name, category=cat, overwrites=overwrites,
        reason=f"Toolvia ticket: {category}")

    ts = _ticket_stats()
    sla_text = (_format_sla(ts["sla_seconds"]) if ts["sla_seconds"]
                else "henüz veri yok")
    embed = discord.Embed(
        title="🎫 Ticket Açıldı",
        description=(f"Merhaba {user.mention}!\n"
                     f"**Kategori:** "
                     f"{CATEGORY_LABELS.get(category, category)}\n"
                     f"**Ortalama yanıt süresi:** {sla_text}\n\n"
                     f"Ekibimiz en kısa sürede ilgilenecek."),
        color=TV_BLUE)
    embed.set_footer(
        text=f"Kanal: {channel.id} | /not ile iç not eklenebilir")
    try:
        first_msg = await channel.send(content=user.mention, embed=embed,
                                       view=TicketCloseView())
    except discord.HTTPException:
        first_msg = None

    DB["tickets"][str(channel.id)] = {
        "channel_id": channel.id,
        "channel_name": name,
        "opener_id": user.id,
        "opener_name": str(user),
        "category": category,
        "opened_at": _now(),
        "first_response_at": None,
        "closed": False,
        "closed_at": None,
        "closed_by": None,
        "warned": False,
        "rating": None,
        "rated_at": None,
        "notes": [],
        "first_message_id": first_msg.id if first_msg else None,
    }
    DB["counters"]["tickets_opened"] = \
        DB["counters"].get("tickets_opened", 0) + 1
    _schedule_save()
    await _send_log_async(f"Ticket açıldı: {channel.mention} "
                          f"({user.name}, {category})")
    return channel


def _ticket_notes_ping(ticket, author, note):
    if _ticket_notes_channel is None:
        return
    embed = discord.Embed(
        title="📝 İç Not",
        description=note,
        color=TV_BLUE,
        timestamp=datetime.now(timezone.utc))
    embed.add_field(name="Ticket", value=ticket.get("channel_name", "?"),
                    inline=True)
    embed.add_field(name="Yazan", value=str(author), inline=True)
    embed.add_field(name="Açan", value=ticket.get("opener_name", "?"),
                    inline=True)
    try:
        asyncio.run_coroutine_threadsafe(
            _ticket_notes_channel.send(embed=embed), _main_loop)
    except RuntimeError:
        pass


@tree.command(name="ticket-ekle", description="Ticket'a kişi ekler.")
@app_commands.describe(kisi="Eklenecek kişi")
@requires(OWNER_ROLE, SUPPORT_ROLE, TESTER_ROLE)
async def ticket_add(interaction: discord.Interaction,
                     kisi: discord.Member):
    tid = str(interaction.channel_id)
    ticket = DB.get("tickets", {}).get(tid)
    if not ticket or ticket.get("closed"):
        return await fail(interaction, "Bu kanal bir ticket değil.")
    try:
        await interaction.channel.set_permissions(
            kisi, view_channel=True, send_messages=True,
            read_message_history=True)
    except discord.HTTPException:
        return await fail(interaction, "İzin verilemedi.")
    await reply(interaction, f"✅ {kisi.mention} ticket'a eklendi.")
    await _send_log_async(f"Ticket'a eklendi: {kisi.name} → "
                          f"{ticket.get('channel_name')}")


@tree.command(name="ticket-cikar", description="Ticket'tan kişi çıkarır.")
@app_commands.describe(kisi="Çıkarılacak kişi")
@requires(OWNER_ROLE, SUPPORT_ROLE, TESTER_ROLE)
async def ticket_remove(interaction: discord.Interaction,
                        kisi: discord.Member):
    tid = str(interaction.channel_id)
    ticket = DB.get("tickets", {}).get(tid)
    if not ticket or ticket.get("closed"):
        return await fail(interaction, "Bu kanal bir ticket değil.")
    try:
        await interaction.channel.set_permissions(kisi, overwrite=None)
    except discord.HTTPException:
        return await fail(interaction, "İzin kaldırılamadı.")
    await reply(interaction, f"✅ {kisi.mention} ticket'tan çıkarıldı.")


@tree.command(name="not",
              description="Ticket'a iç not ekler (sadece ekip).")
@app_commands.describe(metin="Not içeriği")
@requires(OWNER_ROLE, SUPPORT_ROLE, TESTER_ROLE)
async def ticket_note(interaction: discord.Interaction, metin: str):
    tid = str(interaction.channel_id)
    ticket = DB.get("tickets", {}).get(tid)
    if not ticket or ticket.get("closed"):
        return await fail(interaction, "Bu kanal bir ticket değil.")
    metin = metin.strip()[:500]
    if not metin:
        return await fail(interaction, "Not boş olamaz.")
    ticket.setdefault("notes", []).append({
        "text": metin, "author": str(interaction.user),
        "author_id": interaction.user.id, "at": _now()})
    _schedule_save()
    await reply(interaction, "✅ Not eklendi (sadece ekip görür).")
    _ticket_notes_ping(ticket, interaction.user, metin)


@tree.command(name="notlar",
              description="Ticket'ın iç notlarını gösterir.")
@requires(OWNER_ROLE, SUPPORT_ROLE, TESTER_ROLE)
async def ticket_notes(interaction: discord.Interaction):
    tid = str(interaction.channel_id)
    ticket = DB.get("tickets", {}).get(tid)
    if not ticket or ticket.get("closed"):
        return await fail(interaction, "Bu kanal bir ticket değil.")
    notes = ticket.get("notes", [])
    if not notes:
        return await reply(interaction, "Bu ticket'ta not yok.")
    embed = discord.Embed(title="📝 İç Notlar", color=TV_BLUE)
    for i, n in enumerate(notes[-10:], 1):
        embed.add_field(
            name=f"{i}. {n.get('author', '?')}",
            value=f"{n.get('text', '')}\n`{n.get('at', '')[:16]}`",
            inline=False)
    await reply(interaction, embed=embed)


async def _close_ticket(channel, reason, closer=None):
    tid = str(channel.id)
    ticket = DB.get("tickets", {}).get(tid)
    if not ticket:
        try:
            await channel.delete(reason="Toolvia")
        except discord.HTTPException:
            pass
        return
    if ticket.get("closed"):
        return
    ticket["closed"] = True
    ticket["closed_at"] = _now()
    ticket["closed_by"] = str(closer) if closer else "auto"
    ticket["close_reason"] = reason
    DB["counters"]["tickets_closed"] = \
        DB["counters"].get("tickets_closed", 0) + 1
    _schedule_save()

    try:
        transcript_bytes = await _build_transcript(channel, ticket)
        if _transcript_channel and transcript_bytes:
            fname = f"transcript-{channel.name}.html"
            await _transcript_channel.send(
                content=f"📄 Ticket kapandı: `{channel.name}` ({reason})",
                file=discord.File(io.BytesIO(transcript_bytes), fname))
    except Exception as exc:
        log.warning("transcript: %s", exc)

    opener_id = ticket.get("opener_id")
    if opener_id:
        try:
            opener = bot.get_user(opener_id)
            if opener is None:
                opener = await bot.fetch_user(opener_id)
            if opener:
                embed = discord.Embed(
                    title="🎫 Ticket'ınız Kapatıldı",
                    description=(
                        f"**Kategori:** "
                        f"{CATEGORY_LABELS.get(ticket.get('category'), '?')}\n"
                        f"**Kapanış:** {reason}\n\n"
                        f"Deneyiminizi 1-5 yıldız ile "
                        f"değerlendirir misiniz?"),
                    color=TV_BLUE)
                await opener.send(
                    embed=embed, view=_build_rating_view(channel.id))
        except discord.HTTPException:
            pass

    await _send_log_async(
        f"Ticket kapatıldı: `{channel.name}` ({reason})")
    try:
        await channel.delete(reason=f"Toolvia ticket: {reason}")
    except discord.HTTPException:
        pass


async def _build_transcript(channel, ticket):
    try:
        messages = []
        async for m in channel.history(limit=2000, oldest_first=True):
            messages.append(m)
    except discord.HTTPException:
        return None

    def esc(s):
        return html.escape(s or "")

    rows = []
    for m in messages:
        content = esc(m.content).replace("\n", "<br>")
        atts = ""
        if m.attachments:
            links = [f'<a href="{esc(a.url)}" target="_blank">'
                     f'{esc(a.filename)}</a>' for a in m.attachments]
            atts = '<div class="att">📎 ' + " · ".join(links) + "</div>"
        bot_tag = " 🤖" if m.author.bot else ""
        rows.append(
            f'<div class="msg"><div class="meta">'
            f'<b>{esc(str(m.author))}{bot_tag}</b> '
            f'<span>{m.created_at.strftime("%d.%m.%Y %H:%M")}</span>'
            f'</div><div class="content">{content}{atts}</div></div>')

    notes_html = ""
    if ticket.get("notes"):
        notes_html = '<h2>📝 İç Notlar</h2>'
        for n in ticket["notes"]:
            notes_html += (
                f'<div class="note"><b>{esc(n.get("author", "?"))}</b> '
                f'<span>{esc(n.get("at", "")[:16])}</span>'
                f'<p>{esc(n.get("text", ""))}</p></div>')

    doc = f"""<!DOCTYPE html><html lang="tr"><head>
<meta charset="utf-8"><title>Transcript — {esc(channel.name)}</title>
<style>
body{{font-family:system-ui,sans-serif;background:#0d1117;color:#e6edf3;
padding:24px;max-width:960px;margin:0 auto}}
h1{{color:#66c0f4;border-bottom:1px solid #30363d;padding-bottom:12px}}
h2{{color:#66c0f4;margin-top:32px}}
.meta-info{{background:#161b22;border:1px solid #30363d;border-radius:8px;
padding:16px;margin:16px 0;font-size:14px;color:#8b949e}}
.msg{{background:#161b22;border:1px solid #21262d;border-radius:6px;
padding:12px;margin:8px 0}}
.msg .meta{{font-size:12px;color:#8b949e;margin-bottom:4px}}
.msg .meta b{{color:#66c0f4}}
.msg .content{{color:#e6edf3;font-size:14px;line-height:1.5}}
.att{{margin-top:6px;font-size:13px}}
.att a{{color:#58a6ff}}
.note{{background:#1c2128;border-left:3px solid #f0883e;
padding:10px;margin:8px 0;border-radius:4px}}
.note span{{color:#8b949e;font-size:12px;margin-left:8px}}
footer{{margin-top:32px;text-align:center;color:#484f58;font-size:12px}}
</style></head><body>
<h1>📄 Ticket Transcript — {esc(channel.name)}</h1>
<div class="meta-info">
<b>Kategori:</b> {esc(CATEGORY_LABELS.get(ticket.get("category"), "?"))}<br>
<b>Açan:</b> {esc(ticket.get("opener_name", "?"))}<br>
<b>Açılış:</b> {esc(ticket.get("opened_at", "")[:16])}<br>
<b>Kapanış:</b> {esc(ticket.get("closed_at") or "")[:16]}<br>
<b>Kapatan:</b> {esc(ticket.get("closed_by", "?"))}<br>
<b>Sebep:</b> {esc(ticket.get("close_reason", "?"))}<br>
<b>Mesaj sayısı:</b> {len(messages)}
</div>
<h2>💬 Mesajlar</h2>
{''.join(rows) if rows else '<p><em>Mesaj yok.</em></p>'}
{notes_html}
<footer>Toolvia Bot • {datetime.now().strftime("%d.%m.%Y %H:%M")}</footer>
</body></html>"""
    return doc.encode("utf-8")


def _build_rating_view(channel_id):
    view = discord.ui.View(timeout=7 * 86400)
    for score, emoji in [(1, "1️⃣"), (2, "2️⃣"), (3, "3️⃣"),
                         (4, "4️⃣"), (5, "5️⃣")]:
        btn = discord.ui.Button(
            label=str(score), emoji=emoji,
            style=discord.ButtonStyle.secondary,
            custom_id=f"toolvia:rate:{channel_id}:{score}")
        view.add_item(btn)
    return view


async def _handle_rating(interaction, channel_id, score):
    tid = str(channel_id)
    ticket = DB.get("tickets", {}).get(tid)
    if not ticket:
        return await interaction.response.send_message(
            "Ticket bulunamadı.", ephemeral=True)
    if ticket.get("rating") is not None:
        return await interaction.response.send_message(
            f"Zaten puanladınız: {ticket['rating']} ⭐", ephemeral=True)
    ticket["rating"] = score
    ticket["rated_at"] = _now()
    _schedule_save()
    stars = "⭐" * score
    await interaction.response.send_message(
        f"Teşekkürler! Puanınız: {stars} ({score}/5)", ephemeral=True)
    if _rating_channel:
        try:
            embed = discord.Embed(
                title="⭐ Ticket Puanlaması",
                description=(
                    f"**Ticket:** `{ticket.get('channel_name')}`\n"
                    f"**Kategori:** "
                    f"{CATEGORY_LABELS.get(ticket.get('category'), '?')}\n"
                    f"**Puan:** {stars} ({score}/5)\n"
                    f"**Değerlendiren:** {ticket.get('opener_name')}"),
                color=TV_GREEN)
            ts = _ticket_stats()
            if ts["avg_rating"]:
                embed.set_footer(
                    text=f"Ortalama: {ts['avg_rating']} ⭐ "
                         f"({ts['ratings_count']} değerlendirme)")
            await _rating_channel.send(embed=embed)
        except discord.HTTPException:
            pass


@tree.command(name="ticket-panel", description="Ticket panelini gönderir.")
@requires(OWNER_ROLE, SUPPORT_ROLE)
async def ticket_panel(interaction: discord.Interaction):
    embed = discord.Embed(
        title="🎫 Toolvia Destek Sistemi",
        description=("Aşağıdaki butona tıklayarak ticket açabilirsiniz.\n\n"
                     "**Kurallar:**\n"
                     "• Kişi başı en fazla 1 açık ticket\n"
                     "• 24 saat cevap yoksa uyarı, 48 saatte kapatma\n"
                     "• Kapatınca 1-5 ⭐ puanlama"),
        color=TV_BLUE)
    await interaction.channel.send(embed=embed, view=TicketPanelView())
    await reply(interaction, "✅ Panel gönderildi.")


async def auto_close_loop():
    await bot.wait_until_ready()
    await asyncio.sleep(60)
    while not bot.is_closed():
        try:
            for tid, ticket in list(DB.get("tickets", {}).items()):
                if ticket.get("closed"):
                    continue
                channel = bot.get_channel(int(tid))
                if channel is None:
                    continue
                try:
                    last_at = None
                    async for m in channel.history(limit=1):
                        last_at = m.created_at
                        break
                except discord.HTTPException:
                    continue
                if last_at is None:
                    last_at = datetime.fromisoformat(ticket["opened_at"])
                age_h = (datetime.now(timezone.utc) -
                         last_at).total_seconds() / 3600
                if age_h >= TICKET_CLOSE_HOURS:
                    await _close_ticket(channel, "auto (48 saat)",
                                        closer=None)
                elif age_h >= TICKET_WARN_HOURS and not ticket.get("warned"):
                    ticket["warned"] = True
                    _schedule_save()
                    try:
                        embed = discord.Embed(
                            title="⏰ Ticket Uyarısı",
                            description=("24 saattir cevap yok. "
                                         f"{TICKET_CLOSE_HOURS} saatte "
                                         "otomatik kapatılacak."),
                            color=TV_RED)
                        await channel.send(embed=embed)
                    except discord.HTTPException:
                        pass
        except Exception as exc:
            log.warning("auto_close: %s", exc)
        await asyncio.sleep(1800)


@bot.event
async def on_ready():
    global _db_channel, _log_channel, _transcript_channel
    global _rating_channel, _audit_channel, _ticket_notes_channel
    global _main_loop, _views_registered, _member_role
    _main_loop = asyncio.get_running_loop()
    guild = None
    if GUILD_ID:
      try:
          synced = await tree.sync(guild=discord.Object(id=GUILD_ID))
          log.info("SYNC OK: %d komut -> guild %s", len(synced), GUILD_ID)
          for cmd in synced:
              log.info("  /%s", cmd.name)
      except discord.HTTPException as exc:
          log.error("SYNC FAIL: %s", exc)
    if GUILD_ID:
        guild = bot.get_guild(GUILD_ID)
    if guild is None:
        for g in bot.guilds:
            guild = g
            break
    if guild:
        def _find(name):
            return discord.utils.get(guild.text_channels, name=name)
        _db_channel = _find(DB_CHANNEL_NAME)
        _log_channel = _find(LOG_CHANNEL_NAME)
        _transcript_channel = _find("ticket-transcripts")
        _rating_channel = _find("ticket-ratings")
        _audit_channel = _find("audit-log")
        _ticket_notes_channel = _find("ticket-notlar")
        _member_role = discord.utils.get(guild.roles, name=MEMBER_ROLE)
    await load_db()
    if GUILD_ID:
        try:
            await tree.sync(guild=discord.Object(id=GUILD_ID))
        except discord.HTTPException as exc:
            log.warning("sync: %s", exc)
    if not _views_registered:
        bot.add_view(TicketPanelView())
        bot.add_view(TicketCloseView())
        _views_registered = True
    if not getattr(bot, "_auto_close_started", False):
        bot._auto_close_started = True
        asyncio.create_task(auto_close_loop())
    log.info("Toolvia bot hazır: %s", bot.user)
    await _send_log_async("Bot başlatıldı")


@bot.event
async def on_member_join(member: discord.Member):
    if member.bot:
        return
    role = discord.utils.get(member.guild.roles, name=MEMBER_ROLE)
    if role is not None:
        try:
            await member.add_roles(role, reason="Toolvia otomatik")
        except discord.HTTPException:
            pass
    channel = discord.utils.get(member.guild.text_channels,
                                name="hos-geldin")
    if channel is None:
        return
    embed = discord.Embed(
        title="🎉 Hoş Geldin!",
        description=(f"{member.mention} aramıza katıldı!\n"
                     "Kuralları okumayı unutma."),
        color=TV_BLUE)
    embed.set_thumbnail(url=member.display_avatar.url)
    try:
        await channel.send(embed=embed)
    except discord.HTTPException:
        pass
    await _send_log_async(f"Yeni üye: {member.name} → {MEMBER_ROLE}")


@bot.event
async def on_message(message):
    if message.author.bot:
        return
    if not message.guild:
        return
    tid = str(message.channel.id)
    ticket = DB.get("tickets", {}).get(tid)
    if not ticket or ticket.get("closed"):
        return
    is_staff = False
    if SETUP_USER_ID and message.author.id == SETUP_USER_ID:
        is_staff = True
    else:
        names = {r.name.lower()
                 for r in getattr(message.author, "roles", [])}
        is_staff = bool(names & {OWNER_ROLE.lower(),
                                 SUPPORT_ROLE.lower(),
                                 TESTER_ROLE.lower()})
    if is_staff and not ticket.get("first_response_at"):
        ticket["first_response_at"] = _now()
        _schedule_save()
    if ticket.get("warned"):
        ticket["warned"] = False
        _schedule_save()


@bot.event
async def on_interaction(interaction: discord.Interaction):
    if interaction.type != discord.InteractionType.component:
        return
    custom_id = (interaction.data or {}).get("custom_id", "")
    if not custom_id.startswith("toolvia:rate:"):
        return
    parts = custom_id.split(":")
    if len(parts) != 4:
        return
    try:
        channel_id = int(parts[2])
        score = int(parts[3])
    except ValueError:
        return
    if not 1 <= score <= 5:
        return
    try:
        await _handle_rating(interaction, channel_id, score)
    except Exception as exc:
        log.warning("rating: %s", exc)


@tree.error
async def on_error(interaction: discord.Interaction,
                   error: app_commands.AppCommandError):
    log.warning("komut: %s", error)
    try:
        if not interaction.response.is_done():
            await fail(interaction,
                       "Yetkiniz yok veya komut çalıştırılamadı.")
    except discord.HTTPException:
        pass


def run_test_server():
    global DB_READY
    DB_READY = True
    log.info("TEST modu — panel + API")
    run_flask()
    return 0


def main():
    if os.environ.get("TOOLVIA_BOT_TEST"):
        return run_test_server()
    if not DISCORD_TOKEN:
        log.error("DISCORD_TOKEN boş — CONFIG'i doldurun")
        return 1
    if not SETUP_USER_ID:
        log.warning("SETUP_USER_ID boş — kurulum yetkisiz çalışabilir")
    flask_thread = threading.Thread(target=run_flask, daemon=True)
    flask_thread.start()
    log.info("Flask panel başladı (port %s)",
             os.environ.get("PORT", "8080"))
    log.info("Toolvia bot başlatılıyor...")
    bot.run(DISCORD_TOKEN, log_handler=None)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
