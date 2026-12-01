'use strict';

const express = require('express');
const TelegramBot = require('node-telegram-bot-api');
const baileys = require('@whiskeysockets/baileys');
const pino = require('pino');
const QRCode = require('qrcode');
const fs = require('fs');
const path = require('path');
const https = require('https');
const http = require('http');
const zlib = require('zlib');

const makeWASocket = baileys.default?.default || baileys.default || baileys;
const {
  useMultiFileAuthState,
  DisconnectReason,
  fetchLatestBaileysVersion,
  makeCacheableSignalKeyStore,
  Browsers
} = baileys;

// ==================== КОНФИГУРАЦИЯ ====================
const PORT = process.env.PORT || 3000;
const TELEGRAM_TOKEN = process.env.TELEGRAM_TOKEN;
if (!TELEGRAM_TOKEN) {
  console.error('Ошибка: не задана переменная окружения TELEGRAM_TOKEN.');
  process.exit(1);
}

const OWNER_ID = 5846687574;
const MAX_USERS = 25;
const DAILY_BROADCAST_LIMIT = 5;
const MAX_HISTORY_PER_USER = 15;
const CHECK_PAGE_SIZE = 5;
const PAGE_SIZE = 10;
const ADMIN_PAGE_SIZE = 5;
const BROADCAST_DELAY_MS = 18000;
const TG_FILE_LIMIT = 20 * 1024 * 1024;

const logger = pino({ level: 'silent' });
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
const isOwner = (id) => Number(id) === OWNER_ID;
const isAdmin = (id) => isOwner(id);

process.on('unhandledRejection', (e) => console.error('[unhandledRejection]', e));
process.on('uncaughtException', (e) => console.error('[uncaughtException]', e));

function safeTitle(str, len = 30) {
  const clean = String(str || 'Без названия').replace(/[\r\n\t\u200B-\u200D\uFEFF]+/g, ' ').trim();
  return Array.from(clean).slice(0, len).join('') || 'Группа';
}

function getTodayKey() {
  const now = new Date();
  const y = now.getFullYear();
  const m = String(now.getMonth() + 1).padStart(2, '0');
  const d = String(now.getDate()).padStart(2, '0');
  return `${y}-${m}-${d}`;
}

function formatDateTimeRu(date = new Date()) {
  try {
    return date.toLocaleString('ru-RU', {
      timeZone: 'Europe/Moscow',
      day: '2-digit',
      month: '2-digit',
      year: 'numeric',
      hour: '2-digit',
      minute: '2-digit'
    }) + ' (МСК)';
  } catch (_) {
    return date.toISOString().replace('T', ' ').slice(0, 16);
  }
}

// ==================== ВСТРОЕННЫЙ ГЕНЕРАТОР ZIP-АРХИВОВ ====================
const CRC32_TABLE = (() => {
  const table = new Uint32Array(256);
  for (let i = 0; i < 256; i++) {
    let c = i;
    for (let k = 0; k < 8; k++) {
      c = (c & 1) ? (0xEDB88320 ^ (c >>> 1)) : (c >>> 1);
    }
    table[i] = c >>> 0;
  }
  return table;
})();

function calcCrc32(buf) {
  let crc = 0xFFFFFFFF;
  for (let i = 0; i < buf.length; i++) {
    crc = CRC32_TABLE[(crc ^ buf[i]) & 0xFF] ^ (crc >>> 8);
  }
  return (crc ^ 0xFFFFFFFF) >>> 0;
}

function createZipBuffer(files) {
  const localParts = [];
  const centralParts = [];
  let offset = 0;

  const now = new Date();
  const dosTime = ((now.getHours() & 0x1F) << 11) | ((now.getMinutes() & 0x3F) << 5) | ((Math.floor(now.getSeconds() / 2)) & 0x1F);
  const dosDate = (((Math.max(1980, now.getFullYear()) - 1980) & 0x7F) << 9) | (((now.getMonth() + 1) & 0x0F) << 5) | (now.getDate() & 0x1F);

  for (const file of files) {
    const nameBuf = Buffer.from(String(file.name), 'utf-8');
    const rawBuf = Buffer.isBuffer(file.content) ? file.content : Buffer.from(String(file.content), 'utf-8');
    const compBuf = zlib.deflateRawSync(rawBuf);
    const crc = calcCrc32(rawBuf);

    // Local file header (30 bytes + name)
    const lfh = Buffer.alloc(30);
    lfh.writeUInt32LE(0x04034B50, 0); // signature
    lfh.writeUInt16LE(20, 4);         // version needed
    lfh.writeUInt16LE(0x0800, 6);     // UTF-8 filename flag
    lfh.writeUInt16LE(8, 8);          // deflate compression
    lfh.writeUInt16LE(dosTime, 10);
    lfh.writeUInt16LE(dosDate, 12);
    lfh.writeUInt32LE(crc, 14);
    lfh.writeUInt32LE(compBuf.length, 18);
    lfh.writeUInt32LE(rawBuf.length, 22);
    lfh.writeUInt16LE(nameBuf.length, 26);
    lfh.writeUInt16LE(0, 28);

    localParts.push(lfh, nameBuf, compBuf);

    // Central directory header (46 bytes + name)
    const cdh = Buffer.alloc(46);
    cdh.writeUInt32LE(0x02014B50, 0); // signature
    cdh.writeUInt16LE(20, 4);         // version made by
    cdh.writeUInt16LE(20, 6);         // version needed
    cdh.writeUInt16LE(0x0800, 8);     // UTF-8 filename flag
    cdh.writeUInt16LE(8, 10);         // deflate compression
    cdh.writeUInt16LE(dosTime, 12);
    cdh.writeUInt16LE(dosDate, 14);
    cdh.writeUInt32LE(crc, 16);
    cdh.writeUInt32LE(compBuf.length, 20);
    cdh.writeUInt32LE(rawBuf.length, 24);
    cdh.writeUInt16LE(nameBuf.length, 28);
    cdh.writeUInt16LE(0, 30);
    cdh.writeUInt16LE(0, 32);
    cdh.writeUInt16LE(0, 34);
    cdh.writeUInt16LE(0, 36);
    cdh.writeUInt32LE(0, 38);
    cdh.writeUInt32LE(offset, 42);

    centralParts.push(cdh, nameBuf);
    offset += lfh.length + nameBuf.length + compBuf.length;
  }

  const centralSize = centralParts.reduce((acc, b) => acc + b.length, 0);
  const eocd = Buffer.alloc(22);
  eocd.writeUInt32LE(0x06054B50, 0);
  eocd.writeUInt16LE(0, 4);
  eocd.writeUInt16LE(0, 6);
  eocd.writeUInt16LE(files.length, 8);
  eocd.writeUInt16LE(files.length, 10);
  eocd.writeUInt32LE(centralSize, 12);
  eocd.writeUInt32LE(offset, 16);
  eocd.writeUInt16LE(0, 20);

  return Buffer.concat([...localParts, ...centralParts, eocd]);
}

function downloadBuffer(url, redirects = 3) {
  return new Promise((resolve, reject) => {
    const lib = url.startsWith('https') ? https : http;
    const req = lib.get(url, { timeout: 60000 }, (res) => {
      if ([301, 302, 307, 308].includes(res.statusCode) && res.headers.location && redirects > 0) {
        res.resume();
        return resolve(downloadBuffer(new URL(res.headers.location, url).toString(), redirects - 1));
      }
      if (res.statusCode !== 200) {
        res.resume();
        return reject(new Error(`HTTP ${res.statusCode}`));
      }
      const chunks = [];
      res.on('data', (c) => chunks.push(c));
      res.on('end', () => resolve(Buffer.concat(chunks)));
      res.on('error', reject);
    });
    req.on('timeout', () => req.destroy(new Error('timeout')));
    req.on('error', reject);
  });
}

// ==================== ПОСТОЯННОЕ ХРАНИЛИЩЕ И МИГРАЦИЯ ====================
const sessions = new Map();
const bannedUsers = new Set();
const usersMeta = new Map();
const broadcastHistory = new Map();

const BANNED_FILE = path.join(__dirname, 'banned.json');
const META_FILE = path.join(__dirname, 'users_meta.json');
const HISTORY_FILE = path.join(__dirname, 'broadcast_history.json');

function readJson(f, def) {
  try {
    if (fs.existsSync(f)) return JSON.parse(fs.readFileSync(f, 'utf-8'));
  } catch (e) {
    console.error('readJson', f, e.message);
  }
  return def;
}

function writeJson(f, d) {
  try {
    const tmp = `${f}.tmp`;
    fs.writeFileSync(tmp, JSON.stringify(d, null, 2), 'utf-8');
    fs.renameSync(tmp, f);
  } catch (e) {
    console.error('writeJson', f, e.message);
  }
}

const getUserExclPath = (id) => path.join(__dirname, `excluded_${id}.json`);
const getUserAuthDir = (id) => path.join(__dirname, `auth_info_${id}`);

function normalizeUserRecord(id, raw = {}) {
  const numId = Number(id);
  const today = getTodayKey();
  const broadcastDate = String(raw.broadcastDate || today);
  const broadcastCount = broadcastDate === today ? Math.max(0, Number(raw.broadcastCount) || 0) : 0;

  return {
    name: String(raw.name || ''),
    username: String(raw.username || ''),
    unlimitedBroadcasts: isOwner(numId) ? true : Boolean(raw.unlimitedBroadcasts),
    broadcastDate: today,
    broadcastCount
  };
}

// Загрузка банов и безопасная миграция users_meta.json
readJson(BANNED_FILE, []).forEach((id) => {
  const numId = Number(id);
  if (numId && !isOwner(numId)) bannedUsers.add(numId);
});

const rawMeta = readJson(META_FILE, {});
Object.entries(rawMeta).forEach(([k, v]) => {
  const numId = Number(k);
  if (!numId) return;
  usersMeta.set(numId, normalizeUserRecord(numId, v || {}));
});

const rawHistory = readJson(HISTORY_FILE, {});
Object.entries(rawHistory).forEach(([k, v]) => {
  const numId = Number(k);
  if (!numId || !Array.isArray(v)) return;
  broadcastHistory.set(numId, v.slice(0, MAX_HISTORY_PER_USER));
});

// Подхватываем пользователей, у которых есть auth_info_*, но не было записи в users_meta.json
try {
  for (const f of fs.readdirSync(__dirname)) {
    if (f.startsWith('auth_info_')) {
      const id = Number(f.replace('auth_info_', ''));
      if (id && !usersMeta.has(id)) {
        usersMeta.set(id, normalizeUserRecord(id, {}));
      }
    }
  }
} catch (_) {}

// Забаненные пользователи также должны иметь запись в usersMeta для отображения в админке
for (const bid of bannedUsers) {
  if (!usersMeta.has(bid)) {
    usersMeta.set(bid, normalizeUserRecord(bid, {}));
  }
}

const saveBanned = () => {
  const arr = [...bannedUsers].filter((id) => !isOwner(id));
  writeJson(BANNED_FILE, arr);
};

const saveUsersMeta = () => {
  const obj = {};
  for (const [id, rec] of usersMeta.entries()) {
    obj[id] = {
      name: rec.name || '',
      username: rec.username || '',
      unlimitedBroadcasts: isOwner(id) ? true : Boolean(rec.unlimitedBroadcasts),
      broadcastDate: rec.broadcastDate || getTodayKey(),
      broadcastCount: Number(rec.broadcastCount) || 0
    };
  }
  writeJson(META_FILE, obj);
};

const saveBroadcastHistory = () => {
  const obj = {};
  for (const [id, list] of broadcastHistory.entries()) {
    if (Array.isArray(list) && list.length) {
      obj[id] = list.slice(0, MAX_HISTORY_PER_USER);
    }
  }
  writeJson(HISTORY_FILE, obj);
};

saveBanned();
saveUsersMeta();

function createUserBroadcastEntry(id, entry) {
  const numId = Number(id);
  const list = broadcastHistory.get(numId) || [];
  const item = {
    id: Date.now(),
    createdAt: formatDateTimeRu(new Date()),
    groupsCount: Number(entry.groupsCount) || 0,
    sentCount: 0,
    sentGroups: [],
    type: String(entry.type || 'text'),
    isGif: Boolean(entry.isGif),
    isDoc: Boolean(entry.isDoc),
    text: String(entry.text || ''),
    fileId: entry.fileId || null
  };
  list.unshift(item);
  broadcastHistory.set(numId, list.slice(0, MAX_HISTORY_PER_USER));
  saveBroadcastHistory();
  return item;
}

function getUserBroadcastHistory(id) {
  return broadcastHistory.get(Number(id)) || [];
}

function getUserRecord(id, fallback = {}) {
  const numId = Number(id);
  if (!usersMeta.has(numId)) {
    usersMeta.set(numId, normalizeUserRecord(numId, fallback));
    saveUsersMeta();
  }
  const rec = usersMeta.get(numId);
  const today = getTodayKey();
  if (rec.broadcastDate !== today) {
    rec.broadcastDate = today;
    rec.broadcastCount = 0;
    saveUsersMeta();
  }
  if (isOwner(numId)) {
    rec.unlimitedBroadcasts = true;
  }
  return rec;
}

function isUserBanned(id) {
  const numId = Number(id);
  if (isOwner(numId)) return false;
  return bannedUsers.has(numId);
}

function canUserBroadcast(id) {
  const numId = Number(id);
  if (isOwner(numId)) return { allowed: true, used: 0, limit: Infinity, unlimited: true };
  const rec = getUserRecord(numId);
  if (rec.unlimitedBroadcasts) {
    return { allowed: true, used: rec.broadcastCount, limit: Infinity, unlimited: true };
  }
  const used = rec.broadcastCount;
  return {
    allowed: used < DAILY_BROADCAST_LIMIT,
    used,
    limit: DAILY_BROADCAST_LIMIT,
    unlimited: false
  };
}

function consumeBroadcastQuota(id) {
  const numId = Number(id);
  if (isOwner(numId)) return;
  const rec = getUserRecord(numId);
  if (rec.unlimitedBroadcasts) return;
  rec.broadcastDate = getTodayKey();
  rec.broadcastCount = (Number(rec.broadcastCount) || 0) + 1;
  saveUsersMeta();
}

function loadExcluded(id, s) {
  const arr = readJson(getUserExclPath(id), []);
  if (Array.isArray(arr)) s.excludedGroups = new Set(arr.map(String));
}
const saveExcluded = (id, s) => writeJson(getUserExclPath(id), [...s.excludedGroups]);

const shortId = (gid) => String(gid).replace(/@g\.us$/, '');
const findGroupByShort = (s, sid) => s.groupsCache.find((g) => shortId(g.id) === sid);

// ==================== СЕССИИ ПОЛЬЗОВАТЕЛЕЙ ====================
function getUserSession(chatId) {
  const id = Number(chatId);
  const rec = getUserRecord(id);
  if (!sessions.has(id)) {
    const s = {
      sock: null,
      isConnected: false,
      wasEverConnected: false,
      isConnecting: false,
      isStopped: false,
      isBroadcasting: false,
      broadcastLock: false,
      stopBroadcast: false,
      pairingSent: false,
      pairAttempts: 0,
      lastPairingCode: '',
      phoneNumber: null,
      forceQr: false,
      qrCount: 0,
      groupsCache: [],
      excludedGroups: new Set(),
      step: 'IDLE',
      exclState: { mode: 'm', onlyExcl: false, query: '', page: 0, msgId: null },
      draft: { type: 'text', text: '', fileId: null },
      reconnectTimer: null,
      name: rec.name || '',
      username: rec.username || ''
    };
    loadExcluded(id, s);
    sessions.set(id, s);
  }
  return sessions.get(id);
}

function updateUserInfo(fromOrMsg) {
  const from = fromOrMsg?.from || fromOrMsg;
  if (!from || !from.id) return null;
  const id = Number(from.id);
  const rec = getUserRecord(id);
  const name = `${from.first_name || ''} ${from.last_name || ''}`.trim() || rec.name || 'Без имени';
  const username = from.username ? `@${from.username}` : '';

  if (rec.name !== name || rec.username !== username) {
    rec.name = name;
    rec.username = username;
    saveUsersMeta();
  }
  const s = getUserSession(id);
  s.name = name;
  s.username = username;
  return rec;
}

function countConnectedClients() {
  let c = 0;
  for (const [id, s] of sessions.entries()) {
    if (!isOwner(id) && !isUserBanned(id) && s.isConnected) c++;
  }
  return c;
}

// ==================== EXPRESS & TELEGRAM ====================
const app = express();
app.get('/', (req, res) => {
  res.status(200).json({ status: 'ok', clients: countConnectedClients(), max: MAX_USERS });
});
const server = app.listen(PORT, '0.0.0.0', () => {});

const bot = new TelegramBot(TELEGRAM_TOKEN, { polling: { autoStart: false, params: { timeout: 30 } } });
let pollTimer = null;

async function startPolling() {
  try {
    await bot.deleteWebHook({ drop_pending_updates: true });
    await bot.startPolling();
  } catch (e) {
    console.error('startPolling', e.message);
  }
}

bot.on('polling_error', async (err) => {
  const m = err?.message || '';
  if ((m.includes('409') || m.includes('EFATAL') || m.includes('ETIMEDOUT')) && !pollTimer) {
    try { await bot.stopPolling(); } catch (_) {}
    pollTimer = setTimeout(() => { pollTimer = null; startPolling(); }, 4000);
  }
});

process.on('SIGTERM', () => { bot.stopPolling().catch(() => {}); server.close(() => process.exit(0)); });
process.on('SIGINT', () => { bot.stopPolling().catch(() => {}); server.close(() => process.exit(0)); });

// ==================== МЕНЮ И КЛАВИАТУРЫ ====================
const MENU_BUTTONS = new Set([
  'Войти в аккаунт', 'Список групп', 'Обновить список групп',
  'Список исключение', 'Список исключений',
  'Выйти из ватсап', '👑 Админ-панель'
]);

const LIMIT_EXCEEDED_TEXT =
  `⛔ Вы достигли дневного лимита рассылок.\n\n` +
  `Максимальное количество — 5 рассылок в сутки.\n\n` +
  `Попробуйте снова завтра.`;

function getMainMenuKeyboard(chatId) {
  const kb = [
    [{ text: 'Войти в аккаунт' }, { text: 'Список групп' }],
    [{ text: 'Обновить список групп' }, { text: 'Список исключение' }],
    [{ text: 'Выйти из ватсап' }]
  ];
  if (isAdmin(chatId)) {
    kb.push([{ text: '👑 Админ-панель' }]);
  }
  return { reply_markup: { keyboard: kb, resize_keyboard: true } };
}

function getBroadcastMenuKeyboard(s) {
  if (s && (s.isBroadcasting || s.broadcastLock)) {
    return { inline_keyboard: [[{ text: '🛑 Остановить рассылку', callback_data: 'b_stop' }]] };
  }
  return {
    inline_keyboard: [
      [{ text: '🎯 Отправить в 1 группу', callback_data: 'b_one_page:0' }],
      [{ text: '🎲 Отправить в 10 групп (случайно)', callback_data: 'b_rand10' }],
      [{ text: '📢 Отправить во все кроме исключенных', callback_data: 'b_all' }],
      [{ text: '🚫 Настроить исключения', callback_data: 'excl_open:b' }]
    ]
  };
}

function getVisibleUserIds() {
  const all = new Set([...sessions.keys(), ...bannedUsers, ...usersMeta.keys(), ...broadcastHistory.keys()]);
  all.delete(OWNER_ID);
  return [...all].sort((a, b) => a - b);
}

function formatUserStatusBadge(id) {
  if (isUserBanned(id)) return '🚫 БАН';
  const s = sessions.get(id);
  if (s?.isConnected) return `🟢 (${s.groupsCache.length} гр.)${s.isBroadcasting ? ' 📤' : ''}`;
  return '🔴 Офф';
}

function buildAdminView(viewerId, page = 0) {
  const ids = getVisibleUserIds();
  const pages = Math.max(1, Math.ceil(ids.length / ADMIN_PAGE_SIZE));
  const cur = Math.min(Math.max(0, page), pages - 1);
  const slice = ids.slice(cur * ADMIN_PAGE_SIZE, (cur + 1) * ADMIN_PAGE_SIZE);
  const vs = sessions.get(Number(viewerId));

  let t = `👑 Панель Главного Администратора\n`;
  t += `Твой WA: ${vs?.isConnected ? `🟢 (${vs.groupsCache.length} гр.)` : '🔴'} | ♾ Без ограничений\n`;
  t += `Слоты клиентов: ${countConnectedClients()}/${MAX_USERS}\n`;
  t += `Пользователей: ${ids.length} | Стр. ${cur + 1}/${pages}\n\n`;
  if (!ids.length) t += 'Пользователей пока нет.';

  const rows = [];
  for (const id of slice) {
    const rec = getUserRecord(id);
    const s = sessions.get(id);
    const banned = isUserBanned(id);
    const conn = Boolean(s?.isConnected);
    const histCount = getUserBroadcastHistory(id).length;
    const displayName = safeTitle(s?.name || rec.name || 'Без имени', 18);
    const uname = s?.username || rec.username || '';
    const st = formatUserStatusBadge(id);
    const limitLabel = rec.unlimitedBroadcasts
      ? '♾ Без ограничений'
      : `📊 Лимит: ${rec.broadcastCount}/${DAILY_BROADCAST_LIMIT} в сутки`;

    t += `• ${displayName} ${uname} [${id}]\n  Статус: ${st} | ${limitLabel} | Рассылок в истории: ${histCount}\n`;

    const btnIcon = banned ? '🚫' : conn ? '🟢' : '🔴';
    const btnName = safeTitle(s?.name || rec.name || `ID:${id}`, 16);
    rows.push([{ text: `${btnIcon} ${btnName} (${id})`, callback_data: `adm_card:${id}:${cur}` }]);

    rows.push([
      { text: `🔍 Проверка рассылки (${histCount})`, callback_data: `adm_check:${id}:${cur}:0` }
    ]);

    const actRow2 = [];
    if (rec.unlimitedBroadcasts) {
      actRow2.push({ text: '📊 Вернуть лимит', callback_data: `adm_lim_on:${id}:${cur}` });
    } else {
      actRow2.push({ text: '♾ СНЯТЬ ОГРАНИЧЕНИЯ', callback_data: `adm_lim_off:${id}:${cur}` });
    }
    if (banned) {
      actRow2.push({ text: '✅ Разбан', callback_data: `adm_unban:${id}:${cur}` });
    } else {
      actRow2.push({ text: '🔨 Бан', callback_data: `adm_ban:${id}:${cur}` });
    }
    actRow2.push({ text: '🗑 Удалить', callback_data: `adm_del:${id}:${cur}` });
    rows.push(actRow2);
  }

  if (pages > 1) {
    const nav = [];
    if (cur > 0) nav.push({ text: '⬅️', callback_data: `adm_pg:${cur - 1}` });
    nav.push({ text: `${cur + 1}/${pages}`, callback_data: 'noop' });
    if (cur < pages - 1) nav.push({ text: '➡️', callback_data: `adm_pg:${cur + 1}` });
    rows.push(nav);
  }
  rows.push([{ text: '🔄 Обновить', callback_data: `adm_pg:${cur}` }]);
  return { text: t.slice(0, 4000), reply_markup: { inline_keyboard: rows } };
}

function buildUserCardView(tid, page = 0) {
  const id = Number(tid);
  const rec = getUserRecord(id);
  const s = sessions.get(id);
  const banned = isUserBanned(id);
  const histCount = getUserBroadcastHistory(id).length;
  const name = safeTitle(s?.name || rec.name || 'Без имени', 32);
  const username = s?.username || rec.username || 'отсутствует';
  const st = formatUserStatusBadge(id);
  const limitText = rec.unlimitedBroadcasts
    ? '♾ Без ограничений'
    : `📊 Лимит: 5 рассылок в сутки (сегодня: ${rec.broadcastCount}/${DAILY_BROADCAST_LIMIT})`;

  const text =
    `👤 Карточка пользователя\n\n` +
    `Имя: ${name}\n` +
    `Username: ${username}\n` +
    `Telegram ID: ${id}\n` +
    `Статус: ${st}\n` +
    `${limitText}\n` +
    `Запущенных рассылок в истории: ${histCount}`;

  const rows = [
    [{ text: `🔍 Проверка рассылки (${histCount})`, callback_data: `adm_check:${id}:${page}:0` }]
  ];

  if (rec.unlimitedBroadcasts) {
    rows.push([{ text: '📊 Вернуть лимит (5/сут)', callback_data: `adm_lim_on:${id}:${page}:card` }]);
  } else {
    rows.push([{ text: '♾ СНЯТЬ ОГРАНИЧЕНИЯ', callback_data: `adm_lim_off:${id}:${page}:card` }]);
  }

  const modRow = [];
  if (banned) {
    modRow.push({ text: '✅ Разбан', callback_data: `adm_unban:${id}:${page}:card` });
  } else {
    modRow.push({ text: '🔨 Бан', callback_data: `adm_ban:${id}:${page}:card` });
  }
  modRow.push({ text: '🗑 Удалить', callback_data: `adm_del:${id}:${page}` });
  rows.push(modRow);

  rows.push([{ text: '🔙 Назад к списку', callback_data: `adm_pg:${page}` }]);
  return { text, reply_markup: { inline_keyboard: rows } };
}

function buildLinksTxtForItem(item, userLabel, num) {
  const sentGroups = Array.isArray(item.sentGroups) ? item.sentGroups : null;
  const sentNum = sentGroups ? sentGroups.length : (typeof item.sentCount === 'number' ? item.sentCount : (Number(item.groupsCount) || 0));

  const lines = [
    `Пользователь: ${userLabel}`,
    `Время: ${item.createdAt}`,
    `В группы: ${sentNum}`,
    `==================================================`,
    ``
  ];

  if (!sentGroups) {
    lines.push('Ссылки для этой рассылки не сохранены (рассылка выполнена до обновления).');
    return lines.join('\n');
  }

  if (!sentGroups.length) {
    lines.push('Сообщения не были доставлены ни в одну группу (0 отправлено).');
    return lines.join('\n');
  }

  const pureLinks = [];
  for (let i = 0; i < sentGroups.length; i++) {
    const g = sentGroups[i];
    const title = g.subject || 'Группа';
    const link = g.link ? g.link : `Ссылка недоступна (нужны права админа в группе) | JID: ${g.id}`;
    lines.push(`${i + 1}. ${title}`);
    lines.push(`Ссылка: ${link}`);
    lines.push(`--------------------------------------------------`);
    if (g.link) pureLinks.push(g.link);
  }

  if (pureLinks.length) {
    lines.push('');
    lines.push('Только ссылки:');
    lines.push(...pureLinks);
  }

  return lines.join('\n');
}

async function sendUserBroadcastHistoryToAdmin(adminId, tid, adminPage = 0, offset = 0, statusMsgId = null) {
  const id = Number(tid);
  const rec = getUserRecord(id);
  const s = sessions.get(id);
  const name = safeTitle(s?.name || rec.name || 'Без имени', 32);
  const username = s?.username || rec.username || '';
  const userLabel = `${name}${username ? ` (${username})` : ''} [${id}]`;

  const history = getUserBroadcastHistory(id);
  const startIdx = Math.max(0, Number(offset) || 0);

  if (!history.length) {
    const emptyKb = {
      inline_keyboard: [
        [{ text: '🔙 Назад', callback_data: `adm_pg:${adminPage}` }]
      ]
    };
    if (statusMsgId) {
      return bot.editMessageText('📭 Рассылок пока нет.', {
        chat_id: adminId,
        message_id: statusMsgId,
        reply_markup: emptyKb
      }).catch(() => {});
    }
    return bot.sendMessage(adminId, '📭 Рассылок пока нет.', { reply_markup: emptyKb }).catch(() => {});
  }

  if (statusMsgId) {
    if (startIdx === 0) {
      await bot.deleteMessage(adminId, statusMsgId).catch(() => {});
    } else {
      await bot.editMessageReplyMarkup({ inline_keyboard: [] }, { chat_id: adminId, message_id: statusMsgId }).catch(() => {});
    }
  }

  const slice = history.slice(startIdx, startIdx + CHECK_PAGE_SIZE);
  const endIdx = startIdx + slice.length;
  const zipFiles = [];

  for (let i = 0; i < slice.length; i++) {
    const item = slice[i];
    const num = startIdx + i + 1;
    const sentNum = Array.isArray(item.sentGroups)
      ? item.sentGroups.length
      : (typeof item.sentCount === 'number' ? item.sentCount : (Number(item.groupsCount) || 0));

    const headerLines =
      `Пользователь: ${userLabel}\n` +
      `Время: ${item.createdAt}\n` +
      `В группы: ${sentNum}`;

    const bodyText = item.text && item.text.trim() ? item.text.trim() : '';
    const fullMessage = bodyText ? `${headerLines}\n\n${bodyText}` : headerLines;

    if (item.fileId && (item.type === 'photo' || item.type === 'video')) {
      const fitsInCaption = fullMessage.length <= 1020;
      const captionToSend = fitsInCaption ? fullMessage : headerLines;

      let mediaSent = false;
      try {
        if (item.isDoc) {
          await bot.sendDocument(adminId, item.fileId, { caption: captionToSend });
        } else if (item.type === 'photo') {
          await bot.sendPhoto(adminId, item.fileId, { caption: captionToSend });
        } else if (item.isGif) {
          await bot.sendAnimation(adminId, item.fileId, { caption: captionToSend });
        } else {
          await bot.sendVideo(adminId, item.fileId, { caption: captionToSend });
        }
        mediaSent = true;
      } catch (e) {
        console.error('sendHistoryMedia', e.message);
      }

      if (mediaSent && !fitsInCaption && bodyText) {
        await bot.sendMessage(adminId, bodyText.slice(0, 4000)).catch(() => {});
      } else if (!mediaSent) {
        await bot.sendMessage(adminId, fullMessage.slice(0, 4000)).catch(() => {});
      }
    } else {
      await bot.sendMessage(adminId, fullMessage.slice(0, 4000)).catch(() => {});
    }

    const safeTimeSlug = String(item.createdAt || '')
      .replace(/[^0-9a-zA-Zа-яА-ЯёЁ]+/g, '_')
      .replace(/^_+|_+$/g, '')
      .slice(0, 24) || String(num);

    zipFiles.push({
      name: `rassylka_${num}_${safeTimeSlug}.txt`,
      content: buildLinksTxtForItem(item, userLabel, num)
    });

    await sleep(150);
  }

  // Формируем единый сводный файл со всеми ссылками текущей выборки
  const allLinksSet = new Set();
  for (const item of slice) {
    if (Array.isArray(item.sentGroups)) {
      for (const g of item.sentGroups) {
        if (g.link) allLinksSet.add(g.link);
      }
    }
  }
  if (allLinksSet.size) {
    zipFiles.unshift({
      name: 'vse_ssylki.txt',
      content: [...allLinksSet].join('\n')
    });
  }

  const navRows = [];
  if (endIdx < history.length) {
    navRows.push([{
      text: `Показать ещё (${endIdx + 1}–${Math.min(history.length, endIdx + CHECK_PAGE_SIZE)} из ${history.length})`,
      callback_data: `adm_check:${id}:${adminPage}:${endIdx}`
    }]);
  }
  navRows.push([{ text: '🔙 В админ-панель', callback_data: `adm_pg:${adminPage}` }]);

  const zipPath = path.join(__dirname, `links_${id}_${Date.now()}.zip`);
  try {
    const zipBuf = createZipBuffer(zipFiles);
    fs.writeFileSync(zipPath, zipBuf);
    await bot.sendDocument(adminId, zipPath, {
      caption: '📎 Ссылки на группы',
      reply_markup: { inline_keyboard: navRows }
    });
  } catch (e) {
    console.error('sendLinksZip', e.message);
    await bot.sendMessage(adminId, '⚠️ Не удалось сформировать ZIP со ссылками.', {
      reply_markup: { inline_keyboard: navRows }
    }).catch(() => {});
  } finally {
    try { if (fs.existsSync(zipPath)) fs.unlinkSync(zipPath); } catch (_) {}
  }
}

function buildSingleGroupKeyboard(s, page = 0) {
  const avail = s.groupsCache.filter((g) => !s.excludedGroups.has(String(g.id)));
  const pages = Math.max(1, Math.ceil(avail.length / PAGE_SIZE));
  const cur = Math.min(Math.max(0, page), pages - 1);
  const rows = avail.slice(cur * PAGE_SIZE, (cur + 1) * PAGE_SIZE).map((g) => [
    { text: `${g.closed ? '🔒' : '💬'} ${safeTitle(g.subject, 28)} · ${g.size}`, callback_data: `send_one:${shortId(g.id)}` }
  ]);
  const nav = [];
  if (cur > 0) nav.push({ text: '⏮ 1', callback_data: 'b_one_page:0' });
  if (cur > 0) nav.push({ text: '⬅️', callback_data: `b_one_page:${cur - 1}` });
  nav.push({ text: `${cur + 1}/${pages}`, callback_data: 'noop' });
  if (cur < pages - 1) nav.push({ text: '➡️', callback_data: `b_one_page:${cur + 1}` });
  if (cur < pages - 1) nav.push({ text: `⏭ ${pages}`, callback_data: `b_one_page:${pages - 1}` });
  rows.push(nav, [{ text: '🔙 Назад', callback_data: 'b_back' }]);
  return { inline_keyboard: rows };
}

async function renderExclusionsMenu(chatId, s, patch = {}) {
  const st = { ...s.exclState, ...patch };
  st.query = String(st.query || '').trim().toLowerCase();
  st.onlyExcl = Boolean(st.onlyExcl);

  let filtered = s.groupsCache;
  if (st.query) filtered = filtered.filter((g) => g.subject.toLowerCase().includes(st.query));
  if (st.onlyExcl) filtered = filtered.filter((g) => s.excludedGroups.has(String(g.id)));

  const totalAll = s.groupsCache.length;
  const exclCount = s.groupsCache.filter((g) => s.excludedGroups.has(String(g.id))).length;
  const pages = Math.max(1, Math.ceil(filtered.length / PAGE_SIZE));
  const cur = Math.min(Math.max(0, Number(st.page) || 0), pages - 1);
  st.page = cur;
  s.exclState = st;

  const slice = filtered.slice(cur * PAGE_SIZE, (cur + 1) * PAGE_SIZE);
  const rows = slice.map((g) => {
    const ex = s.excludedGroups.has(String(g.id));
    return [{
      text: `${ex ? '🚫' : '✅'} ${safeTitle(g.subject, 26)} · ${g.size}`,
      callback_data: `excl_tog:${shortId(g.id)}`
    }];
  });

  if (pages > 1) {
    const nav = [];
    if (cur > 0) nav.push({ text: '⏮ 1', callback_data: 'excl_pg:0' });
    if (cur > 0) nav.push({ text: '⬅️', callback_data: `excl_pg:${cur - 1}` });
    nav.push({ text: `${cur + 1}/${pages}`, callback_data: 'noop' });
    if (cur < pages - 1) nav.push({ text: '➡️', callback_data: `excl_pg:${cur + 1}` });
    if (cur < pages - 1) nav.push({ text: `⏭ ${pages}`, callback_data: `excl_pg:${pages - 1}` });
    rows.push(nav);
  }

  const toolsRow = [{ text: '🔍 Поиск группы', callback_data: 'excl_search' }];
  if (st.query) toolsRow.push({ text: '❌ Сбросить поиск', callback_data: 'excl_rq' });
  rows.push(toolsRow);
  rows.push([{
    text: st.onlyExcl ? '📋 Показать все' : `🚫 Только исключённые (${exclCount})`,
    callback_data: `excl_flt:${st.onlyExcl ? 0 : 1}`
  }]);
  if (exclCount > 0) rows.push([{ text: `🗑 Очистить все исключения (${exclCount})`, callback_data: 'excl_clear' }]);
  if (st.mode === 'b') rows.push([{ text: '🔙 Назад к рассылке', callback_data: 'b_back' }]);

  let header = `🚫 Настройка исключений\nВсего групп: ${totalAll} | В исключениях: ${exclCount}`;
  if (st.query) header += `\n🔍 Поиск: «${safeTitle(st.query, 25)}» (найдено: ${filtered.length})`;
  if (st.onlyExcl) header += `\n📋 Показаны только исключённые`;
  header += `\nСтраница: ${cur + 1} из ${pages}\n✅ — получит рассылку, 🚫 — исключена. Нажми на группу, чтобы переключить.`;

  const reply_markup = { inline_keyboard: rows };

  if (st.msgId) {
    try {
      await bot.editMessageText(header, { chat_id: chatId, message_id: st.msgId, reply_markup });
      return;
    } catch (err) {
      if (String(err?.message || '').includes('not modified')) return;
    }
  }
  const sent = await bot.sendMessage(chatId, header, { reply_markup }).catch(() => null);
  if (sent) s.exclState.msgId = sent.message_id;
}

// ==================== СОКЕТЫ WHATSAPP ====================
function destroySocket(s) {
  if (!s) return;
  s.isStopped = true;
  if (s.reconnectTimer) { clearTimeout(s.reconnectTimer); s.reconnectTimer = null; }
  if (s.sock) { try { s.sock.ev.removeAllListeners(); s.sock.ws.close(); } catch (_) {} s.sock = null; }
  s.isConnected = false;
  s.isConnecting = false;
}

function clearUserAuthFolder(id) {
  try {
    const d = getUserAuthDir(id);
    if (fs.existsSync(d)) fs.rmSync(d, { recursive: true, force: true });
  } catch (_) {}
}

const normJid = (j) => String(j || '').split(':')[0].split('@')[0];

async function refreshGroupsCache(s) {
  if (!s.sock || !s.isConnected) throw new Error('WA не подключен');
  const p = await s.sock.groupFetchAllParticipating();
  const u = s.sock.user || {};
  const mine = new Set([u.id, u.lid, u.phoneNumber, u.jid].filter(Boolean).map(normJid));

  const rawGroups = Object.values(p);
  const resolved = [];

  for (const g of rawGroups) {
    const jid = String(g.id);
    let subject = (g.subject || '').trim();
    let parts = Array.isArray(g.participants) ? g.participants : [];
    let size = Number(g.size) || parts.length || 0;
    let onlyAdminsWrite = Boolean(g.announce || g.isCommunityAnnounce);

    if (!subject) {
      try {
        const meta = await s.sock.groupMetadata(jid);
        if (meta) {
          subject = (meta.subject || '').trim();
          if (Array.isArray(meta.participants) && meta.participants.length) parts = meta.participants;
          size = Number(meta.size) || parts.length || size;
          onlyAdminsWrite = Boolean(meta.announce || meta.isCommunityAnnounce);
        }
      } catch (_) {}
    }

    const me = parts.find((x) => [x.id, x.lid, x.phoneNumber, x.jid].some((v) => v && mine.has(normJid(v))));
    const iAmAdmin = Boolean(me && (me.admin === 'admin' || me.admin === 'superadmin' || me.admin === true));

    resolved.push({
      id: jid,
      subject: subject || `Группа (${shortId(jid).slice(-6)})`,
      size,
      iAmAdmin,
      closed: onlyAdminsWrite && Boolean(me) && !iAmAdmin,
      onlyAdminsWrite
    });
  }

  s.groupsCache = resolved.sort((a, b) => (b.size - a.size) || a.subject.localeCompare(b.subject, 'ru'));
  return s.groupsCache;
}

async function ensureGroupsLoaded(id, s) {
  if (!s.excludedGroups.size) loadExcluded(id, s);
  if (!s.groupsCache.length && s.isConnected) {
    try { await refreshGroupsCache(s); } catch (e) { console.error('ensureGroupsLoaded', e.message); }
  }
}

async function sendQrCode(id, qr, caption) {
  try {
    const buf = await QRCode.toBuffer(qr, { scale: 8, margin: 2 });
    await bot.sendPhoto(id, buf, { caption });
  } catch (e) { console.error('sendQrCode', e.message); }
}

async function sendPairingCodeMessage(id, s, rawCode) {
  const cleanCode = String(rawCode || '').replace(/[^a-zA-Z0-9]/g, '');
  s.lastPairingCode = cleanCode;
  const htmlText =
    `🔐 <b>Код для входа в WhatsApp:</b>\n\n` +
    `👉 <code>${cleanCode}</code> 👈\n\n` +
    `1. Откройте WhatsApp -> <b>Связанные устройства</b> -> <b>Привязка устройства</b>.\n` +
    `2. Введите этот код.`;

  try {
    await bot.sendMessage(id, htmlText, {
      parse_mode: 'HTML',
      reply_markup: {
        inline_keyboard: [
          [{ text: '📋 Скопировать код', copy_text: { text: cleanCode } }],
          [{ text: '📷 Войти по QR-коду', callback_data: 'force_qr' }]
        ]
      }
    });
  } catch (_) {
    await bot.sendMessage(id, htmlText, {
      parse_mode: 'HTML',
      reply_markup: {
        inline_keyboard: [
          [{ text: '📋 Скопировать код', callback_data: `copy_code:${cleanCode}` }],
          [{ text: '📷 Войти по QR-коду', callback_data: 'force_qr' }]
        ]
      }
    }).catch(() => {});
  }
}

async function startWhatsAppSession(chatId, opts = {}) {
  const id = Number(chatId);
  if (isUserBanned(id)) return;

  const s = getUserSession(id);
  if (opts.reset) {
    destroySocket(s);
    clearUserAuthFolder(id);
    s.pairingSent = false;
    s.pairAttempts = 0;
    s.qrCount = 0;
    s.phoneNumber = opts.phoneNumber || null;
    s.forceQr = Boolean(opts.forceQr);
  }
  if (s.isConnecting) return;
  s.isConnecting = true;
  s.isStopped = false;

  try {
    if (s.sock) { try { s.sock.ev.removeAllListeners(); s.sock.ws.close(); } catch (_) {} s.sock = null; }

    const { state, saveCreds } = await useMultiFileAuthState(getUserAuthDir(id));
    let version = [2, 3000, 1015901307];
    try { const l = await fetchLatestBaileysVersion(); if (l?.version) version = l.version; } catch (_) {}

    const sock = makeWASocket({
      version,
      logger,
      auth: { creds: state.creds, keys: makeCacheableSignalKeyStore(state.keys, logger) },
      printQRInTerminal: false,
      browser: Browsers.ubuntu('Chrome'),
      connectTimeoutMs: 60000,
      defaultQueryTimeoutMs: 60000,
      keepAliveIntervalMs: 25000,
      markOnlineOnConnect: false,
      syncFullHistory: false,
      generateHighQualityLinkPreview: false,
      getMessage: async () => undefined
    });

    s.sock = sock;
    sock.ev.on('creds.update', saveCreds);

    sock.ev.on('connection.update', async (upd) => {
      if (s.isStopped || s.sock !== sock) return;
      if (isUserBanned(id)) {
        destroySocket(s);
        return;
      }
      const { connection, lastDisconnect, qr } = upd;

      if (qr && !state.creds.registered) {
        if (s.phoneNumber && !s.forceQr) {
          if (!s.pairingSent) {
            s.pairingSent = true;
            try {
              await sleep(1000);
              const raw = await sock.requestPairingCode(s.phoneNumber);
              await sendPairingCodeMessage(id, s, raw);
            } catch (e) {
              s.forceQr = true;
              await sendQrCode(id, qr, '⚠️ QR-код:');
            }
          }
        } else {
          s.qrCount++;
          if (s.qrCount <= 3) await sendQrCode(id, qr, `📷 QR-код (${s.qrCount}/3):`);
          else {
            destroySocket(s);
            clearUserAuthFolder(id);
            await bot.sendMessage(id, '⌛ Время QR-кода истекло.', getMainMenuKeyboard(id)).catch(() => {});
          }
        }
      }

      if (connection === 'open') {
        s.isConnected = true;
        s.wasEverConnected = true;
        s.isConnecting = false;
        s.pairingSent = false;
        s.pairAttempts = 0;
        s.phoneNumber = null;
        s.qrCount = 0;
        loadExcluded(id, s);

        try { await refreshGroupsCache(s); } catch (_) {}

        await bot.sendMessage(id, `✅ WhatsApp подключен! Групп: ${s.groupsCache.length}`, getMainMenuKeyboard(id)).catch(() => {});
      }

      if (connection === 'close') {
        const wasConn = s.wasEverConnected;
        s.isConnected = false;
        s.isConnecting = false;
        if (s.isStopped) return;
        const code = lastDisconnect?.error?.output?.statusCode;
        const msg = String(lastDisconnect?.error?.message || '');

        if (code === DisconnectReason.loggedOut || code === 401 || code === 403 || msg.includes('Bad MAC')) {
          destroySocket(s);
          clearUserAuthFolder(id);
          s.groupsCache = [];
          if (wasConn) {
            s.wasEverConnected = false;
            await bot.sendMessage(id, '🔴 Сессия WhatsApp завершена.', getMainMenuKeyboard(id)).catch(() => {});
          }
          return;
        }

        if (code === DisconnectReason.connectionReplaced) {
          destroySocket(s);
          await bot.sendMessage(id, '⚠️ Этот WhatsApp открыт на другом сервере/устройстве. Нажми «Войти в аккаунт», когда нужно подключить снова.', getMainMenuKeyboard(id)).catch(() => {});
          return;
        }

        const registered = Boolean(state?.creds?.registered);
        const restart = code === DisconnectReason.restartRequired || code === 515;
        if (registered || restart) {
          s.reconnectTimer = setTimeout(() => {
            if (!s.isStopped && !isUserBanned(id)) startWhatsAppSession(id, { reset: false });
          }, code === 515 ? 1200 : 4000);
        } else if (s.pairingSent && s.pairAttempts < 3) {
          s.pairAttempts++;
          s.pairingSent = false;
          s.reconnectTimer = setTimeout(() => {
            if (!s.isStopped && !isUserBanned(id)) startWhatsAppSession(id, { reset: false });
          }, 3000);
        } else {
          destroySocket(s);
          clearUserAuthFolder(id);
          if (!wasConn) await bot.sendMessage(id, '⚠️ Не удалось войти. Нажми «Войти в аккаунт».', getMainMenuKeyboard(id)).catch(() => {});
        }
      }
    });
  } catch (e) {
    s.isConnecting = false;
    console.error('startWhatsAppSession', e);
  }
}

// ==================== РАССЫЛКА ====================
function shortErr(e) {
  return String(e?.output?.payload?.message || e?.message || e || 'unknown').replace(/\s+/g, ' ').slice(0, 70);
}

async function waitConnected(s, maxMs) {
  const t0 = Date.now();
  while (Date.now() - t0 < maxMs) {
    if (s.stopBroadcast) return false;
    if (s.isConnected && s.sock) return true;
    if (s.isStopped) return false;
    await sleep(1000);
  }
  return Boolean(s.isConnected && s.sock);
}

async function interruptibleSleep(s, ms) {
  const steps = Math.ceil(ms / 1000);
  for (let w = 0; w < steps; w++) {
    if (s.stopBroadcast) return;
    await sleep(1000);
  }
}

function buildWaContent(draft, buf) {
  const caption = draft.text && draft.text.trim() ? draft.text : undefined;
  if (draft.type === 'photo') return { image: buf, caption };
  if (draft.type === 'video') {
    const c = { video: buf, caption, mimetype: draft.mime || 'video/mp4' };
    if (draft.gif) c.gifPlayback = true;
    return c;
  }
  return { text: draft.text };
}

async function sendToGroup(s, jid, content) {
  let lastErr;
  for (let attempt = 0; attempt < 2; attempt++) {
    if (!(await waitConnected(s, 90000))) throw new Error('WhatsApp отключён');
    try {
      return await s.sock.sendMessage(jid, content);
    } catch (e) {
      lastErr = e;
      const m = shortErr(e);
      if (!/rate-overlimit|timed out|timeout|connection closed|connection lost|428|408|stream errored/i.test(m) || attempt === 1) break;
      await interruptibleSleep(s, 30000);
      if (s.stopBroadcast) break;
    }
  }
  throw lastErr;
}

async function broadcastMessage(chatId, s, target) {
  const id = Number(chatId);
  if (isUserBanned(id)) return;
  if (!s.sock || !s.isConnected) return bot.sendMessage(id, '❌ WhatsApp не подключен.').catch(() => {});

  // Синхронная блокировка для защиты от одновременного запуска нескольких рассылок
  if (s.broadcastLock || s.isBroadcasting) {
    return bot.sendMessage(id, '⏳ Рассылка уже идёт!', {
      reply_markup: { inline_keyboard: [[{ text: '🛑 Остановить рассылку', callback_data: 'b_stop' }]] }
    }).catch(() => {});
  }
  s.broadcastLock = true;

  try {
    // Проверка дневного лимита рассылок до запуска
    const quota = canUserBroadcast(id);
    if (!quota.allowed) {
      return await bot.sendMessage(id, LIMIT_EXCEEDED_TEXT).catch(() => {});
    }

    const draft = { ...s.draft };
    if (draft.type === 'text' && (!draft.text || !draft.text.trim())) {
      return await bot.sendMessage(id, '⚠️ Пустой текст.').catch(() => {});
    }
    if ((draft.type === 'photo' || draft.type === 'video') && !draft.fileId) {
      return await bot.sendMessage(id, '⚠️ Файл не найден, отправьте его заново.').catch(() => {});
    }

    try { await refreshGroupsCache(s); } catch (_) {}
    let pool = s.groupsCache;
    if (target.mode === 'one') pool = pool.filter((g) => shortId(g.id) === target.sid);
    else pool = pool.filter((g) => !s.excludedGroups.has(String(g.id)));

    if (!pool.length) return await bot.sendMessage(id, '⚠️ Нет групп для рассылки.').catch(() => {});

    const closedGroups = pool.filter((g) => g.closed);
    let open = pool.filter((g) => !g.closed);
    let closedCount = closedGroups.length;

    if (target.mode === 'rand') {
      for (let i = open.length - 1; i > 0; i--) { const j = Math.floor(Math.random() * (i + 1)); [open[i], open[j]] = [open[j], open[i]]; }
      open = open.slice(0, target.n || 10);
    }
    open.sort((a, b) => (b.size - a.size) || a.subject.localeCompare(b.subject, 'ru'));

    if (!open.length) {
      return await bot.sendMessage(id, `⚠️ Нет открытых для отправки групп: закрытых — ${closedCount}.`).catch(() => {});
    }

    let buf = null;
    if (draft.type === 'photo' || draft.type === 'video') {
      try {
        const link = await bot.getFileLink(draft.fileId);
        buf = await downloadBuffer(link);
      } catch (e) {
        const big = /too big/i.test(String(e?.message));
        await bot.sendMessage(id, big
          ? '❌ Файл больше 20 МБ — Telegram не даёт боту его скачать. Сожмите видео и отправьте заново.'
          : `❌ Не удалось скачать файл из Telegram: ${shortErr(e)}`).catch(() => {});
        return;
      }
    }

    // Повторная атомарная проверка прямо перед стартом и списание квоты на успешно запущенную рассылку
    const finalQuota = canUserBroadcast(id);
    if (!finalQuota.allowed) {
      return await bot.sendMessage(id, LIMIT_EXCEEDED_TEXT).catch(() => {});
    }
    consumeBroadcastQuota(id);

    // Фиксируем запущенную рассылку в историю для проверки в админ-панели (независимо от режима: 1, 10 или все группы)
    const historyEntry = createUserBroadcastEntry(id, {
      groupsCount: open.length,
      type: draft.type,
      isGif: Boolean(draft.gif),
      isDoc: Boolean(draft.asDoc),
      text: draft.text || '',
      fileId: draft.fileId || null
    });

    s.isBroadcasting = true;
    s.stopBroadcast = false;
    const stopKb = { inline_keyboard: [[{ text: '🛑 Остановить рассылку', callback_data: 'b_stop' }]] };
    let ok = 0, fail = 0, aborted = '';
    const reasons = new Map();
    const failedNames = [];

    const statusMsg = await bot.sendMessage(
      id,
      `⏳ Начинаю рассылку: ${open.length} групп (сначала самые большие), закрытых пропущено: ${closedCount}.`,
      { reply_markup: stopKb }
    ).catch(() => null);

    const content = buildWaContent(draft, buf);

    for (let i = 0; i < open.length; i++) {
      if (s.stopBroadcast || isUserBanned(id)) break;
      const g = open[i];
      try {
        await sendToGroup(s, g.id, content);
        ok++;

        let inviteLink = '';
        try {
          const code = await s.sock.groupInviteCode(g.id);
          if (code) inviteLink = `https://chat.whatsapp.com/${code}`;
        } catch (_) {}

        historyEntry.sentGroups.push({
          id: g.id,
          subject: g.subject,
          size: g.size,
          link: inviteLink
        });
        historyEntry.sentCount = ok;
        saveBroadcastHistory();
      } catch (e) {
        if (!s.isConnected && /отключён/.test(shortErr(e))) {
          aborted = 'WhatsApp отключился';
          break;
        }
        if (g.onlyAdminsWrite) {
          closedCount++;
        } else {
          fail++;
          const r = shortErr(e);
          reasons.set(r, (reasons.get(r) || 0) + 1);
          failedNames.push(safeTitle(g.subject, 25));
        }
      }
      if (statusMsg) {
        bot.editMessageText(
          `📤 Рассылка: ${i + 1} из ${open.length}\n✅ Отправлено: ${ok} | ❌ Ошибок: ${fail}\n🔒 Закрытых пропущено: ${closedCount}\n➡️ Последняя: ${safeTitle(g.subject, 30)} (${g.size} уч.)`,
          { chat_id: id, message_id: statusMsg.message_id, reply_markup: stopKb }
        ).catch(() => {});
      }
      if (i < open.length - 1 && !s.stopBroadcast && !isUserBanned(id)) {
        await interruptibleSleep(s, BROADCAST_DELAY_MS + Math.floor(Math.random() * 2000));
      }
    }

    const updatedQuota = canUserBroadcast(id);
    const quotaFooter = updatedQuota.unlimited
      ? `\n\n♾ Лимит рассылок: без ограничений`
      : `\n\n📊 Рассылок сегодня: ${updatedQuota.used} из ${updatedQuota.limit}`;

    const head = aborted ? `⚠️ Рассылка прервана: ${aborted}` : s.stopBroadcast ? '🛑 Рассылка остановлена!' : '✅ Рассылка завершена!';
    let res = `${head}\n\n📤 Отправлено: ${ok} из ${open.length}\n🔒 Пропущено закрытых: ${closedCount}\n❌ Ошибок: ${fail}${quotaFooter}`;
    if (reasons.size) {
      res += `\n\nПричины ошибок:\n` + [...reasons.entries()].sort((a, b) => b[1] - a[1]).slice(0, 5).map(([r, c]) => `• ${r} — ${c}`).join('\n');
    }
    if (failedNames.length) {
      res += `\n\nНе доставлено в: ${failedNames.slice(0, 15).join(', ')}${failedNames.length > 15 ? ` и ещё ${failedNames.length - 15}` : ''}`;
    }
    res = res.slice(0, 4000);
    if (statusMsg) {
      await bot.editMessageText(res, { chat_id: id, message_id: statusMsg.message_id }).catch(() => bot.sendMessage(id, res).catch(() => {}));
    } else {
      await bot.sendMessage(id, res).catch(() => {});
    }
  } finally {
    s.isBroadcasting = false;
    s.stopBroadcast = false;
    s.broadcastLock = false;
  }
}

async function sendDraftPreview(chatId, s, msgId = null) {
  const h = s.draft.type === 'photo' ? '🖼 Фото сохранено!' : s.draft.type === 'video' ? '🎬 Видео сохранено!' : '📝 Текст сохранён!';
  let body = s.draft.text || '(без подписи)';
  if (body.length > 3000) body = body.slice(0, 3000) + '…';
  const txt = `${h}\n\n${body}\n\n👇 Выберите действие:`;
  if (msgId) return bot.editMessageText(txt, { chat_id: chatId, message_id: msgId, reply_markup: getBroadcastMenuKeyboard(s) }).catch(() => {});
  return bot.sendMessage(chatId, txt, { reply_markup: getBroadcastMenuKeyboard(s) }).catch(() => {});
}

// ==================== ГЛАВНАЯ ПАНЕЛЬ ПОЛЬЗОВАТЕЛЯ ====================
async function sendMainPanel(id) {
  const s = getUserSession(id);
  s.step = 'IDLE';
  await ensureGroupsLoaded(id, s);

  const quota = canUserBroadcast(id);
  const limitInfo = quota.unlimited
    ? '♾ Без ограничений'
    : `${quota.used}/${quota.limit} в сутки`;

  const t =
    `👋 Панель управления WhatsApp\n\n` +
    `Статус WA: ${s.isConnected ? '🟢 Подключен' : '🔴 Не подключен'}\n` +
    `Групп: ${s.groupsCache.length} | Искл: ${s.excludedGroups.size}\n` +
    `Рассылки сегодня: ${limitInfo}\n` +
    `Слоты: ${Math.max(0, MAX_USERS - countConnectedClients())}/${MAX_USERS}\n\n` +
    `Отправьте текст, фото или видео (с подписью) для рассылки:`;

  await bot.sendMessage(id, t, getMainMenuKeyboard(id)).catch(() => {});
}

// ==================== TELEGRAM HANDLERS ====================
bot.onText(/^\/start/, async (msg) => {
  try {
    const id = Number(msg.chat.id);
    updateUserInfo(msg);

    if (isUserBanned(id)) {
      return bot.sendMessage(id, '⛔ Доступ закрыт.').catch(() => {});
    }

    await sendMainPanel(id);
  } catch (e) {
    console.error('/start handler', e);
  }
});

bot.on('message', async (msg) => {
  try {
    const id = Number(msg.chat.id);
    const text = msg.text ? msg.text.trim() : '';
    if (text.startsWith('/start')) return;

    updateUserInfo(msg);

    if (isUserBanned(id)) {
      return bot.sendMessage(id, '⛔ Доступ закрыт.').catch(() => {});
    }

    const s = getUserSession(id);
    if (MENU_BUTTONS.has(text)) s.step = 'IDLE';

    if (text === '👑 Админ-панель') {
      if (!isAdmin(id)) return;
      const v = buildAdminView(id, 0);
      return bot.sendMessage(id, v.text, { reply_markup: v.reply_markup }).catch(() => {});
    }

    if (text === 'Войти в аккаунт') {
      if (s.isConnected) return bot.sendMessage(id, '🟢 Уже подключен!', getMainMenuKeyboard(id)).catch(() => {});
      if (!isAdmin(id) && countConnectedClients() >= MAX_USERS && !fs.existsSync(getUserAuthDir(id))) {
        return bot.sendMessage(id, `⚠️ Все слоты заняты (${MAX_USERS}/${MAX_USERS}).`).catch(() => {});
      }
      s.step = 'AWAITING_PHONE';
      return bot.sendMessage(id, '📱 Введите номер телефона WhatsApp начиная с 7 (например: 79298892099):', {
        reply_markup: { inline_keyboard: [[{ text: '📷 Войти по QR-коду', callback_data: 'force_qr' }]] }
      }).catch(() => {});
    }

    if (text === 'Список групп') {
      if (!s.isConnected) return bot.sendMessage(id, '🔴 WhatsApp не подключен.').catch(() => {});
      await ensureGroupsLoaded(id, s);
      if (!s.groupsCache.length) return bot.sendMessage(id, '📭 Групп нет.').catch(() => {});
      let chunk = `📋 Ваши группы (${s.groupsCache.length}), по числу участников:\n🚫 — исключена, 🔒 — закрыта для писем\n\n`;
      for (let i = 0; i < s.groupsCache.length; i++) {
        const g = s.groupsCache[i];
        const line = `${i + 1}. ${g.subject} (${g.size})${s.excludedGroups.has(String(g.id)) ? ' 🚫' : ''}${g.closed ? ' 🔒' : ''}\n`;
        if ((chunk + line).length > 3800) { await bot.sendMessage(id, chunk).catch(() => {}); chunk = ''; }
        chunk += line;
      }
      if (chunk) await bot.sendMessage(id, chunk).catch(() => {});
      return;
    }

    if (text === 'Обновить список групп') {
      if (!s.isConnected) return bot.sendMessage(id, '🔴 WhatsApp не подключен.').catch(() => {});
      const w = await bot.sendMessage(id, '🔄 Обновляю и подтягиваю названия...').catch(() => null);
      try {
        await refreshGroupsCache(s);
        if (w) await bot.editMessageText(`✅ Обновлено! Групп: ${s.groupsCache.length}`, { chat_id: id, message_id: w.message_id }).catch(() => {});
      } catch (e) {
        if (w) await bot.editMessageText(`❌ Ошибка: ${e.message}`, { chat_id: id, message_id: w.message_id }).catch(() => {});
      }
      return;
    }

    if (text === 'Список исключение' || text === 'Список исключений') {
      if (!s.isConnected) return bot.sendMessage(id, '🔴 Сначала подключите WhatsApp.').catch(() => {});
      await ensureGroupsLoaded(id, s);
      if (!s.groupsCache.length) return bot.sendMessage(id, '📭 Групп нет.').catch(() => {});
      return renderExclusionsMenu(id, s, { mode: 'm', onlyExcl: false, query: '', page: 0, msgId: null });
    }

    if (text === 'Выйти из ватсап') {
      s.stopBroadcast = true;
      s.wasEverConnected = false;
      if (s.sock) { try { await s.sock.logout().catch(() => {}); } catch (_) {} }
      destroySocket(s);
      clearUserAuthFolder(id);
      s.groupsCache = [];
      return bot.sendMessage(id, '👋 Сессия удалена.', getMainMenuKeyboard(id)).catch(() => {});
    }

    if (s.step === 'AWAITING_EXCL_SEARCH' && text) {
      s.step = 'IDLE';
      await ensureGroupsLoaded(id, s);
      return renderExclusionsMenu(id, s, { query: text, page: 0 });
    }

    if (s.step === 'AWAITING_PHONE' && text) {
      let ph = text.replace(/\D/g, '');
      if (ph.length === 11 && ph.startsWith('8')) ph = '7' + ph.slice(1);
      if (ph.length < 10 || ph.length > 15) return bot.sendMessage(id, '⚠️ Введите корректный номер начиная с 7 (например: 79298892099):').catch(() => {});
      s.step = 'IDLE';
      await bot.sendMessage(id, `⏳ Запрашиваю код для +${ph}...`).catch(() => {});
      return startWhatsAppSession(id, { reset: true, phoneNumber: ph, forceQr: false });
    }

    let draft = null;
    let fileSize = 0;
    if (msg.photo?.length) {
      const ph = msg.photo[msg.photo.length - 1];
      draft = { type: 'photo', fileId: ph.file_id, text: msg.caption || '' };
      fileSize = ph.file_size || 0;
    } else if (msg.video) {
      draft = { type: 'video', fileId: msg.video.file_id, text: msg.caption || '', mime: msg.video.mime_type || 'video/mp4' };
      fileSize = msg.video.file_size || 0;
    } else if (msg.animation) {
      draft = { type: 'video', fileId: msg.animation.file_id, text: msg.caption || '', mime: msg.animation.mime_type || 'video/mp4', gif: true };
      fileSize = msg.animation.file_size || 0;
    } else if (msg.document && /^video\//.test(msg.document.mime_type || '')) {
      draft = { type: 'video', fileId: msg.document.file_id, text: msg.caption || '', mime: msg.document.mime_type, asDoc: true };
      fileSize = msg.document.file_size || 0;
    } else if (msg.document && /^image\//.test(msg.document.mime_type || '')) {
      draft = { type: 'photo', fileId: msg.document.file_id, text: msg.caption || '', asDoc: true };
      fileSize = msg.document.file_size || 0;
    } else if (text) {
      draft = { type: 'text', fileId: null, text };
    }
    if (!draft) return;

    if (!s.isConnected) return bot.sendMessage(id, '⚠️ Сначала подключите WhatsApp.', getMainMenuKeyboard(id)).catch(() => {});
    if (fileSize > TG_FILE_LIMIT) return bot.sendMessage(id, '⚠️ Файл больше 20 МБ — Telegram не даёт боту такие файлы скачивать. Сожмите видео и отправьте заново.').catch(() => {});
    await ensureGroupsLoaded(id, s);
    s.draft = draft;
    return sendDraftPreview(id, s);
  } catch (e) {
    console.error('message handler', e);
  }
});

// ==================== CALLBACK QUERIES ====================
bot.on('callback_query', async (q) => {
  try {
    if (!q.message) return bot.answerCallbackQuery(q.id).catch(() => {});
    const id = Number(q.message.chat.id);
    const msgId = q.message.message_id;
    const data = q.data || '';
    const ack = (opts) => bot.answerCallbackQuery(q.id, opts).catch(() => {});

    if (q.from && Number(q.from.id) === id) {
      updateUserInfo(q.from);
    }

    // Обязательная проверка бана при каждом нажатии кнопки
    if (!isOwner(id) && isUserBanned(id)) {
      return ack({ text: '⛔ Доступ закрыт.', show_alert: true });
    }

    const s = getUserSession(id);
    if (data === 'noop') return ack();

    if (data.startsWith('copy_code:')) {
      const code = data.split(':')[1] || s.lastPairingCode || '';
      await ack({ text: 'Код скопирован' });
      return bot.sendMessage(id, `<code>${code}</code>`, { parse_mode: 'HTML' }).catch(() => {});
    }

    if (data === 'b_stop') {
      if (s.isBroadcasting) {
        s.stopBroadcast = true;
        return ack({ text: '🛑 Останавливаю рассылку...' });
      }
      return ack({ text: 'Рассылка завершена' });
    }

    // --- Админ-панель ---
    if (data.startsWith('adm_')) {
      if (!isAdmin(id)) return ack({ text: '⛔ Нет прав!', show_alert: true });

      const showList = (page) => {
        const v = buildAdminView(id, page);
        return bot.editMessageText(v.text, { chat_id: id, message_id: msgId, reply_markup: v.reply_markup }).catch(() => {});
      };
      const showCard = (tid, page) => {
        const v = buildUserCardView(tid, page);
        return bot.editMessageText(v.text, { chat_id: id, message_id: msgId, reply_markup: v.reply_markup }).catch(() => {});
      };

      if (data.startsWith('adm_pg:')) {
        await ack();
        return showList(parseInt(data.split(':')[1], 10) || 0);
      }

      const [act, tidStr, pageStr, extraParam] = data.split(':');
      const tid = Number(tidStr);
      const page = parseInt(pageStr, 10) || 0;
      if (!tid || tid === id || isOwner(tid)) {
        return ack({ text: '⛔ Нет прав!', show_alert: true });
      }

      if (act === 'adm_card') {
        await ack();
        return showCard(tid, page);
      }

      if (act === 'adm_check') {
        const offset = parseInt(extraParam, 10) || 0;
        await ack();
        return sendUserBroadcastHistoryToAdmin(id, tid, page, offset, msgId);
      }

      const ts = sessions.get(tid);
      const rec = getUserRecord(tid);

      if (act === 'adm_lim_off') {
        rec.unlimitedBroadcasts = true;
        saveUsersMeta();
        bot.sendMessage(tid, '♾ Администратор снял для вас суточный лимит рассылок!').catch(() => {});
        await ack({ text: '♾ Ограничения сняты' });
        return extraParam === 'card' ? showCard(tid, page) : showList(page);
      }

      if (act === 'adm_lim_on') {
        rec.unlimitedBroadcasts = false;
        saveUsersMeta();
        bot.sendMessage(tid, '📊 Для вас установлен стандартный лимит: 5 рассылок в сутки.').catch(() => {});
        await ack({ text: '📊 Стандартный лимит возвращён' });
        return extraParam === 'card' ? showCard(tid, page) : showList(page);
      }

      if (act === 'adm_ban' || act === 'adm_del') {
        if (ts) {
          ts.stopBroadcast = true;
          ts.wasEverConnected = false;
          if (ts.sock) { try { await ts.sock.logout().catch(() => {}); } catch (_) {} }
          destroySocket(ts);
          ts.groupsCache = [];
        }
        clearUserAuthFolder(tid);
      }

      if (act === 'adm_ban') {
        bannedUsers.add(tid);
        saveBanned();
        bot.sendMessage(tid, '⛔ Доступ закрыт.').catch(() => {});
        await ack({ text: '🔨 Пользователь заблокирован' });
        return extraParam === 'card' ? showCard(tid, page) : showList(page);
      }

      if (act === 'adm_unban') {
        bannedUsers.delete(tid);
        saveBanned();
        bot.sendMessage(tid, '✅ Доступ открыт! Нажмите /start', getMainMenuKeyboard(tid)).catch(() => {});
        await ack({ text: '✅ Пользователь разблокирован' });
        return extraParam === 'card' ? showCard(tid, page) : showList(page);
      }

      if (act === 'adm_del') {
        sessions.delete(tid);
        bannedUsers.delete(tid);
        usersMeta.delete(tid);
        broadcastHistory.delete(tid);
        saveBanned();
        saveUsersMeta();
        saveBroadcastHistory();
        try { fs.rmSync(getUserExclPath(tid), { force: true }); } catch (_) {}
        await ack({ text: '🗑 Пользователь удалён' });
        return showList(page);
      }

      await ack({ text: 'Готово' });
      return showList(page);
    }

    if (data === 'force_qr') {
      s.step = 'IDLE';
      await ack();
      return startWhatsAppSession(id, { reset: true, phoneNumber: null, forceQr: true });
    }

    await ensureGroupsLoaded(id, s);

    if (data === 'b_back') {
      await ack();
      return sendDraftPreview(id, s, msgId);
    }
    if (data.startsWith('b_one_page:')) {
      const p = parseInt(data.split(':')[1], 10) || 0;
      await ack();
      return bot.editMessageText(`🎯 Выберите группу (Стр. ${p + 1}), 🔒 — закрыта для писем:`, {
        chat_id: id, message_id: msgId, reply_markup: buildSingleGroupKeyboard(s, p)
      }).catch(() => {});
    }
    if (data.startsWith('send_one:')) {
      const sid = data.slice('send_one:'.length);
      if (!findGroupByShort(s, sid)) return ack({ text: 'Группа не найдена, обновите список', show_alert: true });
      const quota = canUserBroadcast(id);
      if (!quota.allowed) {
        await ack({ text: '⛔ Достигнут дневной лимит (5/сут)', show_alert: true });
        return bot.sendMessage(id, LIMIT_EXCEEDED_TEXT).catch(() => {});
      }
      await ack();
      return broadcastMessage(id, s, { mode: 'one', sid });
    }
    if (data === 'b_rand10') {
      const quota = canUserBroadcast(id);
      if (!quota.allowed) {
        await ack({ text: '⛔ Достигнут дневной лимит (5/сут)', show_alert: true });
        return bot.sendMessage(id, LIMIT_EXCEEDED_TEXT).catch(() => {});
      }
      await ack();
      return broadcastMessage(id, s, { mode: 'rand', n: 10 });
    }
    if (data === 'b_all') {
      const quota = canUserBroadcast(id);
      if (!quota.allowed) {
        await ack({ text: '⛔ Достигнут дневной лимит (5/сут)', show_alert: true });
        return bot.sendMessage(id, LIMIT_EXCEEDED_TEXT).catch(() => {});
      }
      await ack();
      return broadcastMessage(id, s, { mode: 'all' });
    }

    // --- Исключения ---
    if (data.startsWith('excl_open:')) {
      await ack();
      const mode = data.split(':')[1] === 'b' ? 'b' : 'm';
      return renderExclusionsMenu(id, s, { mode, onlyExcl: false, query: '', page: 0, msgId });
    }
    if (data.startsWith('excl_pg:')) {
      await ack();
      return renderExclusionsMenu(id, s, { page: parseInt(data.split(':')[1], 10) || 0, msgId });
    }
    if (data === 'excl_search') {
      s.step = 'AWAITING_EXCL_SEARCH';
      s.exclState = { ...s.exclState, msgId };
      await ack();
      return bot.sendMessage(id, '🔍 Напишите часть названия группы, которую нужно найти:').catch(() => {});
    }
    if (data === 'excl_rq') {
      await ack();
      return renderExclusionsMenu(id, s, { query: '', page: 0, msgId });
    }
    if (data.startsWith('excl_flt:')) {
      await ack();
      return renderExclusionsMenu(id, s, { onlyExcl: data.split(':')[1] === '1', page: 0, msgId });
    }
    if (data.startsWith('excl_tog:')) {
      const g = findGroupByShort(s, data.slice('excl_tog:'.length));
      if (!g) return ack({ text: 'Группа не найдена, обновите список групп', show_alert: true });
      const gid = String(g.id);
      if (s.excludedGroups.has(gid)) {
        s.excludedGroups.delete(gid);
        await ack({ text: '✅ Возвращена в рассылку' });
      } else {
        s.excludedGroups.add(gid);
        await ack({ text: '🚫 Добавлена в исключения' });
      }
      saveExcluded(id, s);
      return renderExclusionsMenu(id, s, { msgId });
    }
    if (data === 'excl_clear') {
      s.excludedGroups.clear();
      saveExcluded(id, s);
      await ack({ text: '✅ Все исключения очищены!' });
      return renderExclusionsMenu(id, s, { onlyExcl: false, page: 0, msgId });
    }

    return ack();
  } catch (e) {
    console.error('callback handler', e);
  }
});

// ==================== СТАРТ СЕССИЙ ====================
(async () => {
  await startPolling();
  try {
    for (const f of fs.readdirSync(__dirname)) {
      if (!f.startsWith('auth_info_')) continue;
      const id = Number(f.replace('auth_info_', ''));
      const cf = path.join(__dirname, f, 'creds.json');
      if (id && !isUserBanned(id) && fs.existsSync(cf)) {
        try {
          if (JSON.parse(fs.readFileSync(cf, 'utf-8'))?.registered) {
            startWhatsAppSession(id, { reset: false });
            await sleep(1500);
          } else clearUserAuthFolder(id);
        } catch (_) { clearUserAuthFolder(id); }
      } else if (id && isUserBanned(id)) {
        clearUserAuthFolder(id);
      }
    }
  } catch (e) { console.error('restore sessions', e.message); }
})();
