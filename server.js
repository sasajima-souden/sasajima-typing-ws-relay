// 笹嶋工業株式会社 公式タイピングバトル - SPFx用 ステートレスWebSocket対戦中継サーバー
// Render無料枠対応（ゼロ依存・CORS対応・WSSハートビート対応・永続データはSharePointリスト側で保持）
const http = require('http');
const crypto = require('crypto');

const PORT = Number(process.env.PORT) || 3000;
const ALLOWED_ORIGINS = process.env.ALLOWED_ORIGINS || 'https://ssjm.sharepoint.com';
const ALLOWED_MAX_HPS = [150, 250, 400];
const HP_TO_DURATION = { 150: 120, 250: 240, 400: 360 };
const DEFAULT_MAX_HP = 250;
const ALLOWED_DIFFS = ['easy', 'normal', 'hard', 'kanji', 'english', 'english_hard', 'symbols', 'p_dash', 'all'];
const WS_GUID = '258EAFA5-E914-47DA-95CA-C5AB0DC85B11';

function normalizeOrigin(origin) {
  return String(origin || '').trim().replace(/\/+$/, '').toLowerCase();
}

function isOriginAllowed(origin) {
  if (ALLOWED_ORIGINS.trim() === '*') return true;
  const norm = normalizeOrigin(origin);
  if (!norm) return false;
  const allowedList = ALLOWED_ORIGINS.split(',').map(normalizeOrigin).filter(Boolean);
  return allowedList.includes(norm);
}

function setCorsHeaders(req, res) {
  const origin = req.headers.origin || '';
  if (isOriginAllowed(origin)) {
    res.setHeader('Access-Control-Allow-Origin', origin || '*');
  }
  res.setHeader('Access-Control-Allow-Methods', 'GET, POST, OPTIONS');
  res.setHeader('Access-Control-Allow-Headers', 'Content-Type');
}

function sanitizeAvatar(raw) {
  if (typeof raw !== 'string') return '';
  if (raw.startsWith('https://') || raw.startsWith('data:image/')) {
    return raw.slice(0, 30000);
  }
  return '';
}

class WSClient {
  constructor(socket, id) {
    this.socket = socket;
    this.id = id;
    this.name = 'プレイヤー';
    this.email = '';
    this.tabId = '';
    this.rankTitle = '見習い';
    this.avatar = '';
    this.channel = 'normal'; // 'normal' | 'break'
    this.roomId = null;
    this.ready = false;
    this.hp = DEFAULT_MAX_HP;
    this.maxHp = DEFAULT_MAX_HP;
    this.burst = 0;
    this.score = 0;
    this.combo = 0;
    this.maxCombo = 0;
    this.correctChars = 0;
    this.missCount = 0;
    this.wordsCleared = 0;
    this.currentWordIndex = 0;
    this.currentProgress = 0;
    this._buffer = Buffer.alloc(0);
    this._fragments = [];
    this._fragmentOpcode = 0;
    this.missedPings = 0;
    this.lastSeen = Date.now();
    this._closed = false;

    socket.on('data', (chunk) => this._onData(chunk));
    socket.on('close', () => this._handleClose());
    socket.on('error', () => this._handleClose());
  }

  sendJSON(obj) {
    if (this._closed || this.socket.destroyed) return;
    const payload = Buffer.from(JSON.stringify(obj), 'utf8');
    this._sendFrame(0x1, payload);
  }

  ping() {
    if (this._closed || this.socket.destroyed) return;
    this._sendFrame(0x9, Buffer.alloc(0));
  }

  _sendFrame(opcode, payload) {
    if (this._closed || this.socket.destroyed) return;
    const len = payload.length;
    let header;
    if (len < 126) {
      header = Buffer.alloc(2);
      header[0] = 0x80 | opcode;
      header[1] = len;
    } else if (len < 65536) {
      header = Buffer.alloc(4);
      header[0] = 0x80 | opcode;
      header[1] = 126;
      header.writeUInt16BE(len, 2);
    } else {
      header = Buffer.alloc(10);
      header[0] = 0x80 | opcode;
      header[1] = 127;
      header.writeBigUInt64BE(BigInt(len), 2);
    }
    try {
      this.socket.write(Buffer.concat([header, payload]));
    } catch {
      this._handleClose();
    }
  }

  _onData(chunk) {
    this._buffer = Buffer.concat([this._buffer, chunk]);
    while (this._buffer.length >= 2) {
      const firstByte = this._buffer[0];
      const secondByte = this._buffer[1];
      const fin = (firstByte & 0x80) !== 0;
      const opcode = firstByte & 0x0f;
      const masked = (secondByte & 0x80) !== 0;
      let payloadLen = secondByte & 0x7f;
      let offset = 2;

      if (payloadLen === 126) {
        if (this._buffer.length < 4) return;
        payloadLen = this._buffer.readUInt16BE(2);
        offset = 4;
      } else if (payloadLen === 127) {
        if (this._buffer.length < 10) return;
        payloadLen = Number(this._buffer.readBigUInt64BE(2));
        offset = 10;
      }

      const maskLen = masked ? 4 : 0;
      const frameLen = offset + maskLen + payloadLen;
      if (this._buffer.length < frameLen) return;

      let payload = this._buffer.subarray(offset + maskLen, frameLen);
      if (masked) {
        const mask = this._buffer.subarray(offset, offset + 4);
        const unmasked = Buffer.alloc(payloadLen);
        for (let i = 0; i < payloadLen; i++) {
          unmasked[i] = payload[i] ^ mask[i % 4];
        }
        payload = unmasked;
      }

      this._buffer = this._buffer.subarray(frameLen);
      this.missedPings = 0;
      this.lastSeen = Date.now();

      if (opcode === 0x8) {
        this._sendFrame(0x8, Buffer.alloc(0));
        this.socket.end();
        this._handleClose();
        return;
      } else if (opcode === 0x9) {
        this._sendFrame(0xA, payload);
      } else if (opcode === 0xA) {
        // Pong received
        this.missedPings = 0;
      } else if (opcode === 0x1 || opcode === 0x0) {
        if (opcode === 0x1) {
          this._fragments = [payload];
          this._fragmentOpcode = 0x1;
        } else if (this._fragmentOpcode === 0x1) {
          this._fragments.push(payload);
        }
        if (fin && this._fragmentOpcode === 0x1) {
          const fullPayload = Buffer.concat(this._fragments);
          this._fragments = [];
          this._fragmentOpcode = 0;
          try {
            const msg = JSON.parse(fullPayload.toString('utf8'));
            handleClientMessage(this, msg);
          } catch {}
        }
      }
    }
  }

  _handleClose() {
    if (this._closed) return;
    this._closed = true;
    clients.delete(this.id);
    leaveRoom(this);
  }
}

const clients = new Map();
const rooms = new Map();
const lobbyChats = { normal: [], break: [] };
let nextClientId = 1;

function generateRoomCode() {
  const chars = 'ABCDEFGHJKLMNPQRSTUVWXYZ23456789';
  let code = '';
  do {
    code = '';
    for (let i = 0; i < 4; i++) code += chars[Math.floor(Math.random() * chars.length)];
  } while (rooms.has(code));
  return code;
}

function getPublicRoomsList(channel) {
  const list = [];
  for (const room of rooms.values()) {
    if (room.channel === channel && room.status === 'waiting' && room.players.length < 2) {
      list.push({
        id: room.id,
        hostName: room.players[0]?.name || 'ホスト',
        difficulty: room.settings.difficulty,
        inputMode: room.settings.inputMode,
        duration: room.settings.duration,
        maxHp: room.settings.maxHp,
        playerCount: room.players.length,
      });
    }
  }
  return list;
}

function broadcastRoomList(channel) {
  const list = getPublicRoomsList(channel);
  for (const c of clients.values()) {
    if (!c.roomId && c.channel === channel) {
      c.sendJSON({ type: 'room_list', rooms: list });
    }
  }
}

function serializeRoom(room) {
  return {
    id: room.id,
    channel: room.channel,
    hostId: room.hostId,
    status: room.status,
    settings: room.settings,
    seed: room.seed,
    startTime: room.startTime,
    currentWordIndex: room.currentWordIndex || 0,
    chatHistory: room.chat || [],
    players: room.players.map((p) => ({
      id: p.id,
      name: p.name,
      email: p.email,
      rankTitle: p.rankTitle || '見習い',
      avatar: p.avatar || '',
      ready: p.ready,
      hp: p.hp,
      maxHp: p.maxHp,
      burst: p.burst || 0,
      score: p.score,
      combo: p.combo,
      maxCombo: p.maxCombo,
      correctChars: p.correctChars,
      missCount: p.missCount,
      wordsCleared: p.wordsCleared,
      currentWordIndex: p.currentWordIndex,
      currentProgress: p.currentProgress,
    })),
  };
}

function broadcastRoom(room, message) {
  for (const p of room.players) p.sendJSON(message);
}

function resetPlayerBattleState(player, maxHp = DEFAULT_MAX_HP) {
  player.hp = maxHp;
  player.maxHp = maxHp;
  player.burst = 0;
  player.score = 0;
  player.combo = 0;
  player.maxCombo = 0;
  player.correctChars = 0;
  player.missCount = 0;
  player.wordsCleared = 0;
  player.currentWordIndex = 0;
  player.currentProgress = 0;
  player.ready = false;
}

function leaveRoom(client) {
  if (!client.roomId) return;
  const room = rooms.get(client.roomId);
  client.roomId = null;
  if (!room) return;

  room.players = room.players.filter((p) => p.id !== client.id);
  if (room.players.length === 0) {
    if (room.timer) clearTimeout(room.timer);
    if (room.countdownTimer) clearTimeout(room.countdownTimer);
    rooms.delete(room.id);
  } else {
    if (room.hostId === client.id) room.hostId = room.players[0].id;
    if (room.status === 'playing' || room.status === 'countdown') {
      if (room.timer) clearTimeout(room.timer);
      if (room.countdownTimer) clearTimeout(room.countdownTimer);
      room.status = 'finished';
      const survivor = room.players[0];
      broadcastRoom(room, {
        type: 'match_end',
        reason: 'opponent_left',
        winnerId: survivor.id,
        room: serializeRoom(room),
      });
    } else {
      room.status = 'waiting';
      room.players.forEach((p) => { p.ready = false; });
      broadcastRoom(room, { type: 'room_update', room: serializeRoom(room) });
    }
  }
  broadcastRoomList(room.channel);
}

function startMatchCountdown(room) {
  room.status = 'countdown';
  room.seed = Math.floor(Math.random() * 1e9);
  room.currentWordIndex = 0;
  const maxHp = room.settings.maxHp || DEFAULT_MAX_HP;
  room.players.forEach((p) => resetPlayerBattleState(p, maxHp));

  broadcastRoom(room, {
    type: 'match_countdown',
    seconds: 3,
    seed: room.seed,
    room: serializeRoom(room),
  });

  room.countdownTimer = setTimeout(() => {
    if (!rooms.has(room.id) || room.players.length < 2) return;
    room.status = 'playing';
    room.startTime = Date.now();
    broadcastRoom(room, {
      type: 'match_start',
      startTime: room.startTime,
      duration: room.settings.duration,
      seed: room.seed,
      room: serializeRoom(room),
    });

    room.timer = setTimeout(() => finishMatch(room, 'timeout'), room.settings.duration * 1000 + 300);
  }, 3000);
}

function finishMatch(room, reason) {
  if (!room || room.status !== 'playing') return;
  if (room.timer) {
    clearTimeout(room.timer);
    room.timer = null;
  }
  room.status = 'finished';

  const [p1, p2] = room.players;
  let winnerId = null;
  if (p1 && p2) {
    if (p1.hp !== p2.hp) winnerId = p1.hp > p2.hp ? p1.id : p2.id;
    else if (p1.score !== p2.score) winnerId = p1.score > p2.score ? p1.id : p2.id;
  } else if (p1) {
    winnerId = p1.id;
  }

  broadcastRoom(room, {
    type: 'match_end',
    reason,
    winnerId,
    room: serializeRoom(room),
  });
}

function applyIdentity(client, msg) {
  if (msg.name) client.name = String(msg.name).trim().slice(0, 24) || client.name;
  if (msg.email) client.email = String(msg.email).trim().slice(0, 80);
  if (msg.tabId) client.tabId = String(msg.tabId).trim().slice(0, 48);
  if (msg.rankTitle) client.rankTitle = String(msg.rankTitle).trim().slice(0, 20) || client.rankTitle;
  if (typeof msg.avatar === 'string') client.avatar = sanitizeAvatar(msg.avatar);
  if (msg.channel === 'normal' || msg.channel === 'break') client.channel = msg.channel;
}

function getUserIdentityKey(client) {
  const raw = (client.email || client.name || '').trim().toLowerCase();
  if (!raw || raw === 'ゲスト' || raw === 'プレイヤー' || /^プレイヤー\d+$/.test(raw)) return '';
  return raw;
}

function enforceSingleSession(client, forceTakeover = false) {
  const myKey = getUserIdentityKey(client);
  if (!myKey) return true;
  const now = Date.now();
  for (const other of Array.from(clients.values())) {
    if (other.id === client.id) continue;
    if (getUserIdentityKey(other) === myKey) {
      // 同一タブ再接続 または 12秒以上ハートビートがない幽霊セッションは静かに削除して許可
      const isSameTabReconnect = Boolean(client.tabId && other.tabId && client.tabId === other.tabId);
      const isStaleGhost = now - (other.lastSeen || 0) > 12000;
      if (isSameTabReconnect || isStaleGhost) {
        leaveRoom(other);
        try {
          other.socket.end();
        } catch {}
        other._handleClose();
        continue;
      }

      if (forceTakeover) {
        // ユーザーが明示的に「この端末で使う」を押した場合のみ古い端末を切断
        // Renderプロキシ経由でも確実に通知フレームが届くよう、先にマップから除外し300ms後にソケットを閉じる
        other.sendJSON({
          type: 'session_replaced',
          message: '別の端末で「この端末で使う」が選択されたため、この画面を終了しました。',
        });
        clients.delete(other.id);
        leaveRoom(other);
        other._closed = true;
        setTimeout(() => {
          try {
            other.socket.end();
          } catch {}
        }, 300);
      } else {
        // 先勝ち：既存の端末（プレイ中含む）は絶対に中断させず、後から来た2台目をブロック
        client.sendJSON({
          type: 'session_replaced',
          message: 'すでに別の端末またはタブで同じユーザーが接続中です。同時アクセスはできません。',
        });
        clients.delete(client.id);
        leaveRoom(client);
        client._closed = true;
        setTimeout(() => {
          try {
            client.socket.end();
          } catch {}
        }, 300);
        return false;
      }
    }
  }
  return true;
}

function cleanupDuplicateWaitingRooms(client) {
  const myKey = (client.email || client.name || '').trim().toLowerCase();
  if (!myKey) return;
  for (const room of Array.from(rooms.values())) {
    if (room.status === 'waiting' && room.players.length === 1) {
      const host = room.players[0];
      const hostKey = (host.email || host.name || '').trim().toLowerCase();
      if (hostKey && hostKey === myKey && host.id !== client.id) {
        leaveRoom(host);
      }
    }
  }
}

function handleClientMessage(client, msg) {
  client.lastSeen = Date.now();
  if (msg.type === 'hb') return;
  switch (msg.type) {
    case 'set_name': {
      applyIdentity(client, msg);
      if (!enforceSingleSession(client, Boolean(msg.forceTakeover))) return;
      client.sendJSON({
        type: 'welcome',
        id: client.id,
        name: client.name,
        rooms: getPublicRoomsList(client.channel),
        lobbyChat: lobbyChats[client.channel] || [],
      });
      break;
    }

    case 'get_rooms': {
      if (msg.channel === 'normal' || msg.channel === 'break') client.channel = msg.channel;
      client.sendJSON({ type: 'room_list', rooms: getPublicRoomsList(client.channel) });
      break;
    }

    case 'create_room': {
      leaveRoom(client);
      applyIdentity(client, msg);
      if (!enforceSingleSession(client, false)) return;
      cleanupDuplicateWaitingRooms(client);
      const roomId = generateRoomCode();
      const chosenMaxHp = ALLOWED_MAX_HPS.includes(Number(msg.maxHp)) ? Number(msg.maxHp) : DEFAULT_MAX_HP;
      const settings = {
        difficulty: ALLOWED_DIFFS.includes(msg.difficulty) ? msg.difficulty : 'normal',
        inputMode: ['romaji', 'ime'].includes(msg.inputMode) ? msg.inputMode : 'romaji',
        maxHp: chosenMaxHp,
        duration: HP_TO_DURATION[chosenMaxHp],
      };
      resetPlayerBattleState(client, chosenMaxHp);
      const room = {
        id: roomId,
        channel: client.channel,
        hostId: client.id,
        status: 'waiting',
        settings,
        seed: 0,
        startTime: 0,
        currentWordIndex: 0,
        timer: null,
        countdownTimer: null,
        chat: [],
        players: [client],
      };
      rooms.set(roomId, room);
      client.roomId = roomId;
      client.sendJSON({ type: 'room_joined', room: serializeRoom(room) });
      broadcastRoomList(room.channel);
      break;
    }

    case 'join_room': {
      const code = String(msg.roomId || '').trim().toUpperCase();
      const room = rooms.get(code);
      console.log(`[WS] join_room from=${client.id}(${msg.name || client.name}) code=${code} found=${Boolean(room)}`);
      if (!room) {
        client.sendJSON({ type: 'error', message: `ルーム「${code}」が見つかりません。` });
        return;
      }
      if (room.players.length >= 2) {
        client.sendJSON({ type: 'error', message: 'このルームは満員です。' });
        return;
      }
      if (room.status !== 'waiting') {
        client.sendJSON({ type: 'error', message: 'このルームは対戦中です。' });
        return;
      }
      applyIdentity(client, msg);
      const myKey = getUserIdentityKey(client);
      const hostKey = room.players[0] ? getUserIdentityKey(room.players[0]) : '';
      if (myKey && hostKey && myKey === hostKey) {
        client.sendJSON({ type: 'error', message: '同一ユーザー同士では対戦できません。' });
        return;
      }
      if (!enforceSingleSession(client, false)) return;
      leaveRoom(client);
      resetPlayerBattleState(client, room.settings.maxHp || DEFAULT_MAX_HP);
      room.players.push(client);
      client.roomId = room.id;
      console.log(`[WS] joined room=${room.id} players=${room.players.map((p) => p.name).join(',')}`);
      broadcastRoom(room, { type: 'room_joined', room: serializeRoom(room) });
      broadcastRoomList(room.channel);
      break;
    }

    case 'leave_room': {
      leaveRoom(client);
      client.sendJSON({ type: 'room_left' });
      break;
    }

    case 'toggle_ready': {
      const room = rooms.get(client.roomId);
      if (!room || (room.status !== 'waiting' && room.status !== 'finished')) return;
      if (room.status === 'finished') room.status = 'waiting';
      client.ready = !client.ready;
      broadcastRoom(room, { type: 'room_update', room: serializeRoom(room) });
      if (room.players.length === 2 && room.players.every((p) => p.ready)) {
        startMatchCountdown(room);
      }
      break;
    }

    case 'lobby_chat': {
      const text = String(msg.text || '').trim().slice(0, 200);
      if (!text) return;
      applyIdentity(client, msg);
      const entry = {
        id: `${Date.now()}_${Math.random().toString(36).slice(2, 7)}`,
        senderName: client.name,
        senderRank: client.rankTitle || '見習い',
        senderAvatar: client.avatar || '',
        text,
        timestamp: Date.now(),
      };
      const ch = lobbyChats[client.channel] || (lobbyChats[client.channel] = []);
      ch.push(entry);
      if (ch.length > 50) ch.splice(0, ch.length - 50);
      for (const c of clients.values()) {
        if (!c.roomId && c.channel === client.channel) {
          c.sendJSON({ type: 'lobby_chat_message', message: entry });
        }
      }
      break;
    }

    case 'room_chat': {
      const room = rooms.get(client.roomId);
      if (!room) return;
      const text = String(msg.text || '').trim().slice(0, 200);
      if (!text) return;
      applyIdentity(client, msg);
      const entry = {
        id: `${Date.now()}_${Math.random().toString(36).slice(2, 7)}`,
        senderName: client.name,
        senderRank: client.rankTitle || '見習い',
        senderAvatar: client.avatar || '',
        text,
        timestamp: Date.now(),
      };
      room.chat.push(entry);
      if (room.chat.length > 60) room.chat.shift();
      broadcastRoom(room, { type: 'room_chat_message', message: entry });
      break;
    }

    case 'progress_update': {
      const room = rooms.get(client.roomId);
      if (!room || room.status !== 'playing') return;
      client.currentWordIndex = Number(msg.wordIndex) || 0;
      client.currentProgress = Number(msg.progress) || 0;
      client.score = Number(msg.score) || client.score;
      client.combo = Number(msg.combo) || 0;
      client.maxCombo = Math.max(client.maxCombo, client.combo);
      client.correctChars = Number(msg.correctChars) || client.correctChars;
      client.missCount = Number(msg.missCount) || client.missCount;
      if (typeof msg.burst === 'number') {
        client.burst = Math.max(0, Math.min(100, Math.round(msg.burst)));
      }
      const opponent = room.players.find((p) => p.id !== client.id);
      if (opponent) {
        opponent.sendJSON({
          type: 'opponent_progress',
          playerId: client.id,
          wordIndex: client.currentWordIndex,
          progress: client.currentProgress,
          currentWord: typeof msg.currentWord === 'string' ? msg.currentWord.slice(0, 60) : '',
          typedText: typeof msg.typedText === 'string' ? msg.typedText.slice(0, 120) : '',
          remainingText: typeof msg.remainingText === 'string' ? msg.remainingText.slice(0, 120) : '',
          score: client.score,
          combo: client.combo,
          burst: client.burst,
          correctChars: client.correctChars,
          missCount: client.missCount,
        });
      }
      break;
    }

    case 'burst_attack': {
      const room = rooms.get(client.roomId);
      if (!room || room.status !== 'playing') return;
      client.burst = 0;
      const maxHp = room.settings.maxHp || DEFAULT_MAX_HP;
      const power = maxHp <= 150 ? 12 : maxHp <= 250 ? 18 : 25;
      client.hp = Math.min(client.maxHp, client.hp + power);
      const opponent = room.players.find((p) => p.id !== client.id);
      if (opponent) {
        opponent.hp = Math.max(0, opponent.hp - power);
        const jammerTypes = ['fog', 'hide_reading', 'shake_text'];
        const jammer = jammerTypes[Math.floor(Math.random() * jammerTypes.length)];
        broadcastRoom(room, {
          type: 'burst_event',
          attackerId: client.id,
          targetId: opponent.id,
          damage: power,
          heal: power,
          jammer,
          room: serializeRoom(room),
        });
        if (opponent.hp <= 0) finishMatch(room, 'ko');
      }
      break;
    }

    case 'jammer_attack': {
      const room = rooms.get(client.roomId);
      if (!room || room.status !== 'playing') return;
      const opponent = room.players.find((p) => p.id !== client.id);
      if (opponent) {
        const allowed = ['fog', 'hide_reading', 'shake_text'];
        const jammer = allowed.includes(msg.jammer)
          ? msg.jammer
          : allowed[Math.floor(Math.random() * allowed.length)];
        broadcastRoom(room, {
          type: 'jammer_event',
          attackerId: client.id,
          targetId: opponent.id,
          jammer,
        });
      }
      break;
    }

    case 'word_completed': {
      const room = rooms.get(client.roomId);
      if (!room || room.status !== 'playing') return;
      const submittedIndex = Number(msg.wordIndex);
      if (Number.isFinite(submittedIndex) && submittedIndex !== room.currentWordIndex) {
        return;
      }
      const charLength = Math.max(1, Math.min(40, Number(msg.charLength) || 5));
      client.wordsCleared += 1;
      client.score = Number(msg.score) || client.score;
      client.combo = Number(msg.combo) || client.combo;
      client.maxCombo = Math.max(client.maxCombo, client.combo);
      client.correctChars = Number(msg.correctChars) || client.correctChars;
      client.missCount = Number(msg.missCount) || client.missCount;

      room.currentWordIndex += 1;
      room.players.forEach((p) => {
        p.currentWordIndex = room.currentWordIndex;
        p.currentProgress = 0;
      });

      const comboBonus = Math.min(8, Math.floor(client.combo / 10));
      const damage = Math.max(4, Math.min(22, Math.round(charLength * 1.1) + comboBonus));
      const opponent = room.players.find((p) => p.id !== client.id);
      if (opponent) {
        opponent.hp = Math.max(0, opponent.hp - damage);
        broadcastRoom(room, {
          type: 'attack_event',
          attackerId: client.id,
          targetId: opponent.id,
          damage,
          nextWordIndex: room.currentWordIndex,
          room: serializeRoom(room),
        });
        if (opponent.hp <= 0) finishMatch(room, 'ko');
      }
      break;
    }
  }
}

const server = http.createServer((req, res) => {
  setCorsHeaders(req, res);
  if (req.method === 'OPTIONS') {
    res.writeHead(204);
    res.end();
    return;
  }
  const reqUrl = new URL(req.url, `http://${req.headers.host || 'localhost'}`);
  if (reqUrl.pathname === '/api/health' || reqUrl.pathname === '/') {
    res.writeHead(200, { 'Content-Type': 'application/json; charset=utf-8', 'Cache-Control': 'no-cache' });
    res.end(
      JSON.stringify({
        status: 'ok',
        service: 'sasajima-typing-ws-relay',
        onlinePlayers: clients.size,
        activeRooms: rooms.size,
      })
    );
    return;
  }
  res.writeHead(404, { 'Content-Type': 'text/plain; charset=utf-8' });
  res.end('Not Found');
});

server.on('upgrade', (req, socket) => {
  if (!isOriginAllowed(req.headers.origin)) {
    socket.write('HTTP/1.1 403 Forbidden\r\nConnection: close\r\n\r\n');
    socket.destroy();
    return;
  }
  if (req.headers['upgrade']?.toLowerCase() !== 'websocket') {
    socket.destroy();
    return;
  }
  const key = req.headers['sec-websocket-key'];
  if (!key) {
    socket.destroy();
    return;
  }
  const acceptKey = crypto.createHash('sha1').update(key + WS_GUID).digest('base64');
  socket.write(
    [
      'HTTP/1.1 101 Switching Protocols',
      'Upgrade: websocket',
      'Connection: Upgrade',
      `Sec-WebSocket-Accept: ${acceptKey}`,
      '',
      '',
    ].join('\r\n')
  );

  const clientId = String(nextClientId++);
  const client = new WSClient(socket, clientId);
  clients.set(clientId, client);
  client.sendJSON({
    type: 'welcome',
    id: client.id,
    name: client.name,
    rooms: getPublicRoomsList(client.channel),
    lobbyChat: lobbyChats[client.channel] || [],
  });
});

// Keep-alive ping & dead socket cleanup for Render proxy (2 missed pings = ~60s)
setInterval(() => {
  for (const c of Array.from(clients.values())) {
    if (c.missedPings >= 2) {
      try {
        c.socket.destroy();
      } catch {}
      c._handleClose();
      continue;
    }
    c.missedPings += 1;
    c.ping();
  }
}, 30000);

server.listen(PORT, '0.0.0.0', () => {
  console.log(`WS Relay Server listening on port ${PORT}`);
});
