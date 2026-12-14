'use strict';
const http = require('http');
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');
const { WebSocketServer, WebSocket } = require('ws');

const PORT = Number(process.env.PORT || 3000);
const ADMIN_CODE = String(process.env.ADMIN_CODE || '');
const OWNER_PASSWORD = String(process.env.OWNER_PASSWORD || '');
const OWNER_NAME = 'Moneycope';
const PUBLIC_DIR = path.join(__dirname, 'public');
const rooms = new Map();

const COSTS = { P: 1, N: 3, B: 3, R: 5, Q: 9, K: 0, AP: 0, AN: 0, AB: 0, AR: 0, AQ: 0, AK: 0, CAM: 0 };
const TYPES = new Set(Object.keys(COSTS));
const CUSTOM_TYPES = new Set(['AP', 'AN', 'AB', 'AR', 'AQ', 'AK', 'CAM']);
const KING_TYPES = new Set(['K', 'AK']);
const QUEEN_TYPES = new Set(['Q', 'AQ']);

function json(res, status, data) {
  res.writeHead(status, { 'Content-Type': 'application/json; charset=utf-8', 'Cache-Control': 'no-store' });
  res.end(JSON.stringify(data));
}
function serveStatic(req, res) {
  let pathname;
  try { pathname = decodeURIComponent(new URL(req.url, 'http://localhost').pathname); }
  catch { return json(res, 400, { error: 'Bad URL' }); }
  if (pathname === '/healthz') return json(res, 200, { ok: true });
  if (pathname === '/') pathname = '/index.html';
  const file = path.resolve(PUBLIC_DIR, '.' + pathname);
  if (!file.startsWith(PUBLIC_DIR + path.sep)) return json(res, 403, { error: 'Forbidden' });
  fs.readFile(file, (err, bytes) => {
    if (err) return json(res, 404, { error: 'Not found' });
    const ext = path.extname(file).toLowerCase();
    const mime = ext === '.html' ? 'text/html; charset=utf-8' : ext === '.css' ? 'text/css; charset=utf-8' : ext === '.js' ? 'text/javascript; charset=utf-8' : 'application/octet-stream';
    res.writeHead(200, { 'Content-Type': mime, 'X-Content-Type-Options': 'nosniff' });
    res.end(bytes);
  });
}
const server = http.createServer((req, res) => {
  if (req.method !== 'GET' && req.method !== 'HEAD') return json(res, 405, { error: 'Method not allowed' });
  serveStatic(req, res);
});
const wss = new WebSocketServer({ server, maxPayload: 512 * 1024 });

function freshState() {
  return {
    board: Array.from({ length: 8 }, () => Array(8).fill(null)),
    phase: 'setupW', side: 'w', points: { w: 40, b: 40 }, kingTokens: { w: 1, b: 1 },
    customStock: { w: {}, b: {} },
    ownerOptions: { side: null, placeAnywhere: false, unlimitedStacks: false, allowRoyalStacking: false },
    winner: null, ready: { w: false, b: false }
  };
}
function roomPlayers(room) {
  return { w: !!(room.players.w && room.players.w.readyState === WebSocket.OPEN), b: !!(room.players.b && room.players.b.readyState === WebSocket.OPEN) };
}
function send(ws, payload) { if (ws && ws.readyState === WebSocket.OPEN) ws.send(JSON.stringify(payload)); }
function publicState(room) {
  const st = structuredClone(room.state);
  st.players = roomPlayers(room);
  return st;
}
function broadcast(room) {
  for (const s of ['w', 'b']) if (room.players[s]) send(room.players[s], { type: 'state', state: publicState(room) });
}
function error(ws, message) { send(ws, { type: 'error', message }); }
function currentSetupSide(state) { return state.phase === 'setupW' ? 'w' : state.phase === 'setupB' ? 'b' : null; }
function isKingPart(t) { return KING_TYPES.has(t); }
function isQueenPart(t) { return QUEEN_TYPES.has(t); }
function countKings(board, side) {
  let n = 0;
  for (const row of board) for (const p of row) if (p && p.side === side) n += p.parts.filter(isKingPart).length;
  return n;
}
function costUsed(board, side) {
  let total = 0;
  for (const row of board) for (const p of row) if (p && p.side === side) total += p.parts.reduce((sum, t) => sum + COSTS[t], 0);
  return total;
}
function usedCustom(board, side, type) {
  let total = 0;
  for (const row of board) for (const p of row) if (p && p.side === side) total += p.parts.filter(t => t === type).length;
  return total;
}
function safePiece(raw, side) {
  if (!raw || typeof raw !== 'object' || raw.side !== side || !Array.isArray(raw.parts)) return null;
  return { side, parts: raw.parts.slice() };
}
function validateSetupBoard(room, side, proposed) {
  if (!Array.isArray(proposed) || proposed.length !== 8 || proposed.some(row => !Array.isArray(row) || row.length !== 8)) return 'Invalid board.';
  const state = room.state;
  const ownerSide = state.ownerOptions.side;
  const ownerPrivileges = ownerSide === side;
  const allowAnywhere = ownerPrivileges && state.ownerOptions.placeAnywhere;
  const noStackLimit = ownerPrivileges && state.ownerOptions.unlimitedStacks;
  const allowRoyalStacking = ownerPrivileges && state.ownerOptions.allowRoyalStacking;
  const oldOpponent = [], newOpponent = [];
  const clean = Array.from({ length: 8 }, () => Array(8).fill(null));
  for (let r = 0; r < 8; r++) for (let c = 0; c < 8; c++) {
    const oldPiece = state.board[r][c], raw = proposed[r][c];
    if (oldPiece && oldPiece.side !== side) oldOpponent.push([r, c, JSON.stringify(oldPiece)]);
    if (raw && raw.side !== side) newOpponent.push([r, c, JSON.stringify(raw)]);
    if (oldPiece && oldPiece.side !== side) clean[r][c] = oldPiece;
  }
  if (JSON.stringify(oldOpponent) !== JSON.stringify(newOpponent)) return 'You cannot change the other side\'s pieces.';

  const home = side === 'w' ? new Set([6, 7]) : new Set([0, 1]);
  for (let r = 0; r < 8; r++) for (let c = 0; c < 8; c++) {
    const raw = proposed[r][c];
    if (!raw) continue;

    // The opponent's pieces were already copied into `clean` above and
    // verified byte-for-byte by oldOpponent/newOpponent. Do not validate
    // them as if they belonged to the player submitting this setup board.
    // This is essential for Black: Black's board includes White's finished
    // army, and rejecting those unchanged White pieces prevented Black's
    // setup from syncing or satisfying the king check when starting the game.
    if (raw.side !== side) continue;

    const p = safePiece(raw, side);
    if (!p || p.parts.length < 1 || p.parts.length > (noStackLimit ? 256 : 2) || p.parts.some(t => !TYPES.has(t))) return 'Invalid piece or stack size.';
    if (!allowAnywhere && !home.has(r)) return 'Place pieces only on your home two ranks.';
    const oldHere = state.board[r][c];
    const oldKingParts = oldHere && oldHere.side === side ? oldHere.parts.filter(isKingPart).length : 0;
    const oldQueenParts = oldHere && oldHere.side === side ? oldHere.parts.filter(isQueenPart).length : 0;
    const newKingParts = p.parts.filter(isKingPart).length;
    const newQueenParts = p.parts.filter(isQueenPart).length;
    // Turning the owner toggle off prevents adding more royal components, but
    // does not invalidate a royal stack that was already built while enabled.
    if (!allowRoyalStacking && newKingParts > 1 && newKingParts > oldKingParts) return 'Enable Allow King/Queen Stacking in the owner panel before adding another king to this unit.';
    if (!allowRoyalStacking && newQueenParts > 1 && newQueenParts > oldQueenParts) return 'Enable Allow King/Queen Stacking in the owner panel before adding another queen to this unit.';
    clean[r][c] = p;
  }
  if (costUsed(clean, side) > state.points[side]) return 'That army exceeds its point limit.';
  if (countKings(clean, side) > state.kingTokens[side]) return 'That army uses more kings than you have.';
  for (const t of CUSTOM_TYPES) {
    if (usedCustom(clean, side, t) > Number(state.customStock[side][t] || 0)) return `You do not have enough ${t} pieces. The owner must grant more first.`;
  }
  return clean;
}
function safeName(value) { return String(value || 'Player').replace(/[<>\x00-\x1f]/g, '').trim().slice(0, 18) || 'Player'; }
function makeRoomCode() { let code; do { code = crypto.randomBytes(3).toString('hex').toUpperCase(); } while (rooms.has(code)); return code; }
function attachToRoom(ws, room, side, name) {
  if (room.players[side]) return error(ws, 'That player slot is already occupied.');
  room.players[side] = ws;
  ws.roomCode = room.code; ws.playerSide = side; ws.playerName = name;
  send(ws, { type: 'joined', room: room.code, side, name, state: publicState(room) });
  broadcast(room);
}
function leaveRoom(ws) {
  const room = rooms.get(ws.roomCode);
  if (!room) return;
  if (room.players[ws.playerSide] === ws) room.players[ws.playerSide] = null;
  if (ws.isOwner) room.state.ownerOptions = { side: null, placeAnywhere: false, unlimitedStacks: false, allowRoyalStacking: false };
  broadcast(room);
  if (!room.players.w && !room.players.b) rooms.delete(room.code);
  ws.roomCode = null; ws.playerSide = null; ws.isAdmin = false; ws.isOwner = false;
}
function secureEqual(a, b) {
  const aa = Buffer.from(String(a), 'utf8'), bb = Buffer.from(String(b), 'utf8');
  return aa.length === bb.length && crypto.timingSafeEqual(aa, bb);
}
function canAdmin(ws) { return !!(ws.isAdmin || ws.isOwner); }
function handle(ws, msg) {
  if (!msg || typeof msg !== 'object' || typeof msg.type !== 'string') return error(ws, 'Invalid request.');
  if (msg.type === 'heartbeat') { send(ws, { type: 'heartbeatAck' }); return; }
  if (msg.type === 'create') {
    if (ws.roomCode) return error(ws, 'Leave your current room first.');
    const code = makeRoomCode(), room = { code, state: freshState(), players: { w: null, b: null } };
    rooms.set(code, room); attachToRoom(ws, room, 'w', safeName(msg.name)); return;
  }
  if (msg.type === 'join') {
    if (ws.roomCode) return error(ws, 'Leave your current room first.');
    const code = String(msg.code || '').trim().toUpperCase(), room = rooms.get(code);
    if (!room) return error(ws, 'Room not found. Check the code and try again.');
    const freeSeat = !room.players.w ? 'w' : !room.players.b ? 'b' : null;
    if (!freeSeat) return error(ws, 'That room already has two players.');
    attachToRoom(ws, room, freeSeat, safeName(msg.name)); return;
  }
  if (msg.type === 'leave') { leaveRoom(ws); send(ws, { type: 'left' }); return; }

  if (msg.type === 'adminUnlock') {
    if (!ADMIN_CODE) return error(ws, 'Admin access is disabled because ADMIN_CODE has not been configured on the server.');
    if (!secureEqual(msg.code || '', ADMIN_CODE)) return error(ws, 'That admin code is incorrect.');
    if (!ws.roomCode || !rooms.has(ws.roomCode)) return error(ws, 'Join or create a room first.');
    ws.isAdmin = true; send(ws, { type: 'adminUnlocked' }); return;
  }
  if (msg.type === 'ownerUnlock') {
    if (ws.playerName !== OWNER_NAME) return error(ws, `Owner access is only available when your player name is exactly ${OWNER_NAME}.`);
    if (!OWNER_PASSWORD) return error(ws, 'Owner access is disabled. Set OWNER_PASSWORD in the hosting service environment first.');
    if (!secureEqual(msg.password || '', OWNER_PASSWORD)) return error(ws, 'Incorrect owner password.');
    const room = ws.roomCode && rooms.get(ws.roomCode);
    if (!room) return error(ws, 'Join or create a room first.');
    ws.isOwner = true; ws.isAdmin = true;
    room.state.ownerOptions.side = ws.playerSide;
    broadcast(room);
    send(ws, { type: 'ownerUnlocked', side: ws.playerSide });
    return;
  }

  const room = ws.roomCode && rooms.get(ws.roomCode);
  if (!room) return error(ws, 'Join a room first.');
  const assigned = ws.playerSide;

  if (msg.type === 'setup') {
    if (currentSetupSide(room.state) !== assigned) return error(ws, 'It is not your setup turn.');
    const valid = validateSetupBoard(room, assigned, msg.board);
    if (typeof valid === 'string') return error(ws, valid);
    room.state.board = valid; broadcast(room); return;
  }
  if (msg.type === 'ready') {
    if (currentSetupSide(room.state) !== assigned) return error(ws, 'It is not your setup turn.');
    if (countKings(room.state.board, assigned) < 1) return error(ws, 'Place at least one king before finishing setup.');
    room.state.ready[assigned] = true;
    if (assigned === 'w') room.state.phase = 'setupB';
    else { room.state.phase = 'play'; room.state.side = 'w'; }
    broadcast(room); return;
  }
  if (msg.type === 'move') {
    if (room.state.phase !== 'play' || room.state.side !== assigned) return error(ws, 'It is not your turn.');
    if (!Array.isArray(msg.board) || msg.board.length !== 8 || msg.board.some(row => !Array.isArray(row) || row.length !== 8)) return error(ws, 'Invalid board update.');
    room.state.board = msg.board;
    room.state.side = msg.side === 'b' ? 'b' : 'w';
    room.state.winner = ['w', 'b', 'draw'].includes(msg.winner) ? msg.winner : null;
    broadcast(room); return;
  }
  if (msg.type === 'adminRestart') {
    if (!canAdmin(ws)) return error(ws, 'Unlock admin or owner access first.');
    room.state.board = Array.from({ length: 8 }, () => Array(8).fill(null));
    room.state.phase = 'setupW'; room.state.side = 'w'; room.state.winner = null;
    room.state.ready = { w: false, b: false };
    broadcast(room);
    send(ws, { type: 'adminResult', message: 'Room restarted. Points, king tokens, custom piece grants, and owner settings were kept.' });
    return;
  }
  if (msg.type === 'adminGrant' || msg.type === 'ownerGrant') {
    if (msg.type === 'adminGrant' && !ws.isAdmin) return error(ws, 'Unlock admin access first.');
    if (msg.type === 'ownerGrant' && !ws.isOwner) return error(ws, 'Unlock owner access first.');
    const target = msg.target === 'b' ? 'b' : 'w';
    const addPoints = Math.max(0, Math.min(5000, Math.floor(Number(msg.points) || 0)));
    const addKings = Math.max(0, Math.min(100, Math.floor(Number(msg.kings) || 0)));
    if (addPoints === 0 && addKings === 0) return error(ws, 'Enter at least one point or king to grant.');
    room.state.points[target] += addPoints;
    room.state.kingTokens[target] += addKings;
    broadcast(room);
    send(ws, { type: msg.type === 'ownerGrant' ? 'ownerResult' : 'adminResult', message: `Granted ${addPoints} points and ${addKings} king token(s) to ${target === 'w' ? 'White' : 'Black'}.` });
    return;
  }
  if (msg.type === 'ownerSettings') {
    if (!ws.isOwner) return error(ws, 'Unlock owner access first.');
    room.state.ownerOptions.side = ws.playerSide;
    room.state.ownerOptions.placeAnywhere = !!msg.placeAnywhere;
    room.state.ownerOptions.unlimitedStacks = !!msg.unlimitedStacks;
    room.state.ownerOptions.allowRoyalStacking = !!msg.allowRoyalStacking;
    broadcast(room);
    send(ws, { type: 'ownerResult', message: 'Owner-only setup options updated.' });
    return;
  }
  if (msg.type === 'ownerGrantPiece') {
    if (!ws.isOwner) return error(ws, 'Unlock owner access first.');
    const target = msg.target === 'b' ? 'b' : 'w';
    const type = String(msg.piece || '');
    if (!CUSTOM_TYPES.has(type)) return error(ws, 'Choose one of the custom piece variants.');
    const amount = Math.max(1, Math.min(100, Math.floor(Number(msg.amount) || 1)));
    room.state.customStock[target][type] = Math.min(500, Number(room.state.customStock[target][type] || 0) + amount);
    broadcast(room);
    send(ws, { type: 'ownerResult', message: `Granted ${amount} ${type} piece token(s) to ${target === 'w' ? 'White' : 'Black'}.` });
    return;
  }
  error(ws, 'Unknown request.');
}

wss.on('connection', ws => {
  ws.roomCode = null; ws.playerSide = null; ws.isAdmin = false; ws.isOwner = false; ws.playerName = '';
  ws.on('message', data => {
    let msg;
    try { msg = JSON.parse(data.toString()); }
    catch { return error(ws, 'Could not read that request.'); }
    try { handle(ws, msg); }
    catch (err) { console.error('Request error:', err); error(ws, 'Server could not process that action.'); }
  });
  ws.on('close', () => leaveRoom(ws));
  ws.on('error', err => console.error('WebSocket error:', err.message));
});

server.listen(PORT, '0.0.0.0', () => {
  console.log(`Fusion Chess Online running on port ${PORT}`);
  console.log(ADMIN_CODE ? 'Admin code loaded from the server environment.' : 'Admin access is disabled; ADMIN_CODE is not set.');
  console.log(OWNER_PASSWORD ? 'Owner password loaded from the server environment.' : 'Owner access is disabled; OWNER_PASSWORD is not set.');
});
