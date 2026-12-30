import http from "node:http";
import fs from "node:fs";
import fsp from "node:fs/promises";
import path from "node:path";
import { fileURLToPath } from "node:url";

const ROOT = path.dirname(fileURLToPath(import.meta.url));
const HOST = process.env.HOST || "127.0.0.1";
const PORT = Number(process.env.PORT || 4178);
const MAX_BODY = 64 * 1024;

const MIME = {
  ".html": "text/html; charset=utf-8",
  ".webp": "image/webp",
  ".woff2": "font/woff2",
  ".bin": "application/octet-stream",
  ".ico": "image/x-icon",
  ".js": "text/javascript; charset=utf-8",
  ".css": "text/css; charset=utf-8",
  ".json": "application/json; charset=utf-8",
};

const BASE_PEOPLE = 75;

const WISH_BLESSINGS = [
  "家人平安，万事顺遂",
  "项目顺利上线",
  "每天都能睡个好觉",
  "年终奖多一点",
  "喜欢的歌都有人听",
  "身体健健康康",
  "想去的地方都能抵达",
  "工作少一点内耗",
  "猫猫狗狗都快乐",
  "今年剩下的日子都顺利",
  "和重要的人常见面",
  "代码一次跑通",
  "考试顺利通过",
  "每天都有好心情",
  "暴富也要暴瘦",
  "世界和平",
];

const WISH_SLOTS = [8, 27, 49, 73, 96, 121, 147, 173, 201, 228, 254, 279, 305, 328, 343, 354];

const wishes = WISH_BLESSINGS.map((text, index) => ({
  id: index + 1,
  s: WISH_SLOTS[index],
  t: text,
  e: [3, 8, 2, 12, 1, 6, 4, 9, 5, 7, 2, 11, 3, 6, 2, 1][index],
  f: false,
  d: 1 + (index % 4),
  owner: "",
}));
let nextWishId = wishes.length + 1;
const treeLeft = new Map();
const echoedBy = new Map();

const days = new Map();

function hashString(value) {
  let hash = 2166136261;
  for (let index = 0; index < value.length; index += 1) {
    hash ^= value.charCodeAt(index);
    hash = Math.imul(hash, 16777619);
  }
  return hash >>> 0;
}

function mulberry32(seed) {
  let state = seed >>> 0;
  return () => {
    state += 0x6d2b79f5;
    let t = state;
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

function dateKey(date = new Date()) {
  const formatter = new Intl.DateTimeFormat("en-CA", {
    timeZone: "Asia/Shanghai",
    year: "numeric",
    month: "2-digit",
    day: "2-digit",
  });
  return formatter.format(date);
}

function shiftDay(day, delta) {
  const date = new Date(`${day}T12:00:00Z`);
  date.setUTCDate(date.getUTCDate() + delta);
  return date.toISOString().slice(0, 10);
}

function pickCounts(count, size, picks, rng) {
  const selected = Array.from({ length: size }, (_, index) => [index, rng()])
    .sort((a, b) => a[1] - b[1])
    .slice(0, Math.min(picks, size))
    .map(([index]) => index);
  const base = Math.floor(count / selected.length);
  const extra = count % selected.length;
  return Object.fromEntries(selected.map((index, position) => [index, base + (position < extra ? 1 : 0)]));
}

function buildDay(day) {
  const rng = mulberry32(hashString(`today:${day}`));
  return {
    day,
    rng,
    basePeople: BASE_PEOPLE,
    users: new Map(),
    kinds: { tarot: 43, star: 38, qian: 32, book: 29, yao: 20 },
    tarot: pickCounts(43, 78, 18, rng),
    star: pickCounts(38, 12, 12, rng),
    qian: pickCounts(32, 24, 14, rng),
    book: pickCounts(29, 24, 12, rng),
    yao: pickCounts(20, 64, 12, rng),
    lv: [3, 11, 12, 5, 1],
  };
}

function getDay(day) {
  if (!days.has(day)) days.set(day, buildDay(day));
  return days.get(day);
}

function normalizeUid(value) {
  const uid = String(value || "").trim();
  return /^[0-9a-zA-Z_-]{8,64}$/.test(uid) ? uid : "local-default-uid";
}

function ensureUser(state, uid) {
  if (!state.users.has(uid)) {
    state.users.set(uid, {
      today: {},
      tarot: null,
      streak: 1 + (hashString(`${uid}:${state.day}`) % 12),
    });
  }
  return state.users.get(uid);
}

function snapshot(day, uid) {
  const state = getDay(day);
  const user = ensureUser(state, uid);
  const people = state.basePeople + state.users.size;
  const week = [-6, -5, -4, -3, -2, -1, 0].map((offset, index) => {
    const target = shiftDay(day, offset);
    const wobble = ((hashString(`week:${target}`) % 9) - 4);
    const count = index === 6 ? people : Math.max(41, people - 9 + wobble);
    return [target, count];
  });
  const me = {
    today: { ...user.today },
    streak: user.streak,
  };
  if (user.tarot) me.tarot = user.tarot;
  return {
    ok: true,
    day,
    people,
    kinds: { ...state.kinds },
    tarot: { ...state.tarot },
    star: { ...state.star },
    qian: { ...state.qian },
    book: { ...state.book },
    yao: { ...state.yao },
    lv: [...state.lv],
    week,
    me,
    pendingKinds: [],
  };
}

function clampInt(value, min, max) {
  const number = Number(value);
  if (!Number.isFinite(number)) return min;
  return Math.min(max, Math.max(min, Math.trunc(number)));
}

function increment(map, key) {
  if (key === undefined || key === null) return;
  map[key] = (map[key] || 0) + 1;
}

function recordPlay(body, uid) {
  const day = /^\d{4}-\d{2}-\d{2}$/.test(String(body.day || "")) ? body.day : dateKey();
  const state = getDay(day);
  const user = ensureUser(state, uid);
  const kind = String(body.kind || "");
  if (!["tarot", "star", "qian", "book", "yao"].includes(kind)) {
    return { status: 400, payload: { ok: false, error: "invalid_kind" } };
  }
  if (user.today[kind] !== undefined) return { status: 200, payload: snapshot(day, uid) };

  if (kind === "tarot") {
    const cards = Array.isArray(body.cards)
      ? body.cards.map((value) => clampInt(value, 0, 77)).slice(0, 3)
      : [];
    if (!cards.length) return { status: 400, payload: { ok: false, error: "invalid_cards" } };
    const faces = cards.map((_, index) => (body.rev?.[index] ? 1 : 0));
    const versions = cards.map((_, index) => clampInt(body.versions?.[index], 0, 9999));
    user.today.tarot = [...cards];
    user.tarot = {
      items: [...cards],
      rev: faces.reduce((sum, face) => sum + face, 0),
      faces,
      versions,
    };
    cards.forEach((card) => increment(state.tarot, card));
  } else if (kind === "star") {
    const sign = clampInt(body.sign, 0, 11);
    user.today.star = [sign];
    increment(state.star, sign);
  } else if (kind === "qian") {
    const number = clampInt(body.k, 0, 23);
    user.today.qian = [number];
    increment(state.qian, number);
    const level = clampInt(body.lv, 0, 4);
    state.lv[level] += 1;
  } else if (kind === "book") {
    const page = clampInt(body.k, 0, 23);
    user.today.book = [page];
    increment(state.book, page);
  } else {
    const hexagram = clampInt(body.k, 0, 63);
    user.today.yao = [hexagram];
    increment(state.yao, hexagram);
  }
  state.kinds[kind] += 1;
  return { status: 200, payload: snapshot(day, uid) };
}

function wishFlags(wish, uid) {
  const mine = wish.owner === uid ? 1 : 0;
  const echoed = echoedBy.get(wish.id)?.has(uid) ? 2 : 0;
  return mine | echoed;
}

function treeSnapshot(uid, day) {
  const list = wishes.map((wish) => [
    wish.id,
    wish.s,
    wish.t,
    wish.e,
    wish.f ? 1 : 0,
    wish.d,
    wishFlags(wish, uid),
  ]);
  const dValue = day || dateKey();
  return {
    ok: true,
    accountKey: `desk-${uid}`,
    day: dValue,
    n: wishes.length,
    left: treeLeft.has(uid) ? treeLeft.get(uid) : 5,
    list,
    news: [],
  };
}

function nextWishSlot(preferred) {
  const used = new Set(wishes.map((wish) => wish.s));
  const candidates = Array.isArray(preferred)
    ? preferred.map((value) => clampInt(value, 0, 359))
    : [];
  for (const slot of candidates) {
    if (!used.has(slot)) return slot;
  }
  for (let slot = 0; slot < 360; slot += 1) {
    if (!used.has(slot)) return slot;
  }
  return null;
}

function jsonResponse(res, status, payload) {
  const body = JSON.stringify(payload);
  res.writeHead(status, {
    "Content-Type": "application/json; charset=utf-8",
    "Content-Length": Buffer.byteLength(body),
    "Cache-Control": "no-store",
  });
  res.end(body);
}

async function readJson(req) {
  const chunks = [];
  let total = 0;
  for await (const chunk of req) {
    total += chunk.length;
    if (total > MAX_BODY) throw Object.assign(new Error("body_too_large"), { status: 413 });
    chunks.push(chunk);
  }
  if (!total) return {};
  try {
    return JSON.parse(Buffer.concat(chunks).toString("utf8"));
  } catch {
    throw Object.assign(new Error("invalid_json"), { status: 400 });
  }
}

async function handleApi(req, res, url) {
  const uid = normalizeUid(req.headers["x-jry-uid"] || url.searchParams.get("uid"));
  const route = url.pathname.slice("/api/".length);

  if (req.method === "GET" && route === "today") {
    const requested = url.searchParams.get("day") || "";
    const day = /^\d{4}-\d{2}-\d{2}$/.test(requested) ? requested : dateKey();
    return jsonResponse(res, 200, snapshot(day, uid));
  }

  if (req.method === "GET" && route === "tree") {
    return jsonResponse(res, 200, treeSnapshot(uid, url.searchParams.get("day")));
  }

  if (req.method !== "POST") {
    return jsonResponse(res, 405, { ok: false, error: "method_not_allowed" });
  }

  const body = await readJson(req);

  if (route === "play") {
    const result = recordPlay(body, uid);
    return jsonResponse(res, result.status, result.payload);
  }

  if (route === "tarot-details") {
    const day = /^\d{4}-\d{2}-\d{2}$/.test(String(body.day || "")) ? body.day : dateKey();
    return jsonResponse(res, 200, snapshot(day, uid));
  }

  if (route === "log") {
    return jsonResponse(res, 200, { ok: true });
  }

  if (route === "wish") {
    const text = Array.from(String(body.text || "").replace(/\s+/g, " ").trim()).slice(0, 20).join("");
    if (!text) return jsonResponse(res, 400, { ok: false, error: "empty" });
    if (wishes.some((wish) => wish.owner === uid && !wish.f)) {
      return jsonResponse(res, 409, { ok: false, error: "has_wish" });
    }
    const slot = nextWishSlot(body.pref);
    if (slot === null) return jsonResponse(res, 409, { ok: false, error: "full" });
    const wish = { id: nextWishId, s: slot, t: text, e: 0, f: false, d: 0, owner: uid };
    nextWishId += 1;
    wishes.push(wish);
    return jsonResponse(res, 200, { ok: true, wish: [wish.id, wish.s, wish.t] });
  }

  if (route === "wish/drop") {
    const id = Number(body.id);
    const index = wishes.findIndex((wish) => wish.id === id);
    if (index >= 0 && wishes[index].owner === uid) wishes.splice(index, 1);
    return jsonResponse(res, 200, { ok: true });
  }

  if (route === "wish/done") {
    const id = Number(body.id);
    const wish = wishes.find((item) => item.id === id);
    if (!wish || wish.owner !== uid) return jsonResponse(res, 404, { ok: false, error: "not_found" });
    wish.f = true;
    return jsonResponse(res, 200, { ok: true });
  }

  if (route === "wish/echo") {
    const id = Number(body.id);
    const wish = wishes.find((item) => item.id === id);
    if (!wish) return jsonResponse(res, 404, { ok: false, error: "not_found" });
    const echoed = echoedBy.get(id) || new Set();
    if (!echoed.has(uid)) {
      const left = treeLeft.has(uid) ? treeLeft.get(uid) : 5;
      if (left <= 0) return jsonResponse(res, 429, { ok: false, error: "no_left" });
      echoed.add(uid);
      echoedBy.set(id, echoed);
      wish.e += 1;
      treeLeft.set(uid, left - 1);
    }
    return jsonResponse(res, 200, { ok: true, e: wish.e, left: treeLeft.has(uid) ? treeLeft.get(uid) : 5 });
  }

  if (route === "wish/report") {
    const id = Number(body.id);
    const index = wishes.findIndex((wish) => wish.id === id);
    if (index >= 0) wishes.splice(index, 1);
    return jsonResponse(res, 200, { ok: true });
  }

  if (route === "wish/moderate") {
    return jsonResponse(res, 200, { ok: true });
  }

  return jsonResponse(res, 404, { ok: false, error: "not_found" });
}

async function serveStatic(req, res, url) {
  let relative = decodeURIComponent(url.pathname);
  if (relative === "/") relative = "/index.html";
  const filePath = path.resolve(ROOT, `.${relative}`);
  const allowed = filePath === path.join(ROOT, "index.html") || filePath.startsWith(path.join(ROOT, "prints") + path.sep);
  if (!allowed) {
    res.writeHead(404, { "Content-Type": "text/plain; charset=utf-8" });
    return res.end("Not found");
  }
  try {
    const stat = await fsp.stat(filePath);
    if (!stat.isFile()) throw new Error("not_file");
    const headers = {
      "Content-Type": MIME[path.extname(filePath).toLowerCase()] || "application/octet-stream",
      "Content-Length": stat.size,
      "Cache-Control": "public, max-age=300",
    };
    res.writeHead(200, headers);
    if (req.method === "HEAD") return res.end();
    fs.createReadStream(filePath).pipe(res);
    return;
  } catch {
    res.writeHead(404, { "Content-Type": "text/plain; charset=utf-8" });
    return res.end("Not found");
  }
}

const server = http.createServer(async (req, res) => {
  try {
    const url = new URL(req.url || "/", `http://${req.headers.host || `${HOST}:${PORT}`}`);
    if (url.pathname.startsWith("/api/")) {
      await handleApi(req, res, url);
      return;
    }
    if (req.method !== "GET" && req.method !== "HEAD") {
      res.writeHead(405, { "Content-Type": "text/plain; charset=utf-8" });
      res.end("Method not allowed");
      return;
    }
    await serveStatic(req, res, url);
  } catch (error) {
    if (!res.headersSent) {
      jsonResponse(res, error.status || 500, { ok: false, error: error.message || "server_error" });
    } else {
      res.end();
    }
  }
});

server.listen(PORT, HOST, () => {
  console.log(`今日宜本地复刻版：http://${HOST}:${PORT}`);
});

export { server, snapshot, treeSnapshot, recordPlay };
