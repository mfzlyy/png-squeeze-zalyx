// A near-optimal deflate (RFC 1951) in a zlib wrapper (RFC 1950), written for this entry.
//
//   1. Matches: hash chains over 3-byte prefixes, nearest first, every position's list of matches of strictly
//      increasing length cached once. A match of `nice` bytes or more ends the search and the positions it covers are
//      only inserted, never searched.
//   2. Parse: a forward shortest-path over the cached matches, each edge priced by a cost model in bits. The model is
//      re-estimated from the previous parse's symbol counts for a fixed number of passes, the cheapest kept.
//   3. Blocks: the parse's symbols are split where two blocks with their own Huffman codes cost less than one, and
//      each block is parsed again under its own statistics.
//   4. Codes: length-limited Huffman (package-merge), the code-length alphabet's runs chosen by trying each mix of
//      the repeat codes 16, 17 and 18.
// Everything is counted work, no clock: the same input always gives the same stream.
import { adler32 } from './png.ts';
import { parseChoicesWasm } from './wasm-parse.ts';

const WSIZE = 32768;
const MAXLEN = 258;
const BT_MASK = 2 * WSIZE - 1;
const COST_MASK = 511;

const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_XB = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_XB = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];

/** length -> litlen symbol index - 257 (0..28) */
const LEN_CODE = new Uint8Array(MAXLEN + 1);
for (let c = 0; c < 29; c++) {
  const top = c === 28 ? 258 : LEN_BASE[c] + (1 << LEN_XB[c]) - 1;
  for (let l = LEN_BASE[c]; l <= top && l <= MAXLEN; l++) LEN_CODE[l] = c;
}
LEN_CODE[258] = 28;
/** distance -> distance symbol */
const DIST_CODE = new Uint8Array(WSIZE + 1);
for (let c = 0; c < 30; c++) {
  const top = DIST_BASE[c] + (1 << DIST_XB[c]) - 1;
  for (let d = DIST_BASE[c]; d <= top && d <= WSIZE; d++) DIST_CODE[d] = c;
}

// ---------------------------------------------------------------------------------------------- match finding

export type Matches = { mStart: Int32Array; mLen: Uint16Array; mDist: Uint16Array; reps?: number[] };
/** The longest prefix of a popular distance's run tried at every length. */
const REP_SHORT = 12;
/** A popular distance's run this long is tried at its full length alone. */
const REP_LONG = 64;

/** The `k` distances a parse uses most. */
function popularDistances(p: { len: Uint16Array; dist: Uint16Array; count: number }, k: number): number[] {
  const f = new Map<number, number>();
  for (let t = 0; t < p.count; t++) if (p.len[t] > 1) f.set(p.dist[t], (f.get(p.dist[t]) ?? 0) + p.len[t]);
  return [...f.entries()].sort((x, y) => y[1] - x[1] || x[0] - y[0]).slice(0, k).map((e) => e[0]);
}

export function findMatches(data: Uint8Array, depth: number, nice: number): Matches {
  const n = data.length;
  const HBITS = 16;
  const head = new Int32Array(1 << HBITS).fill(-1);
  const prev = new Int32Array(n);
  const mStart = new Int32Array(n + 1);
  let cap = Math.max(1024, n >>> 1);
  let mLen = new Uint16Array(cap);
  let mDist = new Uint16Array(cap);
  let k = 0;
  const hashAt = (i: number) => (Math.imul((data[i] << 16) | (data[i + 1] << 8) | data[i + 2], 0x9e3779b1) >>> (32 - HBITS));
  let i = 0;
  while (i < n) {
    mStart[i] = k;
    if (i + 3 > n) { i++; continue; }
    const h = hashAt(i);
    const maxLen = Math.min(MAXLEN, n - i);
    let best = 2;
    let p = head[h];
    let d = depth;
    const lim = i - WSIZE;
    while (p >= 0 && p >= lim && d-- > 0) {
      if (data[p + best] === data[i + best] && data[p] === data[i] && data[p + 1] === data[i + 1]) {
        let l = 0;
        while (l < maxLen && data[p + l] === data[i + l]) l++;
        if (l > best) {
          if (k + 1 >= cap) {
            cap *= 2;
            const a = new Uint16Array(cap); a.set(mLen); mLen = a;
            const b = new Uint16Array(cap); b.set(mDist); mDist = b;
          }
          mLen[k] = l;
          mDist[k] = i - p;
          k++;
          best = l;
          if (l >= maxLen || l >= nice) break;
        }
      }
      p = prev[p];
    }
    prev[i] = head[h];
    head[h] = i;
    if (best >= nice) {
      // insert the covered positions, search none of them
      const end = Math.min(n - 2, i + best);
      for (let j = i + 1; j < end; j++) {
        mStart[j] = k;
        const hj = hashAt(j);
        prev[j] = head[hj];
        head[hj] = j;
      }
      for (let j = end; j < i + best; j++) mStart[j] = k;
      i += best;
      continue;
    }
    i++;
  }
  mStart[n] = k;
  return { mStart, mLen: mLen.subarray(0, k), mDist: mDist.subarray(0, k) };
}

let btRuns = new Uint16Array(0);

/**
 * Binary-tree match finder: positions sharing a 3-byte hash form a tree ordered by their suffixes, the newest at the
 * root, so walking down from the root meets ever longer matches. Each position's list holds the matches of strictly
 * increasing length found on the way (each at the first, most recent, node reaching that length).
 */
export function findMatchesBT(data: Uint8Array, depth: number, _nice: number): Matches {
  // The tree splices a node out only where two strings agree on the longest length a match can have, so its order
  // stays exact and every length it reports is real: a shorter `nice` would break that, so it is fixed at MAXLEN.
  const nice = MAXLEN;
  const n = data.length;
  const HBITS = 17;
  const head = new Int32Array(1 << HBITS).fill(-1);
  const child = new Int32Array(2 * Math.min(n, BT_MASK + 1));
  const mStart = new Int32Array(n + 1);
  let cap = Math.max(1024, n >>> 1);
  let mLen = new Uint16Array(cap);
  let mDist = new Uint16Array(cap);
  let k = 0;
  // trees by 4-byte prefix; a 3-byte table gives the nearest length-3 match
  const words = new DataView(data.buffer, data.byteOffset, n);
  const hashAt = (i: number) => Math.imul(words.getUint32(i), 0x9e3779b1) >>> (32 - HBITS);
  const H3 = 15;
  const head3 = new Int32Array(1 << H3).fill(-1);
  const hash3At = (i: number) => (Math.imul((data[i] << 16) | (data[i + 1] << 8) | data[i + 2], 0x9e3779b1) >>> (32 - H3));
  if (btRuns.length <= n) btRuns = new Uint16Array(n + 1);
  const runs = btRuns;
  runs[n] = 0;
  for (let i = n - 1; i >= 0; i--) {
    runs[i] = data[i] === data[i + 1] ? Math.min(MAXLEN, runs[i + 1] + 1) : 1;
  }
  let visits = 12 * n;

  /** Inserts i into its tree; records matches when `record`. Returns the longest length found. */
  const advance = (i: number, record: boolean, lim: number): number => {
    const maxLen = Math.min(MAXLEN, n - i);
    let best = 2;
    const h3 = hash3At(i);
    const p3 = head3[h3];
    head3[h3] = i;
    if (record && p3 >= 0 && i - p3 <= WSIZE && data[p3] === data[i] && data[p3 + 1] === data[i + 1] && data[p3 + 2] === data[i + 2]) {
      if (k + 1 >= cap) {
        cap *= 2;
        const a2 = new Uint16Array(cap); a2.set(mLen); mLen = a2;
        const b2 = new Uint16Array(cap); b2.set(mDist); mDist = b2;
      }
      mLen[k] = 3;
      mDist[k] = i - p3;
      k++;
      best = 3;
    }
    if (i + 4 > n) return best;
    const h = hashAt(i);
    let node = head[h];
    head[h] = i;
    let ltSlot = 2 * (i & BT_MASK), gtSlot = ltSlot + 1;
    const cutoff = i - WSIZE;
    let bestLt = 0, bestGt = 0, len = 0;
    let d = record ? depth : Math.min(12, depth);
    if (node < 0 || node < cutoff) { child[ltSlot] = -1; child[gtSlot] = -1; return best; }
    if (!record && node === i - 1 && runs[i] === MAXLEN) {
      const slot = 2 * (node & BT_MASK);
      child[ltSlot] = child[slot];
      child[gtSlot] = child[slot + 1];
      return MAXLEN;
    }
    for (;;) {
      if (data[node + len] === data[i + len]) {
        len = Math.max(len + 1, Math.min(runs[i], runs[node], maxLen));
        while (len + 16 <= maxLen && words.getUint32(node + len, true) === words.getUint32(i + len, true) &&
            words.getUint32(node + len + 4, true) === words.getUint32(i + len + 4, true) &&
            words.getUint32(node + len + 8, true) === words.getUint32(i + len + 8, true) &&
            words.getUint32(node + len + 12, true) === words.getUint32(i + len + 12, true)) len += 16;
        while (len + 4 <= maxLen && words.getUint32(node + len, true) === words.getUint32(i + len, true)) len += 4;
        while (len < maxLen && data[node + len] === data[i + len]) len++;
        if (len > best) {
          best = len;
          if (record) {
            if (k + 1 >= cap) {
              cap *= 2;
              const a2 = new Uint16Array(cap); a2.set(mLen); mLen = a2;
              const b2 = new Uint16Array(cap); b2.set(mDist); mDist = b2;
            }
            mLen[k] = len;
            mDist[k] = i - node;
            k++;
          }
        }
        if (len >= maxLen || len >= lim) {
          const slot = 2 * (node & BT_MASK);
          child[ltSlot] = child[slot];
          child[gtSlot] = child[slot + 1];
          return best;
        }
      }
      if (data[node + len] < data[i + len]) {
        child[ltSlot] = node;
        ltSlot = 2 * (node & BT_MASK) + 1;
        node = child[ltSlot];
        bestLt = len;
        if (bestGt < len) len = bestGt;
      } else {
        child[gtSlot] = node;
        gtSlot = 2 * (node & BT_MASK);
        node = child[gtSlot];
        bestGt = len;
        if (bestLt < len) len = bestLt;
      }
      if (node < 0 || node < cutoff || --d <= 0 || --visits < 0) {
        child[ltSlot] = -1;
        child[gtSlot] = -1;
        return best;
      }
    }
  };

  let i = 0;
  while (i < n) {
    mStart[i] = k;
    if (i + 3 > n) { i++; continue; }
    const best = advance(i, true, nice);
    if (best >= nice) {
      const end = i + best;
      for (let j = i + 1; j < end; j++) {
        mStart[j] = k;
        if (j + 3 <= n) advance(j, false, nice);
      }
      i = end;
      continue;
    }
    i++;
  }
  mStart[n] = k;
  return { mStart, mLen: mLen.subarray(0, k), mDist: mDist.subarray(0, k) };
}

// ---------------------------------------------------------------------------------------------- cost model + parse

type Model = { lit: Float64Array; len: Float64Array; dist: Float64Array }; // lit: 286 litlen symbols, len: by length, dist: by distance symbol (with extra bits)

/** Symbol counts of a parse over [a, b): litlen (286, EOB counted once) and dist (30). */
type Stats = { ll: Float64Array; d: Float64Array };

function modelOf(st: Stats): Model {
  const lit = new Float64Array(286);
  const dist = new Float64Array(30);
  let tl = 0, td = 0;
  for (let s = 0; s < 286; s++) tl += st.ll[s];
  for (let s = 0; s < 30; s++) td += st.d[s];
  const ltl = Math.log2(tl || 1), ltd = Math.log2(td || 1);
  for (let s = 0; s < 286; s++) lit[s] = st.ll[s] > 0 ? ltl - Math.log2(st.ll[s]) : ltl + 2;
  for (let s = 0; s < 30; s++) dist[s] = (st.d[s] > 0 ? ltd - Math.log2(st.d[s]) : ltd + 2) + DIST_XB[s];
  const len = new Float64Array(MAXLEN + 1);
  for (let l = 3; l <= MAXLEN; l++) {
    const c = LEN_CODE[l];
    len[l] = lit[257 + c] + LEN_XB[c];
  }
  return { lit, len, dist };
}

/** A first model: literals by their byte counts, matches by a rough static price. */
function firstModel(data: Uint8Array, a: number, b: number): Model {
  const st: Stats = { ll: new Float64Array(286), d: new Float64Array(30) };
  for (let i = a; i < b; i++) st.ll[data[i]] += 1;
  // pretend a modest number of matches with flat-ish length and distance use
  const m = Math.max(1, (b - a) / 64);
  for (let c = 0; c < 29; c++) st.ll[257 + c] = m / (1 + c * 0.5);
  st.ll[256] = 1;
  for (let c = 0; c < 30; c++) st.d[c] = m / (1 + Math.abs(c - 4) * 0.5);
  return modelOf(st);
}

type Parse = { len: Uint16Array; dist: Uint16Array; count: number }; // tokens in order: len 1 = literal

/** Shortest path over [a, b) under `model`. */
function parseChoices(data: Uint8Array, a: number, b: number, M: Matches, model: Model, cost: Float64Array, chosenLen: Uint16Array, chosenDist: Uint16Array): void {
  const n = b - a;
  cost.fill(Infinity);
  cost[0] = 0;
  const { mStart, mLen, mDist } = M;
  const reps = M.reps ?? [];
  const nr = reps.length;
  const repEnd = new Int32Array(nr);
  const lit = model.lit, lenC = model.len, distC = model.dist;
  for (let i = 0; i < n; i++) {
    const c = cost[i & COST_MASK];
    cost[i & COST_MASK] = Infinity;
    const pos = a + i;
    const lc = c + lit[data[pos]];
    const next = (i + 1) & COST_MASK;
    if (lc < cost[next]) { cost[next] = lc; chosenLen[i + 1] = 1; }
    const k1 = mStart[pos + 1];
    const k0 = mStart[pos];
    const room = n - i;
    // the popular distances: their whole run, and its short prefixes
    for (let r = 0; r < nr; r++) {
      const d = reps[r];
      let end = repEnd[r];
      if (end <= pos) {
        if (pos < d || data[pos] !== data[pos - d]) continue;
        end = pos + 1;
        while (end < b && data[end] === data[end - d]) end++;
        repEnd[r] = end;
      }
      let L = end - pos;
      if (L < 3) continue;
      if (L > MAXLEN) L = MAXLEN;
      const dc = c + distC[DIST_CODE[d]];
      let nc = dc + lenC[L];
      const target = (i + L) & COST_MASK;
      if (nc < cost[target]) { cost[target] = nc; chosenLen[i + L] = L; chosenDist[i + L] = d; }
      const top = L >= REP_LONG ? 2 : L - 1 < REP_SHORT ? L - 1 : REP_SHORT;
      for (let l = 3; l <= top; l++) {
        nc = dc + lenC[l];
        const end = (i + l) & COST_MASK;
        if (nc < cost[end]) { cost[end] = nc; chosenLen[i + l] = l; chosenDist[i + l] = d; }
      }
    }
    let dc = Infinity, d = 0;
    for (let k = k1 - 1; k >= k0; k--) {
      const price = c + distC[DIST_CODE[mDist[k]]];
      if (price <= dc) { dc = price; d = mDist[k]; }
      const top = Math.min(room, mLen[k]);
      const bottom = k === k0 ? 3 : mLen[k - 1] + 1;
      for (let l = top; l >= bottom; l--) {
        const nc = dc + lenC[l];
        const end = (i + l) & COST_MASK;
        if (nc < cost[end]) { cost[end] = nc; chosenLen[i + l] = l; chosenDist[i + l] = d; }
      }
    }
  }
}

function parseRange(data: Uint8Array, a: number, b: number, M: Matches, model: Model,
  cost: Float64Array, chosenLen: Uint16Array, chosenDist: Uint16Array, wasm: boolean): Parse {
  if (wasm) {
    const choices = parseChoicesWasm(data, a, b, M, model, DIST_CODE);
    chosenLen = choices.len;
    chosenDist = choices.dist;
  } else parseChoices(data, a, b, M, model, cost, chosenLen, chosenDist);
  const n = b - a;
  let count = 0;
  for (let j = n; j > 0; j -= chosenLen[j]) count++;
  const len = new Uint16Array(count), dist = new Uint16Array(count);
  let t = count;
  for (let j = n; j > 0;) {
    const l = chosenLen[j];
    t--;
    len[t] = l;
    dist[t] = l === 1 ? 0 : chosenDist[j];
    j -= l;
  }
  return { len, dist, count };
}

/** Greedy longest-match parse with one step of lazy evaluation, the first model's statistics. */
function greedyParse(data: Uint8Array, a: number, b: number, M: Matches): Parse {
  const n = b - a;
  let len = new Uint16Array(Math.min(n, Math.max(1024, n >>> 4)));
  let dist = new Uint16Array(len.length);
  let count = 0;
  const { mStart, mLen, mDist } = M;
  const longest = (pos: number) => {
    const k = mStart[pos + 1] - 1;
    if (k < mStart[pos]) return 0;
    return Math.min(mLen[k], b - pos);
  };
  let i = a;
  while (i < b) {
    if (count === len.length) {
      const cap = Math.min(n, 2 * count);
      const nextLen = new Uint16Array(cap), nextDist = new Uint16Array(cap);
      nextLen.set(len); nextDist.set(dist);
      len = nextLen; dist = nextDist;
    }
    const L = longest(i);
    if (L >= 3 && !(i + 1 < b && longest(i + 1) > L + 1)) {
      len[count] = L;
      dist[count] = mDist[mStart[i + 1] - 1];
      // a match cut by the range end keeps the longest's distance, which still holds for the shorter length
      count++;
      i += L;
    } else {
      len[count] = 1;
      count++;
      i++;
    }
  }
  return { len: len.subarray(0, count), dist: dist.subarray(0, count), count };
}

function statsOf(data: Uint8Array, a: number, p: Parse, t0 = 0, t1 = p.count): Stats {
  const ll = new Float64Array(286), d = new Float64Array(30);
  let pos = a;
  for (let t = 0; t < t0; t++) pos += p.len[t];
  for (let t = t0; t < t1; t++) {
    const l = p.len[t];
    if (l === 1) ll[data[pos]]++;
    else {
      ll[257 + LEN_CODE[l]]++;
      d[DIST_CODE[p.dist[t]]]++;
    }
    pos += l;
  }
  ll[256] = 1;
  return { ll, d };
}

// ---------------------------------------------------------------------------------------------- Huffman

const HUFF_SYMBOLS = 286;
const huffWeight = new Float64Array(HUFF_SYMBOLS * 15);
const huffLeft = new Uint16Array(huffWeight.length);
const huffRight = new Uint16Array(huffWeight.length);
const huffUse = new Uint16Array(huffWeight.length);
const huffLists = [new Uint16Array(2 * HUFF_SYMBOLS), new Uint16Array(2 * HUFF_SYMBOLS)];
const huffKeys = new Float64Array(HUFF_SYMBOLS);

/** Length-limited code lengths by package-merge. */
export function huffLengths(freq: ArrayLike<number>, maxBits: number): Uint8Array {
  const n = freq.length;
  const out = new Uint8Array(n);
  let count = 0;
  let packed = true;
  for (let s = 0; s < n; s++) {
    const weight = freq[s];
    if (!(weight > 0)) continue;
    if (!Number.isSafeInteger(weight) || weight >= 0x200000000000) packed = false;
    huffKeys[count++] = weight * 512 + s;
  }
  if (count === 0) return out;
  const keys = huffKeys.subarray(0, count);
  if (packed) keys.sort();
  else {
    const syms: number[] = [];
    for (let s = 0; s < n; s++) if (freq[s] > 0) syms.push(s);
    syms.sort((x, y) => freq[x] - freq[y] || x - y);
    keys.set(syms);
  }
  const symbol = (i: number) => keys[i] & 511;
  if (count === 1) { out[symbol(0)] = 1; return out; }
  let [cur, next] = huffLists;
  for (let i = 0; i < count; i++) { cur[i] = i; huffWeight[i] = freq[symbol(i)]; }
  let size = count;
  let end = count;
  for (let lvl = 1; lvl < maxBits; lvl++) {
    const start = end;
    for (let j = 0; j + 1 < size; j += 2) {
      const l = cur[j], r = cur[j + 1];
      huffLeft[end] = l;
      huffRight[end] = r;
      huffWeight[end++] = huffWeight[l] + huffWeight[r];
    }
    size = 0;
    let x = 0, y = start;
    while (x < count || y < end) {
      next[size++] = y >= end || (x < count && huffWeight[x] <= huffWeight[y]) ? x++ : y++;
    }
    [cur, next] = [next, cur];
  }
  huffUse.fill(0, 0, end);
  for (let j = 0; j < 2 * count - 2; j++) huffUse[cur[j]]++;
  for (let j = end - 1; j >= count; j--) {
    const used = huffUse[j];
    huffUse[huffLeft[j]] += used;
    huffUse[huffRight[j]] += used;
  }
  for (let j = 0; j < count; j++) out[symbol(j)] = huffUse[j];
  return out;
}

/** Canonical codes, bit-reversed for LSB-first output. */
function codesOf(lens: Uint8Array): Uint16Array {
  const maxB = 16;
  const blCount = new Uint16Array(maxB);
  for (const l of lens) if (l) blCount[l]++;
  const next = new Uint16Array(maxB);
  let code = 0;
  for (let b = 1; b < maxB; b++) {
    code = (code + blCount[b - 1]) << 1;
    next[b] = code;
  }
  const out = new Uint16Array(lens.length);
  for (let s = 0; s < lens.length; s++) {
    const l = lens[s];
    if (!l) continue;
    let c = next[l]++;
    let r = 0;
    for (let b = 0; b < l; b++) { r = (r << 1) | (c & 1); c >>= 1; }
    out[s] = r;
  }
  return out;
}

const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];

/** The code-length alphabet's symbols for the concatenated lengths, using the repeat codes `use` allows (bit 0: 16, 1: 17, 2: 18). */
function rleLengths(all: Uint8Array, use: number): { sym: number[]; extra: number[] } {
  const sym: number[] = [], extra: number[] = [];
  const n = all.length;
  let i = 0;
  while (i < n) {
    const v = all[i];
    let run = 1;
    while (i + run < n && all[i + run] === v) run++;
    let r = run;
    if (v === 0) {
      while (r >= 11 && use & 4) { const c = Math.min(r, 138); sym.push(18); extra.push(c - 11); r -= c; }
      while (r >= 3 && use & 2) { const c = Math.min(r, 10); sym.push(17); extra.push(c - 3); r -= c; }
      while (r > 0) { sym.push(0); extra.push(0); r--; }
    } else {
      sym.push(v); extra.push(0); r--;
      while (r >= 3 && use & 1) { const c = Math.min(r, 6); sym.push(16); extra.push(c - 3); r -= c; }
      while (r > 0) { sym.push(v); extra.push(0); r--; }
    }
    i += run;
  }
  return { sym, extra };
}

type Header = { llLens: Uint8Array; dLens: Uint8Array; hlit: number; hdist: number; clLens: Uint8Array; hclen: number; sym: number[]; extra: number[]; bits: number };

function headerOf(llFreq: ArrayLike<number>, dFreq: ArrayLike<number>): Header {
  const llLens = huffLengths(llFreq, 15);
  let dLens = huffLengths(dFreq, 15);
  // a block with no distances still writes one distance code
  let anyD = false;
  for (const l of dLens) if (l) { anyD = true; break; }
  if (!anyD) { dLens = new Uint8Array(30); dLens[0] = 1; }
  let hlit = 286; while (hlit > 257 && llLens[hlit - 1] === 0) hlit--;
  let hdist = 30; while (hdist > 1 && dLens[hdist - 1] === 0) hdist--;
  const all = new Uint8Array(hlit + hdist);
  all.set(llLens.subarray(0, hlit), 0);
  all.set(dLens.subarray(0, hdist), hlit);
  let best: Header | null = null;
  for (let use = 0; use < 8; use++) {
    const { sym, extra } = rleLengths(all, use);
    const f = new Uint32Array(19);
    for (const s of sym) f[s]++;
    const clLens = huffLengths(f, 7);
    let hclen = 19; while (hclen > 4 && clLens[CL_ORDER[hclen - 1]] === 0) hclen--;
    let bits = 14 + 3 * hclen;
    for (let j = 0; j < sym.length; j++) {
      const s = sym[j];
      bits += clLens[s] + (s === 16 ? 2 : s === 17 ? 3 : s === 18 ? 7 : 0);
    }
    if (!best || bits < best.bits) best = { llLens, dLens, hlit, hdist, clLens, hclen, sym, extra, bits };
  }
  return best!;
}

/** Bits a block of these statistics takes under dynamic codes (header included, EOB included). */
function blockBits(st: Stats): number {
  const h = headerOf(st.ll, st.d);
  let bits = 3 + h.bits;
  for (let s = 0; s < 286; s++) if (st.ll[s]) bits += st.ll[s] * (h.llLens[s] + (s >= 257 ? LEN_XB[s - 257] : 0));
  for (let s = 0; s < 30; s++) if (st.d[s]) bits += st.d[s] * (h.dLens[s] + DIST_XB[s]);
  return bits;
}

// ---------------------------------------------------------------------------------------------- bit output

class BitWriter {
  buf: Uint8Array;
  pos = 0;
  acc = 0;
  cnt = 0;
  constructor(cap: number) { this.buf = new Uint8Array(cap); }
  put(v: number, n: number) {
    this.acc |= v << this.cnt;
    this.cnt += n;
    while (this.cnt >= 8) {
      if (this.pos >= this.buf.length) { const b = new Uint8Array(this.buf.length * 2); b.set(this.buf); this.buf = b; }
      this.buf[this.pos++] = this.acc & 0xff;
      this.acc >>>= 8;
      this.cnt -= 8;
    }
  }
  flush() { if (this.cnt > 0) this.put(0, 8 - this.cnt); }
}

function writeBlock(w: BitWriter, data: Uint8Array, a: number, p: Parse, t0: number, t1: number, final: boolean) {
  const st = statsOf(data, a, p, t0, t1);
  const h = headerOf(st.ll, st.d);
  w.put(final ? 1 : 0, 1);
  w.put(2, 2);
  w.put(h.hlit - 257, 5);
  w.put(h.hdist - 1, 5);
  w.put(h.hclen - 4, 4);
  for (let j = 0; j < h.hclen; j++) w.put(h.clLens[CL_ORDER[j]], 3);
  const clCodes = codesOf(h.clLens);
  for (let j = 0; j < h.sym.length; j++) {
    const s = h.sym[j];
    w.put(clCodes[s], h.clLens[s]);
    if (s === 16) w.put(h.extra[j], 2);
    else if (s === 17) w.put(h.extra[j], 3);
    else if (s === 18) w.put(h.extra[j], 7);
  }
  const llC = codesOf(h.llLens), dC = codesOf(h.dLens);
  const llL = h.llLens, dL = h.dLens;
  let pos = a;
  for (let t = 0; t < t0; t++) pos += p.len[t];
  for (let t = t0; t < t1; t++) {
    const l = p.len[t];
    if (l === 1) {
      const b = data[pos];
      w.put(llC[b], llL[b]);
    } else {
      const c = LEN_CODE[l];
      w.put(llC[257 + c], llL[257 + c]);
      if (LEN_XB[c]) w.put(l - LEN_BASE[c], LEN_XB[c]);
      const d = p.dist[t];
      const dc = DIST_CODE[d];
      w.put(dC[dc], dL[dc]);
      if (DIST_XB[dc]) w.put(d - DIST_BASE[dc], DIST_XB[dc]);
    }
    pos += l;
  }
  w.put(llC[256], llL[256]);
}

// ---------------------------------------------------------------------------------------------- driver

export type Options = { depth: number; nice: number; passes: number; blockPasses: number; maxBlocks: number; reps: number; wasm?: boolean };

function bitsOfParse(data: Uint8Array, a: number, p: Parse): number {
  return blockBits(statsOf(data, a, p));
}

/** Iterated optimal parse of [a, b): the cheapest of `passes` model refinements. */
function refine(data: Uint8Array, a: number, b: number, M: Matches, passes: number, start: Model | Parse, buf: { cost: Float64Array; cl: Uint16Array; cd: Uint16Array }, wasm = false): { p: Parse; bits: number } {
  let best: { p: Parse; bits: number } | null = null;
  let model: Model;
  if ('count' in start) {
    const st = statsOf(data, a, start);
    best = { p: start, bits: blockBits(st) };
    model = modelOf(st);
  } else model = start;
  for (let it = 0; it < passes; it++) {
    const p = parseRange(data, a, b, M, model, buf.cost, buf.cl, buf.cd, wasm);
    const st = statsOf(data, a, p);
    const bits = blockBits(st);
    if (!best || bits < best.bits) {
      const gain = best ? best.bits - bits : Infinity;
      best = { p, bits };
      if (gain < bits * CONVERGED) break;
    } else if (it >= 1) break;
    const next = modelOf(st);
    if (next.lit.every((cost, i) => cost === model.lit[i]) &&
        next.dist.every((cost, i) => cost === model.dist[i])) break;
    model = next;
  }
  return best!;
}

/** Split points (token indices) for a parse, recursively where two blocks cost less than one. */
function splitTokens(data: Uint8Array, a: number, p: Parse, maxBlocks: number): number[] {
  // cumulative symbol counts every SPLIT_GRAIN tokens: a range's counts are two rows' difference
  const G = SPLIT_GRAIN;
  const nck = Math.floor(p.count / G) + 1; // checkpoints at token G*c, plus the end
  const W = 316;
  const cum = new Int32Array((nck + 1) * W);
  const tokAt = (c: number) => (c >= nck ? p.count : c * G);
  {
    const row = new Int32Array(W);
    let pos = a, t = 0;
    for (let c = 1; c <= nck; c++) {
      const end = tokAt(c);
      for (; t < end; t++) {
        const l = p.len[t];
        if (l === 1) row[data[pos]]++;
        else { row[257 + LEN_CODE[l]]++; row[286 + DIST_CODE[p.dist[t]]]++; }
        pos += l;
      }
      cum.set(row, c * W);
    }
  }
  const stc: Stats = { ll: new Float64Array(286), d: new Float64Array(30) };
  const cost = (c0: number, c1: number) => {
    const o1 = c1 * W, o0 = c0 * W;
    for (let s = 0; s < 286; s++) stc.ll[s] = cum[o1 + s] - cum[o0 + s];
    for (let s = 0; s < 30; s++) stc.d[s] = cum[o1 + 286 + s] - cum[o0 + 286 + s];
    stc.ll[256] = 1;
    return blockBits(stc);
  };
  const splits: number[] = [];
  const todo: Array<[number, number, number]> = [[0, nck, cost(0, nck)]];
  let blocks = 1;
  while (todo.length && blocks < maxBlocks) {
    // split the most expensive range first
    todo.sort((x, y) => y[2] - x[2] || x[0] - y[0]);
    const [t0, t1, whole] = todo.shift()!;
    if (t1 - t0 < 2) continue;
    // narrow down the best split point (zopfli-style): sample, then zoom in around the best sample
    let lo = t0 + 1, hi = t1 - 1;
    let bestT = -1, bestC = Infinity, bestL = 0, bestR = 0;
    const tryAt = (t: number) => {
      const cl = cost(t0, t), cr = cost(t, t1);
      if (cl + cr < bestC) { bestC = cl + cr; bestT = t; bestL = cl; bestR = cr; }
    };
    const K = 9;
    while (hi - lo > 2 * K) {
      for (let j = 1; j <= K; j++) tryAt(Math.floor(lo + ((hi - lo) * j) / (K + 1)));
      const step = (hi - lo) / (K + 1);
      lo = Math.max(t0 + 1, Math.floor(bestT - step));
      hi = Math.min(t1 - 1, Math.ceil(bestT + step));
    }
    for (let t = lo; t <= hi; t++) tryAt(t);
    if (bestT > 0 && bestC < whole - SPLIT_GAIN) {
      splits.push(bestT);
      todo.push([t0, bestT, bestL], [bestT, t1, bestR]);
      blocks++;
    }
  }
  let pos = a, t = 0;
  return splits.sort((x, y) => x - y).map((c) => {
    const end = tokAt(c);
    while (t < end) pos += p.len[t++];
    return pos;
  });
}

/** A pass that saves less than this share of the bits ends the refinement. */
const CONVERGED = 0.0005;

/** Tokens between the points a split may fall on. */
const SPLIT_GRAIN = 112;
/** Bits a split must save to be made. */
const SPLIT_GAIN = 48;

const parseBuf = { cost: new Float64Array(COST_MASK + 1), cl: new Uint16Array(0), cd: new Uint16Array(0) };

/** The zlib stream of `data`. */
export function deflateOptimal(data: Uint8Array, o: Options, M: Matches = findMatches(data, o.depth, o.nice)): Uint8Array {
  const n = data.length;
  const buf = parseBuf;
  if (!o.wasm && buf.cl.length <= n) {
    buf.cl = new Uint16Array(n + 1);
    buf.cd = new Uint16Array(n + 1);
  }
  const greedy = greedyParse(data, 0, n, M);
  if (o.reps > 0 && !M.reps) M.reps = popularDistances(greedy, o.reps);
  const whole = refine(data, 0, n, M, o.passes, greedy, buf, o.wasm);
  const cuts = o.maxBlocks > 1 ? splitTokens(data, 0, whole.p, o.maxBlocks) : [];
  const bounds = [0, ...cuts, n];
  const w = new BitWriter(Math.max(1024, n >>> 2));
  for (let j = 0; j + 1 < bounds.length; j++) {
    const a = bounds[j], b = bounds[j + 1];
    // start this block's model from the whole parse's tokens inside it
    let p: Parse;
    if (bounds.length > 2 && o.blockPasses > 0) {
      const sub = sliceParse(whole.p, a, b);
      const start = modelOf(statsOf(data, a, sub));
      const local = o.reps ? popularDistances(sub, o.reps) : [];
      const r = refine(data, a, b, { ...M, reps: local }, o.blockPasses, start, buf, o.wasm);
      p = bitsOfParse(data, a, sub) <= r.bits ? sub : r.p;
    } else p = bounds.length > 2 ? sliceParse(whole.p, a, b) : whole.p;
    writeBlock(w, data, a, p, 0, p.count, j + 2 === bounds.length);
  }
  w.flush();
  const body = w.buf.subarray(0, w.pos);
  const out = new Uint8Array(body.length + 6);
  out[0] = 0x78; out[1] = 0xda;
  out.set(body, 2);
  const ad = adler32(data);
  out[out.length - 4] = ad >>> 24; out[out.length - 3] = (ad >>> 16) & 0xff; out[out.length - 2] = (ad >>> 8) & 0xff; out[out.length - 1] = ad & 0xff;
  return out;
}

/** The tokens of a whole parse (starting at byte 0) that cover [a, b); cut points are token boundaries. */
function sliceParse(p: Parse, a: number, b: number): Parse {
  let pos = 0, t0 = -1, t1 = p.count;
  for (let t = 0; t < p.count; t++) {
    if (pos === a && t0 < 0) t0 = t;
    if (pos === b) { t1 = t; break; }
    pos += p.len[t];
  }
  if (t0 < 0) t0 = p.count;
  return { len: p.len.subarray(t0, t1), dist: p.dist.subarray(t0, t1), count: t1 - t0 };
}
