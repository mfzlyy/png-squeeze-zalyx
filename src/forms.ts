// The lossless forms an image can be written in (colour type, palette, tRNS) and the row filters.

export type Form = {
  name: string;
  colourType: number;
  bpp: number;
  samples: Uint8Array;
  plte: Uint8Array | null;
  trns: Uint8Array | null;
};

function words(rgba: Uint8Array): Uint32Array {
  const a = rgba.byteOffset % 4 === 0 ? rgba : rgba.slice();
  return new Uint32Array(a.buffer, a.byteOffset, a.length >>> 2);
}

type Colour = { word: number; r: number; g: number; b: number; a: number; count: number };

export function analyse(rgba: Uint8Array) {
  const n = rgba.length >>> 2;
  const u = words(rgba);
  let opaque = true, grey = true;
  const counts = new Map<number, number>();
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    if (rgba[d + 3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!many) {
      const c = u[i];
      const k = counts.get(c);
      if (k === undefined) {
        if (counts.size === 256) many = true;
        else counts.set(c, 1);
      } else counts.set(c, k + 1);
    }
  }
  let colours: Colour[] | null = null;
  if (!many) {
    colours = [];
    const tmp = new Uint32Array(1);
    const tb = new Uint8Array(tmp.buffer);
    for (const [w, count] of counts) {
      tmp[0] = w;
      colours.push({ word: w, r: tb[0], g: tb[1], b: tb[2], a: tb[3], count });
    }
  }
  return { opaque, grey, colours };
}

/** The one fully transparent grey/RGB value that can stand for alpha via tRNS, or -1. */
function transparentKey(rgba: Uint8Array, grey: boolean): number {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return -1;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v;
    else if (key !== v) return -1;
  }
  if (key === -1) return -1;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (v === key) return -1;
  }
  return key;
}

function samplesOf(rgba: Uint8Array, ct: number): Uint8Array {
  if (ct === 6) return rgba;
  const n = rgba.length >>> 2;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (ct === 0) out[s] = rgba[d];
    else if (ct === 4) { out[s] = rgba[d]; out[s + 1] = rgba[d + 3]; }
    else { out[s] = rgba[d]; out[s + 1] = rgba[d + 1]; out[s + 2] = rgba[d + 2]; }
  }
  return out;
}

const lum = (c: Colour) => 299 * c.r + 587 * c.g + 114 * c.b;

/**
 * Palette orders. Transparent entries first so tRNS is short. 'count' and 'lum' are the obvious ones; 'adjacent'
 * greedily chains colours that sit next to each other in the image, so filtered differences stay small.
 */
function order(colours: Colour[], how: string, rgba: Uint8Array, width: number): Colour[] {
  const transp = colours.filter((c) => c.a !== 255).sort((x, y) => x.a - y.a || y.count - x.count || x.word - y.word);
  const opaque = colours.filter((c) => c.a === 255);
  if (how === 'count') opaque.sort((x, y) => y.count - x.count || x.word - y.word);
  else if (how === 'lum') opaque.sort((x, y) => lum(x) - lum(y) || x.word - y.word);
  else {
    // co-occurrence of horizontally and vertically adjacent colours
    const all = [...transp, ...opaque];
    const idx = new Map(all.map((c, i) => [c.word, i]));
    const m = all.length;
    const co = new Float64Array(m * m);
    const u = words(rgba);
    const n = u.length;
    for (let i = 1; i < n; i++) {
      const a = idx.get(u[i])!, b = idx.get(u[i - 1])!;
      if (a !== b) { co[a * m + b]++; co[b * m + a]++; }
      if (i >= width) {
        const c = idx.get(u[i - width])!;
        if (a !== c) { co[a * m + c]++; co[c * m + a]++; }
      }
    }
    const used = new Uint8Array(m);
    const chain: number[] = [];
    for (let i = 0; i < transp.length; i++) { chain.push(i); used[i] = 1; }
    let cur = -1;
    if (chain.length === 0) {
      // start from the most common colour
      let best = 0;
      for (let i = 1; i < m; i++) if (all[i].count > all[best].count) best = i;
      chain.push(best); used[best] = 1; cur = best;
    } else cur = chain[chain.length - 1];
    while (chain.length < m) {
      let best = -1, bv = -1;
      for (let j = 0; j < m; j++) {
        if (used[j]) continue;
        const v = co[cur * m + j] * 1e6 + all[j].count;
        if (v > bv) { bv = v; best = j; }
      }
      chain.push(best); used[best] = 1; cur = best;
    }
    return chain.map((i) => all[i]);
  }
  return [...transp, ...opaque];
}

function paletteForm(rgba: Uint8Array, colours: Colour[], how: string, width: number): Form {
  const entries = order(colours, how, rgba, width);
  const index = new Map(entries.map((c, i) => [c.word, i]));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.r; plte[i * 3 + 1] = c.g; plte[i * 3 + 2] = c.b;
    if (c.a !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.a);
  const u = words(rgba);
  const samples = new Uint8Array(u.length);
  for (let i = 0; i < u.length; i++) samples[i] = index.get(u[i])!;
  return { name: 'pal-' + how, colourType: 3, bpp: 1, samples, plte, trns };
}

export function formsOf(rgba: Uint8Array, width: number): Form[] {
  const { opaque, grey, colours } = analyse(rgba);
  const forms: Form[] = [];
  if (colours !== null) {
    for (const how of ['count', 'lum', 'adjacent']) forms.push(paletteForm(rgba, colours, how, width));
  }
  const key = opaque ? -1 : transparentKey(rgba, grey);
  let ct: number;
  let trns: Uint8Array | null = null;
  if (grey) {
    ct = opaque || key >= 0 ? 0 : 4;
    if (key >= 0) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key >= 0 ? 2 : 6;
    if (key >= 0) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  // A palette of a colour image is far smaller than its RGB(A) form, so only grey images also try channels then.
  if (colours === null || grey) {
    const bpp = ({ 0: 1, 2: 3, 4: 2, 6: 4 } as Record<number, number>)[ct];
    forms.push({ name: 'ct' + ct, colourType: ct, bpp, samples: samplesOf(rgba, ct), plte: null, trns });
  }
  return forms;
}

/** Filters one row with filter `t`, writing into out (stride bytes). */
export function filterRow(t: number, cur: Uint8Array, prev: Uint8Array | null, bpp: number, out: Uint8Array) {
  const n = cur.length;
  if (t === 0) { out.set(cur); return; }
  if (t === 1) {
    for (let i = 0; i < bpp; i++) out[i] = cur[i];
    for (let i = bpp; i < n; i++) out[i] = (cur[i] - cur[i - bpp]) & 0xff;
    return;
  }
  if (t === 2) {
    if (!prev) { out.set(cur); return; }
    for (let i = 0; i < n; i++) out[i] = (cur[i] - prev[i]) & 0xff;
    return;
  }
  if (t === 3) {
    for (let i = 0; i < bpp; i++) out[i] = (cur[i] - ((prev ? prev[i] : 0) >>> 1)) & 0xff;
    for (let i = bpp; i < n; i++) out[i] = (cur[i] - ((cur[i - bpp] + (prev ? prev[i] : 0)) >>> 1)) & 0xff;
    return;
  }
  // paeth
  if (!prev) {
    for (let i = 0; i < bpp; i++) out[i] = cur[i];
    for (let i = bpp; i < n; i++) out[i] = (cur[i] - cur[i - bpp]) & 0xff;
    return;
  }
  for (let i = 0; i < bpp; i++) out[i] = (cur[i] - prev[i]) & 0xff;
  for (let i = bpp; i < n; i++) {
    const a = cur[i - bpp], b = prev[i], c = prev[i - bpp];
    const p = a + b - c;
    const pa = p > a ? p - a : a - p, pb = p > b ? p - b : b - p, pc = p > c ? p - c : c - p;
    out[i] = (cur[i] - (pa <= pb && pa <= pc ? a : pb <= pc ? b : c)) & 0xff;
  }
}
