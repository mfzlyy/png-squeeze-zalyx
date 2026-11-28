// Choosing a filter for each row: fixed filters, the minimum-sum and entropy heuristics, and brute force by zlib.
import { deflateSync } from 'node:zlib';
import { filterRow, type Form } from './forms.ts';

export type Choice = number | 'minsum' | 'entropy' | 'brute';

const LOG2 = new Float64Array(65536);
for (let i = 1; i < LOG2.length; i++) LOG2[i] = i * Math.log2(i);

function signedSum(row: Uint8Array, start: number): number {
  let s = 0;
  for (let i = start; i < row.length; i++) s += row[i] < 128 ? row[i] : 256 - row[i];
  return s;
}

function entropyOf(row: Uint8Array, start: number, hist: Uint32Array): number {
  hist.fill(0);
  for (let i = start; i < row.length; i++) hist[row[i]]++;
  const n = row.length - start;
  let e = LOG2[n] || 0;
  for (let v = 0; v < 256; v++) if (hist[v]) e -= LOG2[hist[v]];
  return e;
}

/** The filtered image (each row behind its filter byte) for one choice. */
export function filtered(form: Form, width: number, height: number, choice: Choice, scratch: Uint8Array, context = 32768, level = 3): Uint8Array {
  const bpp = form.bpp;
  const stride = width * bpp;
  const raw = scratch.subarray(0, height * (stride + 1));
  const s = form.samples;
  const trial = Array.from({ length: 5 }, (_, t) => {
    const r = new Uint8Array(stride + 1);
    r[0] = t;
    return r;
  });
  const hist = new Uint32Array(256);
  const memLevel = form.colourType === 0 ? 9 : 6;
  for (let y = 0; y < height; y++) {
    const cur = s.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : s.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    if (typeof choice === 'number') {
      raw[at] = choice;
      filterRow(choice, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
      continue;
    }
    let best = 0, bestCost = Infinity;
    const before = raw.subarray(Math.max(0, at - context), at);
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prev, bpp, trial[t].subarray(1));
      let cost: number;
      if (choice === 'minsum') cost = signedSum(trial[t], 1);
      else if (choice === 'entropy') cost = entropyOf(trial[t], 1, hist);
      else cost = deflateSync(trial[t], before.length ? { level, memLevel, dictionary: before } : { level, memLevel }).length;
      if (cost < bestCost) { bestCost = cost; best = t; }
    }
    raw.set(trial[best], at);
  }
  return raw;
}
