// Choosing a filter for each row: fixed filters, the minimum-sum and entropy heuristics, and brute force by zlib.
import { deflateRawSync, deflateSync } from 'node:zlib';
import { filterRow, type Form } from './forms.ts';

export type Choice = number | 'minsum' | 'entropy' | 'brute' | 'band' | 'band4' | 'band8' | 'band32';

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

function filterBands(form: Form, stride: number, height: number, raw: Uint8Array, context: number, bandRows: number, level = 6): Uint8Array {
  const pitch = stride + 1;
  const { samples, bpp } = form;
  const scratch = new Uint8Array(bandRows * pitch);
  for (let y = 0; y < height; y += bandRows) {
    const end = Math.min(height, y + bandRows);
    const band = scratch.subarray(0, (end - y) * pitch);
    const at = y * pitch;
    const dictionary = raw.subarray(Math.max(0, at - context), at);
    let min = Infinity;
    for (let f = 0; f < 5; f++) {
      for (let r = y; r < end; r++) {
        const dst = (r - y) * pitch;
        band[dst] = f;
        const row = r * stride;
        filterRow(f, samples.subarray(row, row + stride), r ? samples.subarray(row - stride, row) : null,
          bpp, band.subarray(dst + 1, dst + pitch));
      }
      const bytes = deflateSync(band, { level, memLevel: 9, dictionary }).length;
      if (bytes < min) { min = bytes; raw.set(band, at); }
    }
  }
  return raw;
}

export function mixBands(streams: Uint8Array[], pitch: number): Uint8Array {
  const out = new Uint8Array(streams[0].length);
  const step = 64 * pitch;
  for (let at = 0; at < out.length; at += step) {
    const dictionary = out.subarray(Math.max(0, at - 32768), at);
    let best: Uint8Array | undefined;
    let bytes = Infinity;
    for (const stream of streams) {
      const band = stream.subarray(at, at + step);
      const size = deflateRawSync(band, { level: 5, memLevel: 7, dictionary }).length;
      if (size < bytes) { best = band; bytes = size; }
    }
    out.set(best!, at);
  }
  return out;
}

/** The filtered image (each row behind its filter byte) for one choice. */
export function filtered(form: Form, width: number, height: number, choice: Choice, scratch: Uint8Array, context = 32768, level = 3): Uint8Array {
  const bpp = form.bpp;
  const stride = width * bpp;
  const raw = scratch.subarray(0, height * (stride + 1));
  if (choice === 'band4') return filterBands(form, stride, height, raw, context, 4, level);
  if (choice === 'band' || choice === 'band8' || choice === 'band32') {
    return filterBands(form, stride, height, raw, context, choice === 'band8' ? 8 : choice === 'band32' ? 32 : 16);
  }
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
