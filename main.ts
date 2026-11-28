import { mkdirSync, readFileSync, readdirSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { constants, crc32, deflateRawSync, deflateSync, inflateSync } from 'node:zlib';
import { optimizeDeflate } from './deflate.mjs';

const pngSignature = Buffer.from([137, 80, 78, 71, 13, 10, 26, 10]);

function readScreenshot(file) {
  const width = file.readUInt32BE(16);
  const height = file.readUInt32BE(20);
  const idat = [];
  for (let at = 8; at + 12 <= file.length;) {
    const length = file.readUInt32BE(at);
    if (file.toString('ascii', at + 4, at + 8) === 'IDAT') {
      idat.push(file.subarray(at + 8, at + 8 + length));
    }
    at += length + 12;
  }
  const stride = 4 * width;
  const raw = inflateSync(Buffer.concat(idat));
  const rgba = Buffer.allocUnsafe(stride * height);
  for (let y = 0; y < height; y++) {
    const at = y * (stride + 1);
    if (raw[at] !== 0) throw new Error('Expected an unfiltered source screenshot');
    raw.copy(rgba, y * stride, at + 1, at + stride + 1);
  }
  return { width, height, rgba };
}

function chunk(name, data) {
  const out = Buffer.allocUnsafe(data.length + 12);
  out.writeUInt32BE(data.length);
  out.write(name, 4, 4, 'ascii');
  out.set(data, 8);
  out.writeUInt32BE(crc32(out.subarray(4, -4)), out.length - 4);
  return out;
}

function writePng(width, height, { type, palette, transparency }, zlib) {
  const ihdr = Buffer.alloc(13);
  ihdr.writeUInt32BE(width);
  ihdr.writeUInt32BE(height, 4);
  ihdr[8] = 8;
  ihdr[9] = type;
  const chunks = [pngSignature, chunk('IHDR', ihdr)];
  if (palette) chunks.push(chunk('PLTE', palette));
  if (transparency) chunks.push(chunk('tRNS', transparency));
  chunks.push(chunk('IDAT', zlib), chunk('IEND', Buffer.alloc(0)));
  return Buffer.concat(chunks);
}

function* colorForms(rgba, width) {
  const pixels = new Uint32Array(rgba.buffer, rgba.byteOffset, rgba.length / 4);
  const counts = new Map();
  let gray = true;
  let opaque = true;
  let key = -1;
  let keyable = true;
  for (let p = 0, i = 0; i < rgba.length; p++, i += 4) {
    const [r, g, b, a] = [rgba[i], rgba[i + 1], rgba[i + 2], rgba[i + 3]];
    if (r !== g || r !== b) gray = false;
    if (a !== 255) {
      opaque = false;
      const rgb = (r << 16) | (g << 8) | b;
      if (a !== 0 || (key !== -1 && key !== rgb)) keyable = false;
      key = rgb;
    }
    if (counts.size <= 256) {
      const value = pixels[p];
      const color = counts.get(value);
      if (color) color.count++;
      else counts.set(value, { value, r, g, b, a, count: 1, id: counts.size });
    }
  }

  if (counts.size <= 256) {
    const colors = [...counts.values()];
    const indices = new Uint8Array(pixels.length);
    for (let p = 0; p < pixels.length; p++) indices[p] = counts.get(pixels[p]).id;
    const adjacency = new Uint32Array(colors.length ** 2);
    const n = colors.length;
    for (let p = 0; p < indices.length; p++) {
      const a = indices[p];
      for (const b of [p % width ? indices[p - 1] : a, p >= width ? indices[p - width] : a]) {
        if (a !== b) {
          adjacency[a * n + b]++;
          adjacency[b * n + a]++;
        }
      }
    }
    const frequency = (a, b) => b.count - a.count || a.id - b.id;
    const luma = ({ r, g, b }) => 299 * r + 587 * g + 114 * b;
    const alphaFirst = (a, b) => Number(a.a === 255) - Number(b.a === 255);
    const byCount = [...colors].sort((a, b) => alphaFirst(a, b) || frequency(a, b));
    const byLuma = [...colors].sort((a, b) => alphaFirst(a, b) || luma(a) - luma(b) || frequency(a, b));
    const byNeighbors = [];
    const unplaced = [...byCount];
    while (unplaced.length) {
      const last = byNeighbors.at(-1);
      const group = unplaced[0].a === 255;
      let selected = 0;
      if (last && (last.a === 255) === group) {
        for (let i = 1; i < unplaced.length && (unplaced[i].a === 255) === group; i++) {
          if (adjacency[last.id * n + unplaced[i].id] > adjacency[last.id * n + unplaced[selected].id]) selected = i;
        }
      }
      byNeighbors.push(unplaced.splice(selected, 1)[0]);
    }

    const seenOrders = new Set();
    for (const entries of [byCount, byLuma, byNeighbors]) {
      const order = entries.map((c) => c.id).join();
      if (seenOrders.has(order)) continue;
      seenOrders.add(order);
      const lookup = new Uint8Array(n);
      const palette = Buffer.allocUnsafe(n * 3);
      const transparency = [];
      entries.forEach((c, i) => {
        lookup[c.id] = i;
        palette[i * 3] = c.r;
        palette[i * 3 + 1] = c.g;
        palette[i * 3 + 2] = c.b;
        if (c.a !== 255) transparency.push(c.a);
      });
      yield {
        type: 3,
        bpp: 1,
        data: indices.map((i) => lookup[i]),
        palette,
        transparency: transparency.length ? Buffer.from(transparency) : null,
      };
    }
  }

  if (!opaque && keyable) {
    for (let i = 0; i < rgba.length; i += 4) {
      if (rgba[i + 3] === 255 && ((rgba[i] << 16) | (rgba[i + 1] << 8) | rgba[i + 2]) === key) {
        keyable = false;
        break;
      }
    }
  }
  const type = opaque || keyable ? (gray ? 0 : 2) : (gray ? 4 : 6);
  const bpp = type === 0 ? 1 : type === 2 ? 3 : type === 4 ? 2 : 4;
  const data = type === 6 ? rgba : Buffer.allocUnsafe(pixels.length * bpp);
  if (type !== 6) {
    for (let p = 0, i = 0; i < rgba.length; p += bpp, i += 4) {
      data[p] = rgba[i];
      if (type === 4) data[p + 1] = rgba[i + 3];
      if (type === 2) {
        data[p + 1] = rgba[i + 1];
        data[p + 2] = rgba[i + 2];
      }
    }
  }
  const transparency = !opaque && keyable
    ? (gray ? Buffer.from([0, key & 255]) : Buffer.from([0, key >>> 16, 0, (key >>> 8) & 255, 0, key & 255]))
    : null;
  yield { type, bpp, data, transparency, palette: null };
}

function paeth(a, b, c) {
  const pa = Math.abs(b - c);
  const pb = Math.abs(a - c);
  const pc = Math.abs(a + b - c - c);
  return pa <= pb && pa <= pc ? a : pb <= pc ? b : c;
}

function rowFilters({ bpp, data }, width, height, context) {
  const stride = width * bpp;
  const pitch = stride + 1;
  const filters = Array.from({ length: 5 }, () => Buffer.allocUnsafe(pitch * height));
  const adaptive = Array.from({ length: context ? 5 : 4 }, () => Buffer.allocUnsafe(pitch * height));
  const pairs = new Uint32Array(65536);
  const histogram = new Uint32Array(256);
  const entropy = Float64Array.from({ length: pitch + 1 }, (_, i) => i && i * Math.log2(i));
  const choices = new Uint8Array(adaptive.length);
  const scores = new Float64Array(adaptive.length);
  const previous = new Uint8Array(adaptive.length);
  for (let y = 0; y < height; y++) {
    const base = y * stride;
    const offset = y * pitch;
    for (let f = 0; f < 5; f++) filters[f][offset] = f;
    filters[0].set(data.subarray(base, base + stride), offset + 1);
    for (let x = 0; x < stride; x++) {
      const i = base + x;
      const a = x >= bpp ? data[i - bpp] : 0;
      const b = y ? data[i - stride] : 0;
      const c = y && x >= bpp ? data[i - stride - bpp] : 0;
      const raw = data[i];
      const at = offset + 1 + x;
      filters[1][at] = raw - a;
      filters[2][at] = raw - b;
      filters[3][at] = raw - ((a + b) >>> 1);
      filters[4][at] = raw - paeth(a, b, c);
    }
    choices.fill(0);
    scores.fill(Infinity);
    for (let f = 0; f < 5; f++) {
      const row = filters[f];
      const stamp = y * 5 + f + 1;
      histogram.fill(0);
      let sum = 0;
      let distinct = 0;
      let changes = 0;
      let prior = row[offset];
      for (let i = offset + 1, end = offset + pitch; i < end; i++) {
        const v = row[i];
        sum += Math.min(v, 256 - v);
        histogram[v]++;
        const pair = (prior << 8) | v;
        if (pairs[pair] !== stamp) {
          pairs[pair] = stamp;
          distinct++;
        }
        if (v !== prior) changes++;
        prior = v;
      }
      let entropyCost = 0;
      for (const n of histogram) entropyCost -= entropy[n];
      const scoresForFilter = [
        sum,
        distinct,
        entropyCost - (previous[2] === f ? 40 : 0),
        changes + distinct * 2 - (previous[3] === f ? 9 : 0),
      ];
      if (context) {
        const dictionary = adaptive[4].subarray(Math.max(0, offset - 32768), offset);
        const rowData = row.subarray(offset, offset + pitch);
        const cost = deflateRawSync(rowData, { level: 4, memLevel: 6, dictionary }).length;
        scoresForFilter.push(cost - (previous[4] === f ? 0.5 : 0));
      }
      for (let k = 0; k < adaptive.length; k++) {
        if (scoresForFilter[k] < scores[k]) {
          scores[k] = scoresForFilter[k];
          choices[k] = f;
        }
      }
    }
    for (let k = 0; k < adaptive.length; k++) {
      const f = choices[k];
      adaptive[k].set(filters[f].subarray(offset, offset + pitch), offset);
      previous[k] = f;
    }
  }
  return [...filters, ...adaptive];
}

function mixRows(alternatives, pitch, height, band, lookahead = 0) {
  const mixed = Buffer.allocUnsafe(pitch * height);
  const trial = Buffer.allocUnsafe(pitch * (band + lookahead));
  for (let row = 0; row < height; row += band) {
    const start = row * pitch;
    const end = Math.min(height, row + band) * pitch;
    const after = Math.min(height, row + band + lookahead) * pitch;
    const dictionary = mixed.subarray(Math.max(0, start - 32768), start);
    if (lookahead) trial.set(alternatives[0].subarray(end, after), end - start);
    let size = Infinity;
    let best;
    for (const raw of alternatives) {
      const part = raw.subarray(start, end);
      if (lookahead) trial.set(part);
      const bytes = deflateRawSync(lookahead ? trial.subarray(0, after - start) : part, {
        level: 4, memLevel: 7, dictionary,
      }).length;
      if (bytes < size) {
        size = bytes;
        best = part;
      }
    }
    mixed.set(best, start);
  }
  return mixed;
}

function squeeze({ width, height, rgba }) {
  const screened = [];
  for (const form of colorForms(rgba, width)) {
    const extra = (form.palette ? form.palette.length + 12 : 0) +
      (form.transparency ? form.transparency.length + 12 : 0);
    const filters = rowFilters(form, width, height, form.type !== 3);
    const pitch = width * form.bpp + 1;
    const mixed = [mixRows(filters, pitch, height, 16), mixRows(filters, pitch, height, 32)];
    if (form.type !== 3) {
      const base = [...filters, ...mixed].map((raw) => ({
        raw, bytes: deflateSync(raw, { level: 4, memLevel: 8 }).length,
      })).sort((a, b) => a.bytes - b.bytes).slice(0, 5).map((x) => x.raw);
      mixed.push(mixRows(base, pitch, height, 9, 4));
    }
    filters.push(...mixed);
    for (const raw of filters) {
      if (screened.some((s) => s.form === form && s.raw.equals(raw))) continue;
      const stream = deflateSync(raw, { level: 6, memLevel: 8 });
      screened.push({ form, raw, stream, extra });
      screened.sort((a, b) => a.stream.length + a.extra - b.stream.length - b.extra);
      if (screened.length > 5) screened.pop();
    }
  }
  let winner = screened[0];
  for (const candidate of screened) {
    for (const strategy of [constants.Z_DEFAULT_STRATEGY, constants.Z_FILTERED]) {
      const stream = deflateSync(candidate.raw, { level: 9, memLevel: 9, strategy });
      if (stream.length < candidate.stream.length) candidate.stream = stream;
    }
    if (candidate.stream.length + candidate.extra < winner.stream.length + winner.extra) winner = candidate;
  }
  screened.sort((a, b) => a.stream.length + a.extra - b.stream.length - b.extra);
  const zlibSize = winner.stream.length + winner.extra;
  for (const [index, candidate] of screened.entries()) {
    if (index > 1 || (index > 0 && candidate.stream.length + candidate.extra > zlibSize * 1.045)) break;
    const optimized = optimizeDeflate(candidate.raw, width * candidate.form.bpp + 1, index ? 1 : 2);
    if (optimized.length < candidate.stream.length) candidate.stream = optimized;
    if (candidate.stream.length + candidate.extra < winner.stream.length + winner.extra) winner = candidate;
  }
  return writePng(width, height, winner.form, winner.stream);
}

const input = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const output = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(input).sort()) {
  const image = readScreenshot(readFileSync(join(input, id, 'image.png')));
  mkdirSync(join(output, id), { recursive: true });
  writeFileSync(join(output, id, 'image.png'), squeeze(image));
}
