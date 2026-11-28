import { mkdirSync, readFileSync, readdirSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { crc32, deflateRawSync, deflateSync, inflateSync } from 'node:zlib';
import { mixDeflateBands, optimizeDeflate } from './deflate.mjs';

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
    const r = rgba[i];
    const g = rgba[i + 1];
    const b = rgba[i + 2];
    const a = rgba[i + 3];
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
    if (probeSize(indices, width, indices.length / width) * 3 > 72 * width) {
      const palette = Buffer.allocUnsafe(colors.length * 3);
      const transparency = Buffer.alloc(colors.length);
      for (const { r, g, b, a, id } of colors) {
        palette.set([r, g, b], id * 3);
        transparency[id] = a;
      }
      yield { type: 3, bpp: 1, data: indices, palette, transparency: opaque ? null : transparency };
      return;
    }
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
    const byClusters = [...byNeighbors];
    for (let round = 0; round < 3; round++) {
      for (let a = 0; a < n; a++) {
        for (let b = a + 1; b < n && alphaFirst(byClusters[a], byClusters[b]) === 0; b++) {
          let gain = 0;
          for (let c = 0; c < n; c++) {
            if (c === a || c === b) continue;
            gain += (Math.abs(a - c) - Math.abs(b - c)) *
              (adjacency[byClusters[a].id * n + byClusters[c].id] -
                adjacency[byClusters[b].id * n + byClusters[c].id]);
          }
          if (gain > 0) [byClusters[a], byClusters[b]] = [byClusters[b], byClusters[a]];
        }
      }
    }

    const seenOrders = new Set();
    for (const entries of [byCount, byLuma, byNeighbors, byClusters]) {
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
    const seen = [];
    for (const raw of alternatives) {
      const part = raw.subarray(start, end);
      if (seen.some((other) => other.equals(part))) continue;
      seen.push(part);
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

function planRows(choices, pitch, height) {
  const band = Math.max(12, Math.ceil(32768 / pitch));
  const count = Math.ceil(height / band);
  const n = choices.length;
  const previous = new Uint8Array(n * count);
  let costs = new Float64Array(n);
  for (let g = 0; g < count; g++) {
    const start = g * band * pitch;
    const end = Math.min(height, (g + 1) * band) * pitch;
    const rows = choices.map((raw) => raw.subarray(start, end));
    const dictionaries = choices.map((raw) => raw.subarray(Math.max(0, start - 32768), start));
    const rowKeys = rows.map((part) => rows.findIndex((other) => other.equals(part)));
    const dictionaryKeys = dictionaries.map((part) => dictionaries.findIndex((other) => other.equals(part)));
    const lengths = new Uint32Array(n * n);
    const next = new Float64Array(n).fill(Infinity);
    for (let state = 0; state < n; state++) {
      for (let prior = 0; prior < (g ? n : 1); prior++) {
        const key = rowKeys[state] * n + dictionaryKeys[prior];
        const bytes = lengths[key] ||= deflateRawSync(rows[state], {
          level: 3, memLevel: 6, dictionary: dictionaries[prior],
        }).length;
        const cost = costs[prior] + bytes;
        if (cost < next[state]) {
          next[state] = cost;
          previous[g * n + state] = prior;
        }
      }
    }
    costs = next;
  }
  const selected = Buffer.allocUnsafe(pitch * height);
  let state = costs.indexOf(Math.min(...costs));
  for (let g = count - 1; g >= 0; g--) {
    const start = g * band * pitch;
    const end = Math.min(height, (g + 1) * band) * pitch;
    selected.set(choices[state].subarray(start, end), start);
    state = previous[g * n + state];
  }
  return selected;
}

function chooseRowPath(filters, pitch, height) {
  const states = 5;
  const backtrack = new Uint8Array(height * states);
  let scores = new Float64Array(states);
  for (let row = 0; row < height; row++) {
    const at = row * pitch;
    const next = new Float64Array(states);
    const min = Math.min(...scores);
    const prior = scores.indexOf(min);
    for (let f = 0; f < states; f++) {
      const data = filters[f];
      const dictionary = data.subarray(Math.max(0, at - 8192), at);
      const bits = deflateRawSync(data.subarray(at, at + pitch), { level: 3, memLevel: 5, dictionary }).length;
      const switchCost = min + 5 + bits * 0.06;
      const sameCost = scores[f];
      next[f] = Math.min(switchCost, sameCost) + bits;
      backtrack[row * states + f] = sameCost <= switchCost ? f : prior;
    }
    scores = next;
  }
  let f = scores.indexOf(Math.min(...scores));
  const raw = Buffer.allocUnsafe(pitch * height);
  for (let row = height - 1; row >= 0; row--) {
    const at = row * pitch;
    raw.set(filters[f].subarray(at, at + pitch), at);
    f = backtrack[row * states + f];
  }
  return raw;
}

function withOpaqueAlpha(raw, width, height, channels) {
  const pitch = width * channels + 1;
  const enlarged = Buffer.allocUnsafe(height * (width * (channels + 1) + 1));
  let at = 0;
  for (let y = 0; y < height; y++) {
    const row = y * pitch;
    const filter = raw[row];
    enlarged[at++] = filter;
    for (let x = 0, offset = row + 1; x < width; x++) {
      enlarged[at++] = raw[offset++];
      if (channels === 3) {
        enlarged[at++] = raw[offset++];
        enlarged[at++] = raw[offset++];
      }
      enlarged[at++] =
        filter === 0 || (filter === 1 && x === 0) || (filter === 2 && y === 0) ||
        (x === 0 && y === 0) ? 255 : filter === 3 && (x === 0 || y === 0) ? 128 : 0;
    }
  }
  return enlarged;
}

function sampleRatio({ raw, form }, width, height) {
  const pitch = width * form.bpp + 1;
  let optimal = 0;
  let standard = 0;
  for (let band = 1; band <= 2; band++) {
    const start = Math.floor((height - 6) * band / 3);
    const sample = raw.subarray(start * pitch, (start + 6) * pitch);
    optimal += optimizeDeflate(sample, pitch, 1, form.bpp).length;
    standard += deflateSync(sample, { level: 9, memLevel: 9 }).length;
  }
  return optimal / standard;
}

function probeSize(data, pitch, height) {
  const span = 12 * pitch;
  let bytes = 0;
  for (let k = 1; k <= 3; k++) {
    const at = Math.floor((height - 12) * k / 4) * pitch;
    bytes += deflateRawSync(data.subarray(at, at + span), { level: 2 }).length;
  }
  return bytes;
}

function sparseChanges(data, width, height, bpp) {
  const stride = width * bpp;
  for (let line = 1; line <= 12; line++) {
    const start = Math.floor(line * height / 13) * stride;
    let changes = 0;
    for (let x = start + bpp; x < start + stride; x += bpp) {
      for (let c = 0; c < bpp; c++) {
        if (data[x + c] === data[x + c - bpp]) continue;
        changes++;
        break;
      }
    }
    if (changes < width / 100 || changes > width / 11) return false;
  }
  return true;
}

function squeeze({ width, height, rgba }, budget) {
  const screened = [];
  let unfilteredPalette;
  let richForm;
  let richFilters;
  let hasPalette = false;
  for (const form of colorForms(rgba, width)) {
    hasPalette ||= form.type === 3;
    const extra = (form.palette ? form.palette.length + 12 : 0) +
      (form.transparency ? form.transparency.length + 12 : 0);
    const highEntropy = probeSize(form.data, width * form.bpp, height) * 2 > 36 * width * form.bpp;
    const sparse = form.bpp >= 3 && sparseChanges(form.data, width, height, form.bpp);
    const fullColor = !hasPalette && form.bpp >= 2;
    const limited = fullColor && (form.data.length > budget.fullColorBytes ||
      highEntropy && budget.highEntropyInputs === 0);
    if (fullColor && highEntropy && budget.highEntropyInputs) budget.highEntropyInputs--;
    const filters = rowFilters(form, width, height, !highEntropy && !sparse && !limited && form.type !== 2 && form.type !== 3);
    const pitch = width * form.bpp + 1;
    const probes = (highEntropy || sparse || limited) && filters.map((raw) => ({ raw, bytes: probeSize(raw, pitch, height) }))
      .sort((a, b) => a.bytes - b.bytes);
    if (probes && (sparse || limited || probes[0].bytes * 4 >= 36 * pitch)) {
      const trials = probes.slice(0, 2).map(({ raw }) => raw);
      let mixed;
      if (form.bpp > 1 && probes[0].bytes * 3 < 72 * pitch) {
        mixed = mixRows(filters, pitch, height, 24);
        trials.push(mixed);
      }
      for (const raw of trials) {
        const stream = deflateSync(raw, { level: raw === mixed ? 6 : 4, memLevel: 8 });
        const nativeOnly = stream.length * 56 >= raw.length || raw.length > budget.sparseBytes;
        screened.push({ form, raw, stream, extra, nativeOnly });
      }
      screened.sort((a, b) => a.stream.length + a.extra - b.stream.length - b.extra);
      if (screened.length > 5) screened.length = 5;
      if (screened.some((candidate) => candidate.form === form && !candidate.nativeOnly)) {
        budget.sparseBytes -= form.data.length;
      }
      continue;
    }
    if (fullColor) budget.fullColorBytes -= form.data.length;
    const mixed = [];
    if (form.type !== 3) {
      mixed.push(mixRows(filters, pitch, height, 16));
      const base = [...filters, ...mixed].map((raw) => ({
        raw, bytes: deflateSync(raw, { level: 4, memLevel: 8 }).length,
      })).sort((a, b) => a.bytes - b.bytes).slice(0, 5).map((x) => x.raw);
      mixed.push(mixRows(base, pitch, height, 9, 4));
      mixed.push(planRows([filters[0], filters[2], filters[4], filters[8], mixed[0]], pitch, height));
      if (form.bpp > 1) mixed.push(chooseRowPath(filters, pitch, height));
    }
    if (form.bpp >= 3) {
      richForm = form;
      richFilters = [filters[0], filters[1], filters[2], filters[4], mixed[0], mixed[1]];
    }
    filters.push(...mixed);
    const seen = [];
    for (const raw of filters) {
      if (seen.some((prior) => prior.equals(raw))) continue;
      seen.push(raw);
      const stream = deflateSync(raw, { level: form.bpp === 1 ? 6 : 5, memLevel: 8 });
      const candidate = { form, raw, stream, extra };
      if (form.type === 3 && raw === filters[0] &&
          (!unfilteredPalette || stream.length + extra < unfilteredPalette.stream.length + unfilteredPalette.extra)) {
        unfilteredPalette = candidate;
      }
      screened.push(candidate);
      screened.sort((a, b) => a.stream.length + a.extra - b.stream.length - b.extra);
      if (screened.length > 5) screened.pop();
    }
  }
  const direct = screened.find((s) => !s.nativeOnly && (s.form.type === 0 || s.form.type === 2) && !s.form.transparency);
  if (direct) {
    const form = { type: direct.form.type === 0 ? 4 : 6, bpp: direct.form.bpp + 1 };
    const raw = withOpaqueAlpha(direct.raw, width, height, direct.form.bpp);
    const stream = deflateSync(raw, { level: 6, memLevel: 8 });
    screened.push({ form, raw, stream, extra: 0 });
    screened.sort((a, b) => a.stream.length + a.extra - b.stream.length - b.extra);
    screened.pop();
  }
  let winner = screened[0];
  for (const [index, candidate] of screened.slice(0, 3).entries()) {
    if (candidate.nativeOnly || candidate.stream.length * 6 >= candidate.raw.length) continue;
    const stream = deflateSync(candidate.raw, { level: candidate.form.bpp === 1 ? 9 : index === 0 ? 8 : 7, memLevel: 9 });
    if (stream.length < candidate.stream.length) candidate.stream = stream;
    if (candidate.stream.length + candidate.extra < winner.stream.length + winner.extra) winner = candidate;
  }
  screened.sort((a, b) => a.stream.length + a.extra - b.stream.length - b.extra);
  const zlibSize = winner.stream.length + winner.extra;
  const eligible = screened
    .filter((candidate) => !candidate.nativeOnly && candidate.stream.length * 6 < candidate.raw.length &&
      candidate.stream.length + candidate.extra <= zlibSize * 1.055)
    .slice(0, 3);
  const finalists = eligible.length < 2 ? eligible : eligible
    .map((candidate) => ({
      candidate, estimate: candidate.stream.length * (0.65 + 0.35 * sampleRatio(candidate, width, height)) + candidate.extra,
    }))
    .sort((a, b) => a.estimate - b.estimate).slice(0, 1).map(({ candidate }) => candidate);
  if (unfilteredPalette && unfilteredPalette.stream.length * 6 < unfilteredPalette.raw.length &&
      winner.form.type === 3 && !finalists.includes(unfilteredPalette)) {
    finalists.push(unfilteredPalette);
  }
  for (const [index, candidate] of finalists.entries()) {
    const pitch = width * candidate.form.bpp + 1;
    let { raw } = candidate;
    const bytes = candidate.stream.length;
    const expensive = bytes * 5 >= width * height;
    const complex = candidate.form === richForm && bytes * 42 >= raw.length;
    if (complex && !expensive) {
      const mixed = mixDeflateBands([raw, ...richFilters.filter((filter) => filter !== raw)], pitch, candidate.form.bpp, 64);
      if (!mixed.equals(raw)) {
        const stream = deflateSync(mixed, { level: 8, memLevel: 9 });
        if (stream.length < candidate.stream.length) raw = mixed;
      }
    }
    const dense = complex && bytes * 20 >= raw.length && bytes * 9 <= raw.length;
    const rounds = index === 0 && !expensive ? (dense ? 4 : candidate.form.bpp === 1 ? 3 : 2) : 1;
    const optimized = optimizeDeflate(raw, pitch, rounds, candidate.form.bpp, index === 0);
    if (optimized.length < candidate.stream.length) candidate.stream = optimized;
    if (candidate.stream.length + candidate.extra < winner.stream.length + winner.extra) winner = candidate;
  }
  return writePng(width, height, winner.form, winner.stream);
}

const input = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const output = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const budget = { fullColorBytes: 13_000_000, highEntropyInputs: 1, sparseBytes: 4_000_000 };
for (const id of readdirSync(input).sort()) {
  const image = readScreenshot(readFileSync(join(input, id, 'image.png')));
  mkdirSync(join(output, id), { recursive: true });
  writeFileSync(join(output, id, 'image.png'), squeeze(image, budget));
}
