import { crc32, deflateRawSync, deflateSync } from 'node:zlib';
import { optimizeDeflate } from './deflate.mjs';

const pngSignature = Buffer.from([137, 80, 78, 71, 13, 10, 26, 10]);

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

function* paletteForms(rgba, width) {
  const pixels = new Uint32Array(rgba.buffer, rgba.byteOffset, rgba.length / 4);
  const counts = new Map();
  let opaque = true;
  for (let p = 0, i = 0; i < rgba.length; p++, i += 4) {
    const r = rgba[i];
    const g = rgba[i + 1];
    const b = rgba[i + 2];
    const a = rgba[i + 3];
    if (a !== 255) opaque = false;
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
    for (let row = 0; row < indices.length; row += width) {
      for (let p = row; p < row + width; p++) {
        const a = indices[p];
        const left = p === row ? a : indices[p - 1];
        const above = row ? indices[p - width] : a;
        if (a !== left) {
          adjacency[a * n + left]++;
          adjacency[left * n + a]++;
        }
        if (a !== above) {
          adjacency[a * n + above]++;
          adjacency[above * n + a]++;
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
}

function paeth(a, b, c) {
  const pa = Math.abs(b - c);
  const pb = Math.abs(a - c);
  const pc = Math.abs(a + b - c - c);
  return pa <= pb && pa <= pc ? a : pb <= pc ? b : c;
}

function rowFilters({ bpp, data }, width, height) {
  const stride = width * bpp;
  const pitch = stride + 1;
  const filters = Array.from({ length: 5 }, () => Buffer.allocUnsafe(pitch * height));
  const adaptive = Array.from({ length: 4 }, () => Buffer.allocUnsafe(pitch * height));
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

function probeSize(data, pitch, height) {
  const span = 12 * pitch;
  let bytes = 0;
  for (let k = 1; k <= 3; k++) {
    const at = Math.floor((height - 12) * k / 4) * pitch;
    bytes += deflateRawSync(data.subarray(at, at + span), { level: 2 }).length;
  }
  return bytes;
}

export function squeezePalette(width, height, rgba, useWasm = true) {
  const screened = [];
  let unfilteredPalette;
  let cheapWork = 4_000_000;
  for (const form of paletteForms(rgba, width)) {
    const extra = (form.palette ? form.palette.length + 12 : 0) +
      (form.transparency ? form.transparency.length + 12 : 0);
    const highEntropy = probeSize(form.data, width * form.bpp, height) * 2 > 36 * width * form.bpp;
    const filters = rowFilters(form, width, height);
    const pitch = width * form.bpp + 1;
    const probes = highEntropy && filters.map((raw) => ({ raw, bytes: probeSize(raw, pitch, height) }))
      .sort((a, b) => a.bytes - b.bytes);
    if (probes && probes[0].bytes * 4 >= 36 * pitch) {
      const trials = probes.slice(0, 2).map(({ raw }) => raw);
      for (const raw of trials) {
        const stream = deflateSync(raw, { level: 4, memLevel: 8 });
        const nativeOnly = stream.length * 56 >= raw.length || raw.length > cheapWork;
        screened.push({ form, raw, stream, extra, nativeOnly });
      }
      screened.sort((a, b) => a.stream.length + a.extra - b.stream.length - b.extra);
      if (screened.length > 5) screened.length = 5;
      if (screened.some((candidate) => candidate.form === form && !candidate.nativeOnly)) {
        cheapWork -= form.data.length;
      }
      continue;
    }
    filters.splice(0, filters.length, filters[0], filters[4], filters[6], filters[7], filters[8]);
    const seen = [];
    for (const raw of filters) {
      if (seen.some((prior) => prior.equals(raw))) continue;
      seen.push(raw);
      const stream = deflateSync(raw, { level: 6, memLevel: 8 });
      const candidate = { form, raw, stream, extra };
      if (raw === filters[0] &&
          (!unfilteredPalette || stream.length + extra < unfilteredPalette.stream.length + unfilteredPalette.extra)) {
        unfilteredPalette = candidate;
      }
      screened.push(candidate);
      screened.sort((a, b) => a.stream.length + a.extra - b.stream.length - b.extra);
      if (screened.length > 5) screened.pop();
    }
  }
  let winner = screened[0];
  for (const candidate of screened.slice(0, 3)) {
    if (candidate.nativeOnly || candidate.stream.length * 6 >= candidate.raw.length) continue;
    const stream = deflateSync(candidate.raw, { level: 9, memLevel: 9 });
    if (stream.length < candidate.stream.length) candidate.stream = stream;
    if (candidate.stream.length + candidate.extra < winner.stream.length + winner.extra) winner = candidate;
  }
  screened.sort((a, b) => a.stream.length + a.extra - b.stream.length - b.extra);
  const zlibSize = winner.stream.length + winner.extra;
  const eligible = screened
    .filter((candidate) => !candidate.nativeOnly && candidate.stream.length * 6 < candidate.raw.length &&
      candidate.stream.length + candidate.extra <= zlibSize * 1.055)
    .slice(0, 3);
  const finalists = eligible.slice(0, 1);
  if (unfilteredPalette && unfilteredPalette.stream.length * 6 < unfilteredPalette.raw.length &&
      unfilteredPalette.stream.length + unfilteredPalette.extra <= zlibSize * 1.15 &&
      !finalists.includes(unfilteredPalette)) {
    finalists.push(unfilteredPalette);
  }
  for (const [index, candidate] of finalists.entries()) {
    const pitch = width * candidate.form.bpp + 1;
    const { raw } = candidate;
    const bytes = candidate.stream.length;
    const expensive = bytes * 5 >= width * height;
    const rounds = expensive ? 1 : index === 0 ? 6 : 3;
    const optimized = optimizeDeflate(raw, pitch, rounds, candidate.form.bpp, index === 0, useWasm);
    if (optimized.length < candidate.stream.length) candidate.stream = optimized;
    if (candidate.stream.length + candidate.extra < winner.stream.length + winner.extra) winner = candidate;
  }
  return writePng(width, height, winner.form, winner.stream);
}
