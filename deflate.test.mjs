import assert from 'node:assert/strict';
import { test } from 'node:test';
import { deflateSync, inflateSync } from 'node:zlib';
import * as deflate from './deflate.mjs';
import { deflateOptimal, findMatchesBT } from './src/deflate.ts';
import { filtered } from './src/filters.ts';
import { ihdr, pngFile, readPng } from './src/png.ts';
import { squeezePalette } from './palette.ts';

const { optimizeDeflate } = deflate;

test('binary-tree optimal encoding preserves runs and mixed literals deterministically', () => {
  const motifs = Buffer.from('a'.repeat(413) + 'bcdef'.repeat(47));
  const raw = Buffer.concat([motifs, noise(2000), motifs, noise(2000)]);
  const options = { depth: 128, nice: 258, passes: 4, blockPasses: 2, maxBlocks: 16, reps: 4 };
  const compress = () => deflateOptimal(raw, options, findMatchesBT(raw, options.depth, options.nice));
  const stream = compress();
  assert.deepEqual(inflateSync(stream), raw);
  assert.deepEqual(compress(), stream);
});

test('binary-tree working buffers preserve the full match window and can be reused across sizes', () => {
  const raw = noise(100000);
  raw.copyWithin(65536, 32768, 33026);
  const options = { depth: 128, nice: 258, passes: 4, blockPasses: 2, maxBlocks: 16, reps: 4 };
  const compress = (data) => {
    const matches = findMatchesBT(data, options.depth, options.nice);
    return deflateOptimal(data, options, matches);
  };
  const matches = findMatchesBT(raw, options.depth, options.nice);
  const lastWindowStart = 65536;
  assert.ok(matches.mDist.subarray(matches.mStart[lastWindowStart], matches.mStart[lastWindowStart + 1]).includes(32768));
  const stream = compress(raw);
  assert.deepEqual(inflateSync(stream), raw);
  const small = raw.subarray(27, 435);
  assert.deepEqual(inflateSync(compress(small)), Buffer.from(small));
  assert.deepEqual(compress(raw), stream);
  const workspace = { start: new Int32Array(0), len: new Uint16Array(0), dist: new Uint16Array(0) };
  for (const data of [raw, small, raw]) {
    const cached = findMatchesBT(data, options.depth, options.nice, workspace);
    assert.deepEqual(deflateOptimal(data, options, cached), compress(data));
  }
});

test('filter screening overwrites scratch left by the previous candidate', () => {
  const form = { bpp: 1, colourType: 0, samples: noise(384) };
  const scratch = new Uint8Array(512).fill(255);
  for (const choice of [0, 'minsum', 'entropy', 'brute']) {
    const clean = filtered(form, 32, 12, choice, new Uint8Array(512));
    const reused = filtered(form, 32, 12, choice, scratch);
    assert.deepEqual(reused, clean);
    assert.equal(scratch[396], 255);
  }
});

test('band filtering preserves RGB samples across bands and a partial final band', () => {
  const width = 96, height = 37, size = height * (3 * width + 1);
  const palette = noise(3 * width);
  const samples = Uint8Array.from({ length: width * height * 3 }, (_, i) =>
    i < 16 * width * 3 ? palette[i % palette.length] : (i % (width * 3)) >>> 2);
  const form = { bpp: 3, colourType: 2, samples };
  const scratch = new Uint8Array(size + 1).fill(255);
  const raw = filtered(form, width, height, 'band', scratch);
  const chunks = [['IHDR', ihdr(width, height, 2)], ['IDAT', deflateSync(raw)], ['IEND', new Uint8Array(0)]];
  const expected = Uint8Array.from({ length: width * height * 4 }, (_, i) =>
    i % 4 === 3 ? 255 : samples[i - (i >>> 2)]);
  assert.deepEqual(readPng(pngFile(chunks)).rgba, expected);
  assert.deepEqual(raw, filtered(form, width, height, 'band', new Uint8Array(size)));
  assert.equal(scratch[size], 255);
});

test('palette ordering preserves RGB values of fully transparent pixels', () => {
  const width = 48;
  const height = 32;
  const rgba = Uint8Array.from({ length: width * height * 4 }, (_, i) => {
    const color = ((i >> 4) + (i >> 8)) % 19;
    return [color * 13, 37, 255 - color, color < 10 ? 0 : 255][i % 4];
  });
  const png = squeezePalette(width, height, rgba);
  assert.deepEqual(readPng(png), { width, height, rgba });
  assert.deepEqual(squeezePalette(width, height, rgba), png);
});

test('optimal Deflate round-trips across blocks with distinct repeated distances', () => {
  const motifs = [noise(191), noise(427), noise(59)];
  const raw = Buffer.concat(motifs.flatMap((motif, i) =>
    Array.from({ length: 120 }, (_, j) => Buffer.concat([motif, Buffer.from([i, j])]))));
  const options = { depth: 128, nice: 258, passes: 6, blockPasses: 3, maxBlocks: 26, reps: 4 };
  const compress = () => deflateOptimal(raw, options, findMatchesBT(raw, options.depth, options.nice));
  const stream = compress();
  assert.deepEqual(inflateSync(stream), raw);
  assert.deepEqual(compress(), stream);
});

function noise(length) {
  const bytes = Buffer.alloc(length);
  let state = 12345;
  for (let i = 0; i < length; i++) {
    state ^= state << 13;
    state ^= state >>> 17;
    state ^= state << 5;
    bytes[i] = state;
  }
  return bytes;
}

test('encodes literals, short matches, and overlapping runs losslessly', () => {
  for (const raw of [Buffer.from([255]), Buffer.from('abcxyzabc'), Buffer.alloc(8000, 251)]) {
    assert.deepEqual(inflateSync(optimizeDeflate(raw, 91)), raw);
  }
});

test('preserves matches across block boundaries and window rollover', () => {
  const header = noise(32768);
  const tail = Buffer.from('filter rows '.repeat(4000));
  const raw = Buffer.concat([header, header, tail, header.subarray(0, 1024), tail]);
  const compressed = optimizeDeflate(raw, 1024);
  assert.deepEqual(inflateSync(compressed), raw);
  assert.deepEqual(optimizeDeflate(raw, 1024), compressed);
});

test('preserves multichannel periods interrupted by row boundaries', () => {
  const pitch = 769;
  const raw = Buffer.alloc(pitch * 96);
  for (let row = 0; row < 96; row++) {
    const start = row * pitch;
    raw[start] = row % 5;
    for (let p = start + 1; p < start + pitch; p += 3) {
      raw[p] = (p - start) % 37 === 0 ? row : 22;
      raw[p + 1] = 47;
      raw[p + 2] = 115;
    }
  }
  const compressed = optimizeDeflate(raw, pitch, 3, 3);
  assert.deepEqual(inflateSync(compressed), raw);
  assert.deepEqual(optimizeDeflate(raw, pitch, 3, 3), compressed);
});

test('additional refinement retains smaller streams found in earlier passes', () => {
  const pitch = 257;
  const raw = Buffer.alloc(pitch * 90);
  let state = 2;
  for (let i = 0; i < raw.length; i++) {
    state ^= state << 13;
    state ^= state >>> 17;
    state ^= state << 5;
    const v = state >>> 0;
    raw[i] = v % 16 < 3 ? (raw[i - pitch] ?? 0)
      : v % 16 < 12 ? (raw[i - 7] ?? 0) : v % (7 + Math.floor(i / pitch) % 27);
  }
  const three = optimizeDeflate(raw, pitch, 3, 1, true);
  const four = optimizeDeflate(raw, pitch, 4, 1, true);
  assert.deepEqual(inflateSync(four), raw);
  assert.ok(four.length <= three.length, `four passes: ${four.length}; three passes: ${three.length}`);
});

test('band comparison can prefer different filter candidates in different regions', () => {
  const pitch = 65;
  const band = 12;
  const flat = Buffer.alloc(pitch * band, 17);
  const uneven = noise(flat.length);
  const first = Buffer.concat([flat, uneven]);
  const second = Buffer.concat([uneven, flat]);
  assert.equal(typeof deflate.mixDeflateBands, 'function');
  assert.deepEqual(deflate.mixDeflateBands([first, second], pitch, 1, band), Buffer.concat([flat, flat]));
});

test('refines Huffman block boundaries when symbol distributions change off the split grid', () => {
  const raw = Buffer.alloc(12419);
  let state = 2;
  for (let i = 0; i < raw.length; i++) {
    state ^= state << 13;
    state ^= state >>> 17;
    state ^= state << 5;
    raw[i] = (state >>> 0) % 27 + Math.floor(i / 2389) * 38;
  }
  const result = optimizeDeflate(raw, 0, 2);
  assert.deepEqual(inflateSync(result), raw);
  assert.ok(result.length <= 7823, `compressed to ${result.length} bytes`);
});

test('preserves literal-heavy streams when coarsening the block split search', () => {
  const bytes = noise(140_000);
  bytes.fill(0, 61_000, 61_700);
  const result = optimizeDeflate(bytes, 0, 1);
  assert.deepEqual(inflateSync(result), bytes);
  assert.deepEqual(optimizeDeflate(bytes, 0, 1), result);
});
