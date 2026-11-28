import assert from 'node:assert/strict';
import { test } from 'node:test';
import { inflateSync } from 'node:zlib';
import { optimizeDeflate } from './deflate.mjs';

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
