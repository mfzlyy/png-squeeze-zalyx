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
