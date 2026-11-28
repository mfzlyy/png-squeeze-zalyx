// Squeezes each screenshot into a small lossless PNG: reads /input/<id>/image.png, writes /output/<id>/image.png.
// Every choice is made by the work it costs, never by the clock, so two runs write the same bytes.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { constants, deflateSync, inflateSync } from 'node:zlib';
import { readPng, pngFile, ihdr } from './src/png.ts';
import { analyse, formsOf, type Form } from './src/forms.ts';
import { filtered, type Choice } from './src/filters.ts';
import { deflateOptimal, findMatchesBT } from './src/deflate.ts';
import { squeezePalette } from './palette.ts';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const VERBOSE = process.env.SQUEEZE_VERBOSE === '1';

function chunkCost(f: Form): number {
  return (f.plte ? 12 + f.plte.length : 0) + (f.trns ? 12 + f.trns.length : 0);
}

/** The zlib level candidates are screened at: it ranks them, the optimal deflate writes the winner. */
const SCREEN_LEVEL = 6;

function zlibOf(data: Uint8Array, level: number, strategy = constants.Z_DEFAULT_STRATEGY): Uint8Array {
  const z = deflateSync(data, { level, memLevel: 9, strategy });
  return new Uint8Array(z.buffer, z.byteOffset, z.length);
}

type Cand = { form: Form; choice: Choice; data: Uint8Array; z: Uint8Array; bytes: number; slot: number };

const filterBuffers = [new Uint8Array(0), new Uint8Array(0)];
const matchWorkspace = { start: new Int32Array(0), len: new Uint16Array(0), dist: new Uint16Array(0) };

/** Whether a zlib stream inflates back to exactly `data`: every stream written is checked before it is used. */
function roundTrips(z: Uint8Array, data: Uint8Array): boolean {
  try {
    const back = inflateSync(z);
    return back.length === data.length && Buffer.compare(back, Buffer.from(data.buffer, data.byteOffset, data.length)) === 0;
  } catch {
    return false;
  }
}

function squeeze(rgba: Uint8Array, width: number, height: number): Uint8Array {
  const { colours, grey } = analyse(rgba);
  if (colours !== null && !grey) return squeezePalette(width, height, rgba);
  let best: Cand | undefined;
  for (const form of formsOf(rgba, width)) {
    if (form.colourType === 3 && colours && colours.length > 64) continue;
    const choices: Choice[] = form.colourType === 3 && form.name !== 'pal-count'
      ? [0, 2, 'minsum']
      : form.colourType === 3 ? [0] : form.bpp >= 3
        ? [0, 'minsum', 'band', 'entropy'] : [0, 'minsum', 'entropy', 'brute'];
    for (const choice of choices) {
      if (choice === 'band' && best && best.bytes * 24 > best.data.length) continue;
      if (choice === 'entropy' && best?.choice === 'band') continue;
      const slot = best?.slot === 0 ? 1 : 0;
      const size = height * (width * form.bpp + 1);
      if (filterBuffers[slot].length < size) filterBuffers[slot] = new Uint8Array(size);
      const data = filtered(form, width, height, choice, filterBuffers[slot]);
      const z = zlibOf(data, SCREEN_LEVEL);
      const bytes = z.length + chunkCost(form);
      if (VERBOSE) console.error(`  ${form.name} ${choice}: ${bytes}`);
      if (!best || bytes < best.bytes) best = { form, choice, data, z, bytes, slot };
    }
  }
  const b = best!;
  const dense = b.bytes * 10 > b.data.length;
  const passes = dense ? 1 : b.choice === 'band' ? 3 : 2;
  const options = { depth: dense ? 24 : 64, nice: 258, passes,
    blockPasses: dense ? 0 : 1, maxBlocks: dense ? 12 : 20, reps: dense ? 1 : 4 };
  const z = deflateOptimal(b.data, options, findMatchesBT(b.data, options.depth, options.nice, matchWorkspace));
  if (VERBOSE) console.error(`  opt ${b.form.name} ${b.choice}: ${z.length + chunkCost(b.form)}`);
  if (z.length < b.z.length && roundTrips(z, b.data)) b.z = z;
  const chunks: Array<[string, Uint8Array]> = [['IHDR', ihdr(width, height, b.form.colourType)]];
  if (b.form.plte) chunks.push(['PLTE', b.form.plte]);
  if (b.form.trns) chunks.push(['tRNS', b.form.trns]);
  chunks.push(['IDAT', b.z], ['IEND', new Uint8Array(0)]);
  if (VERBOSE) console.error(` => ${b.form.name} ${b.choice} ${b.z.length}`);
  return pngFile(chunks);
}

for (const id of readdirSync(I).sort()) {
  const { width, height, rgba } = readPng(readFileSync(join(I, id, 'image.png')));
  if (VERBOSE) console.error(id);
  const png = squeeze(rgba, width, height);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'image.png'), png);
}
