// Squeezes each screenshot into a small lossless PNG: reads /input/<id>/image.png, writes /output/<id>/image.png.
// Every choice is made by the work it costs, never by the clock, so two runs write the same bytes.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { constants, deflateSync, inflateSync } from 'node:zlib';
import { readPng, pngFile, ihdr } from './src/png.ts';
import { analyse, formsOf, type Form } from './src/forms.ts';
import { filtered, mixBands, refineFilterBoundaries, type Choice } from './src/filters.ts';
import { deflateOptimal, findMatchesBT, type Options } from './src/deflate.ts';
import { findMatchesWasm } from './src/wasm-matches.ts';
import { squeezePalette } from './palette.ts';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const VERBOSE = process.env.SQUEEZE_VERBOSE === '1';
const WASM = process.env.SQUEEZE_JS !== '1';

function chunkCost(f: Form): number {
  return (f.plte ? 12 + f.plte.length : 0) + (f.trns ? 12 + f.trns.length : 0);
}

/** The zlib level candidates are screened at: it ranks them, the optimal deflate writes the winner. */
const SCREEN_LEVEL = 6;

function zlibOf(data: Uint8Array, level: number, strategy = constants.Z_DEFAULT_STRATEGY): Uint8Array {
  const z = deflateSync(data, { level, memLevel: 9, strategy });
  return new Uint8Array(z.buffer, z.byteOffset, z.length);
}

type Cand = { form: Form; choice: Choice | 'mixed'; data: Uint8Array; z: Uint8Array; bytes: number; slot: number; screenedAtNine?: boolean };

/** How many of zlib's best candidates, and how far behind its best, a light optimal deflate weighs. */
const FINALISTS = 2;
const filterBuffers = Array.from({ length: FINALISTS + 1 }, () => new Uint8Array(0));
const FINAL_SPREAD = 0.005;
const LIGHT: Options = { depth: 0, nice: 0, passes: 2, blockPasses: 0, maxBlocks: 8, reps: 2, wasm: WASM };
/** The winner's deflate. */
const DEFLATE: Options = { depth: 128, nice: 258, passes: 7, blockPasses: 4, maxBlocks: 26, reps: 4, wasm: WASM };
const match = (data: Uint8Array, depth: number, borrow = false) =>
  WASM ? findMatchesWasm(data, depth, borrow) : findMatchesBT(data, depth, DEFLATE.nice);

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
  if (colours !== null && !grey) return squeezePalette(width, height, rgba, WASM);
  const cands: Cand[] = [];
  for (const form of formsOf(rgba, width)) {
    if (form.colourType === 3 && colours && colours.length > 64) continue;
    const choices: Choice[] = form.colourType === 3 && form.name !== 'pal-count'
      ? [0, 2, 'minsum', 'brute']
      : form.colourType === 3 ? [0] : form.colourType === 2
        ? [0, 'minsum', 'band', 'entropy', 'brute', 'band8'] : form.colourType === 0
          ? [0, 'minsum', 'entropy', 'brute', 'band4', 'band8'] : [0, 'minsum', 'entropy', 'brute'];
    let bandTried = false;
    for (const choice of choices) {
      if (choice === 'band') {
        if (cands[0].bytes * 24 > cands[0].data.length) continue;
        bandTried = true;
      }
      if (choice === 'brute' && bandTried) continue;
      if (choice === 'band4' && (cands[0].form !== form || cands[0].bytes * 4 > cands[0].data.length)) continue;
      if (choice === 'band8' && (bandTried || cands[0].form !== form ||
          cands[0].bytes * 6 > cands[0].data.length)) continue;
      if (choice === 'entropy' && cands[0]?.choice === 'band' && cands[0].bytes < cands[1].bytes * 0.98) continue;
      const slot = filterBuffers.findIndex((_, i) => !cands.some((c) => c.slot === i));
      const size = height * (width * form.bpp + 1);
      if (filterBuffers[slot].length < size) filterBuffers[slot] = new Uint8Array(size);
      const data = filtered(form, width, height, choice, filterBuffers[slot]);
      const probe = data.subarray(0, (width * form.bpp + 1) * 64);
      const screen = choice === 0 && zlibOf(probe, 2).length * 8 > probe.length ? 3 :
        cands[0]?.bytes * 9 > size ? 5 : SCREEN_LEVEL;
      const z = zlibOf(data, screen);
      const bytes = z.length + chunkCost(form);
      if (VERBOSE) console.error(`  ${form.name} ${choice}: ${bytes}`);
      cands.push({ form, choice, data, z, bytes, slot });
      // only the finalists are ever used: keep the best few (a stable sort, so a tie keeps the earlier)
      cands.sort((x, y) => x.bytes - y.bytes);
      if (cands.length > FINALISTS) cands.length = FINALISTS;
    }
  }
  // the finalists: zlib's best and whatever it puts within FINAL_SPREAD of it, weighed by a light optimal deflate
  const dense = cands[0].bytes * 9 > cands[0].data.length;
  const finalists = cands.filter((c, i) => i === 0 || !dense && c.bytes <= cands[0].bytes * (1 + FINAL_SPREAD));
  let b = finalists[0];
  let M = null;
  if (finalists.length > 1 && finalists.every(c => c.form === b.form)) {
    let bestNine = Infinity;
    for (const c of finalists) {
      const z = zlibOf(c.data, 9);
      c.screenedAtNine = true;
      if (z.length < c.z.length) c.z = z;
      const bytes = z.length + chunkCost(c.form);
      if (bytes < bestNine) { bestNine = bytes; b = c; }
    }
  } else if (finalists.length > 1) {
    let bestLight = Infinity;
    for (const c of finalists) {
      const m = match(c.data, DEFLATE.depth);
      const z = deflateOptimal(c.data, LIGHT, m);
      const bytes = z.length + chunkCost(c.form);
      if (VERBOSE) console.error(`  light ${c.form.name} ${c.choice}: ${bytes}`);
      if (bytes < bestLight) { bestLight = bytes; b = c; M = m; }
    }
    M!.reps = undefined; // the winner's popular distances are chosen again at its own count
  }
  if ((b.form.colourType === 2 || b.form.colourType === 6) && b.bytes * 24 <= b.data.length) {
    const choices: Choice[] = b.form.colourType === 2 ? ['band8', 'band32'] : ['band'];
    const slots = filterBuffers.map((_, i) => i).filter((i) => i !== b.slot);
    let alt: Cand | undefined;
    const bandStreams = [b.data];
    for (const choice of choices) {
      const slot = slots.find((i) => i !== alt?.slot)!;
      if (filterBuffers[slot].length < b.data.length) filterBuffers[slot] = new Uint8Array(b.data.length);
      const data = filtered(b.form, width, height, choice, filterBuffers[slot]);
      bandStreams.push(data);
      const z = zlibOf(data, SCREEN_LEVEL);
      const bytes = z.length + chunkCost(b.form);
      if (VERBOSE) console.error(`  extra ${b.form.name} ${choice}: ${bytes}`);
      if (!alt || bytes < alt.bytes) alt = { form: b.form, choice, data, z, bytes, slot };
    }
    if (b.choice === 'band' && bandStreams.length > 2) {
      const data = mixBands(bandStreams, width * b.form.bpp + 1);
      const z = zlibOf(data, SCREEN_LEVEL);
      const bytes = z.length + chunkCost(b.form);
      if (VERBOSE) console.error(`  extra ${b.form.name} mixed: ${bytes}`);
      if (!alt || bytes < alt.bytes) alt = { form: b.form, choice: 'mixed', data, z, bytes, slot: -1 };
    }
    if (alt && alt.bytes * 100 <= b.bytes * 101) {
      const original = b.screenedAtNine ? b.z : zlibOf(b.data, 9);
      const alternate = zlibOf(alt.data, 9);
      b.screenedAtNine = alt.screenedAtNine = true;
      if (original.length < b.z.length) b.z = original;
      if (alternate.length < alt.z.length) alt.z = alternate;
      if (VERBOSE) console.error(`  extra comparison: ${b.z.length} / ${alt.z.length}`);
      if (alt.z.length < b.z.length) {
        b = alt;
        M = null;
      }
    }
  }
  if ((b.form.colourType === 2 || b.form.colourType === 6) &&
      (b.choice === 'band' || b.choice === 'band8' || b.choice === 'band32' || b.choice === 'mixed')) {
    const slot = filterBuffers.findIndex((_, i) => i !== b.slot);
    if (filterBuffers[slot].length < b.data.length) filterBuffers[slot] = new Uint8Array(b.data.length);
    const data = refineFilterBoundaries(b.form, width, height, b.data, filterBuffers[slot]);
    if (Buffer.compare(data, b.data) !== 0) {
      const z = zlibOf(data, 9);
      if (VERBOSE) console.error(`  boundary comparison: ${b.z.length} / ${z.length}`);
      if (z.length < b.z.length && (b.screenedAtNine || z.length < zlibOf(b.data, 9).length)) {
        b = { form: b.form, choice: b.choice, data, z, bytes: z.length + chunkCost(b.form), slot };
        M = null;
      }
    }
  }
  const extraDensePass = b.form.colourType === 0 || b.form.colourType === 2 && b.bytes * 8 <= b.data.length;
  const options = dense ? { ...DEFLATE, depth: 72, passes: extraDensePass ? 4 : 3, blockPasses: extraDensePass ? 3 : 2, reps: 2 } :
    b.form.colourType === 0 ? { ...DEFLATE, passes: 8, blockPasses: 5 } : DEFLATE;
  const z = deflateOptimal(b.data, options, M ?? match(b.data, options.depth, true));
  if (VERBOSE) console.error(`  opt ${b.form.name} ${b.choice}: ${z.length + chunkCost(b.form)}`);
  if (roundTrips(z, b.data)) {
    if (z.length < b.z.length) b.z = z;
  } else {
    // never reached on the practice set; a stream that would not decode exactly is replaced by zlib's
    const z9 = zlibOf(b.data, 9);
    if (z9.length < b.z.length) b.z = z9;
  }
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
