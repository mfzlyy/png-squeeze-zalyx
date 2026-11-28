import {
  type Code, add, and, assemble, br, eq, fn, ge, gt, i32, iff, le, load8,
  load16, load32, lt, max, min, mul, or, select, seq, shl, shr, store32, sub, whileDo,
} from './wasm-code.ts';
import { aligned, reserve, workspace } from './wasm-memory.ts';

const C = i32, zero = C(0), one = C(1), two = C(2), three = C(3);
const pageSize = 1 << 20;
const ix = (base: Code, idx: Code, shift = 2) => add(base, shl(idx, C(shift)));
const clz = (value: Code): Code => [...value, 0x67];

const parseBlock = fn('parseBlock', {
  start: 'i32', end: 'i32', channels: 'i32', data: 'i32', offsets: 'i32', matches: 'i32', runs: 'i32',
  cost: 'i32', chosen: 'i32', minima: 'i32', nr: 'i32', repeatLengths: 'i32', repeatDistances: 'i32',
  n: 'i32', distanceCodes: 'i32', lengthCodes: 'i32', lengthBase: 'i32', lengthEnd: 'i32',
  lit: 'i32', len: 'i32', dist: 'i32',
}, null, {
  p: 'i32', best: 'i32', bestLength: 'i32', distance: 'i32', remaining: 'i32',
  covered: 'i32', cheapest: 'i32', stop: 'i32', first: 'i32', at: 'i32', match: 'i32',
  high: 'i32', candidate: 'i32', d: 'i32', next: 'i32', c: 'i32', low: 'i32',
  code: 'i32', endCode: 'i32', left: 'i32', span: 'i32', lg: 'i32', section: 'i32',
  right: 'i32', a: 'i32', b: 'i32', length: 'i32', repeat: 'i32',
  byte: 'i32',
}, (g, s) => {
  const p = g('p'), cost = (x: Code) => load32(ix(g('cost'), x));
  const offsets = (x: Code) => load32(ix(g('offsets'), x));
  const packed = (x: Code) => load32(ix(g('matches'), x));
  const run = (x: Code) => load16(ix(g('runs'), x, 1));
  const slot = (x: Code) => and(x, C(511));
  const minima = (section: Code, x: Code) => ix(g('minima'), add(section, slot(x)));
  const cheaper = (a: Code, b: Code) => select(a, b, lt(cost(a), cost(b)));
  const tryCost = (length: Code) => iff(lt(g('c'), g('best')),
    seq(s('best', g('c')), s('bestLength', length), s('distance', g('candidate'))));
  const inc = (name: 'at' | 'code') => s(name, add(g(name), one));
  function minTree(level: number): Code {
    const half = 1 << level;
    return iff(ge(g('remaining'), C(2 * half - 1)), seq(
      s('b', load32(minima(C((level - 1) * 512), add(p, C(half))))),
      s('a', cheaper(g('a'), g('b'))),
      store32(minima(C(level * 512), p), g('a')),
      level < 4 ? minTree(level + 1) : [],
    ));
  }
  return seq(
    store32(ix(g('cost'), g('end')), zero),
    s('p', sub(g('end'), one)),
    whileDo(ge(p, g('start')),
      s('byte', load8(add(g('data'), p))),
      s('best', add(cost(add(p, one)), load8(add(g('lit'), g('byte'))))),
      s('bestLength', one), s('distance', zero), s('remaining', sub(g('end'), p)),
      s('covered', two), s('cheapest', C(0x7fffffff)),
      s('first', offsets(p)), s('stop', offsets(add(p, one))), s('at', sub(zero, g('nr'))),
      whileDo(lt(g('at'), sub(g('stop'), g('first'))),
        iff(lt(g('at'), zero), seq(
          s('repeat', add(g('at'), g('nr'))),
          s('length', load16(ix(g('repeatLengths'), add(mul(g('repeat'), g('n')), p), 1))),
          iff(lt(g('length'), three), seq(inc('at'), br(2))),
          s('match', or(shl(g('length'), C(16)), load16(ix(g('repeatDistances'), g('repeat'), 1)))),
        ), s('match', packed(add(g('at'), g('first'))))),
        s('high', min(shr(g('match'), C(16)), g('remaining'))),
        s('candidate', and(g('match'), C(65535))),
        s('d', load8(add(g('dist'), load8(add(g('distanceCodes'), g('candidate')))))),
        iff(and(le(g('candidate'), g('channels')), and(eq(g('high'), C(258)), ge(g('remaining'), C(516)))), seq(
          s('next', offsets(add(p, C(258)))),
          iff(eq(g('candidate'), one), s('repeat', and(eq(run(add(p, C(258))), C(258)), eq(run(p), C(258)))),
            s('repeat', and(lt(g('next'), offsets(add(p, C(259)))), eq(packed(g('next')), g('match'))))),
          iff(g('repeat'), seq(
            s('c', add(cost(add(p, C(258))), add(load8(g('len'), 28), g('d')))),
            tryCost(C(258)), br(3),
          )),
        )),
        s('low', select(add(g('covered'), one), three, ge(g('d'), g('cheapest')))),
        iff(le(g('low'), g('high')), seq(
          iff(le(g('d'), g('cheapest')), seq(s('covered', g('high')), s('cheapest', g('d')))),
          s('code', load8(add(g('lengthCodes'), g('low')))),
          s('endCode', load8(add(g('lengthCodes'), g('high')))),
          whileDo(le(g('code'), g('endCode')),
            s('length', max(g('low'), load16(ix(g('lengthBase'), g('code'), 1)))),
            s('span', sub(min(load16(ix(g('lengthEnd'), g('code'), 1)), add(g('high'), one)), g('length'))),
            s('left', add(p, g('length'))), s('next', g('left')),
            iff(gt(g('span'), one), seq(
              s('lg', sub(C(31), clz(g('span')))),
              s('section', shl(sub(g('lg'), one), C(9))),
              s('right', sub(add(g('left'), g('span')), shl(one, g('lg')))),
              s('a', load32(minima(g('section'), g('left')))),
              s('b', load32(minima(g('section'), g('right')))),
              s('next', cheaper(g('a'), g('b'))),
            )),
            s('c', add(cost(g('next')), add(load8(add(g('len'), g('code'))), g('d')))),
            tryCost(sub(g('next'), p)), inc('code'),
          ),
        )),
        inc('at'),
      ),
      store32(ix(g('cost'), p), g('best')),
      store32(ix(g('chosen'), p), select(g('byte'), or(shl(g('bestLength'), C(16)), g('distance')), eq(g('bestLength'), one))),
      s('a', cheaper(p, add(p, one))),
      store32(minima(zero, p), g('a')),
      minTree(1),
      s('p', sub(p, one)),
    ),
  );
});

type PaletteMatches = { offsets: Uint32Array; pages: Uint32Array[]; run: Uint16Array };
type Repeat = { lengths: Uint16Array; distance: number };
type PaletteCodes = { distanceCode: Uint8Array; lengthCode: Uint8Array; lengthBase: number[]; lengthEnd: Uint16Array };
let run: ((...args: number[]) => void) | undefined;

/** Holds views until another matcher or parser takes the shared workspace. */
export function paletteParser(data: Uint8Array, M: PaletteMatches, repeats: Repeat[] | null, codes: PaletteCodes) {
  if (!run) {
    const mod = new WebAssembly.Module(assemble([parseBlock]));
    const { exports } = new WebAssembly.Instance(mod, { env: { memory: workspace.memory } });
    run = exports.parseBlock as NonNullable<typeof run>;
  }
  const parse = run, n = data.length, count = M.offsets[n], nr = repeats?.length ?? 0;
  const distanceCodes = 0, lengthCodes = aligned(codes.distanceCode.length);
  const lengthBase = aligned(lengthCodes + codes.lengthCode.length), lengthEnd = lengthBase + 64;
  const lit = lengthEnd + 64, len = lit + 288, dist = len + 32, minima = dist + 32;
  const dataAt = minima + 5 * 512 * 4;
  const offsets = aligned(dataAt + n);
  const matches = offsets + 4 * (n + 1);
  const runs = matches + 4 * count;
  const cost = aligned(runs + 2 * n), chosen = cost + 4 * (n + 1);
  const repeatLengths = chosen + 4 * n, repeatDistances = repeatLengths + nr * 2 * n;
  const buffer = reserve(repeatDistances + nr * 2);
  if (workspace.owner !== M) {
    new Uint8Array(buffer, distanceCodes, codes.distanceCode.length).set(codes.distanceCode);
    new Uint8Array(buffer, lengthCodes, codes.lengthCode.length).set(codes.lengthCode);
    new Uint16Array(buffer, lengthBase, codes.lengthBase.length).set(codes.lengthBase);
    new Uint16Array(buffer, lengthEnd, codes.lengthEnd.length).set(codes.lengthEnd);
    new Uint8Array(buffer, dataAt, n).set(data);
    new Uint32Array(buffer, offsets, n + 1).set(M.offsets.subarray(0, n + 1));
    const words = new Uint32Array(buffer, matches, count);
    for (let at = 0; at < count; at += pageSize) words.set(M.pages[at / pageSize].subarray(0, count - at), at);
    new Uint16Array(buffer, runs, n).set(M.run.subarray(0, n));
    workspace.owner = M;
  }
  for (let r = 0; r < nr; r++) {
    new Uint16Array(buffer, repeatLengths + r * n * 2, n).set(repeats![r].lengths.subarray(0, n));
    new Uint16Array(buffer, repeatDistances + 2 * r, 1)[0] = repeats![r].distance;
  }
  const tokens = new Uint32Array(buffer, chosen, n);
  return (start: number, end: number, channels: number, literal: Uint8Array, length: Uint8Array, distance: Uint8Array) => {
    new Uint8Array(buffer, lit, literal.length).set(literal);
    new Uint8Array(buffer, len, length.length).set(length);
    new Uint8Array(buffer, dist, distance.length).set(distance);
    parse(start, end, channels, dataAt, offsets, matches, runs, cost, chosen, minima, nr, repeatLengths,
      repeatDistances, n, distanceCodes, lengthCodes, lengthBase, lengthEnd, lit, len, dist);
    return tokens;
  };
}
