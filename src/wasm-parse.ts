import {
  type Code, add, addF64x2, and, assemble, block, brIf, eq, equal128, f64, fadd, fle, flt, fn, ge, gt, i32, iff,
  load8, load16, load32, load64f, load128, le, lt, ltF64x2, mask64x2, min, or, select128, seq,
  shl, splatF64, store16, store32, store64f, store128, sub, br, whileDo,
} from './wasm-code.ts';
import { aligned, reserve, workspace } from './wasm-memory.ts';

const C = i32, zero = C(0), one = C(1), three = C(3), infinity = f64(Infinity);
const COST_MASK = 511, MAXLEN = 258, REP_LONG = 64, REP_SHORT = 12;
const at = (base: Code, pos: Code, shift: number) => add(base, shl(pos, C(shift)));
const repeatLocals = {
  d0: 'i32', d1: 'i32', d2: 'i32', d3: 'i32',
  e0: 'i32', e1: 'i32', e2: 'i32', e3: 'i32',
  c0: 'f64', c1: 'f64', c2: 'f64', c3: 'f64',
} as const;
const makeParse = (count: number) => fn(`parse${count}`, {
  a: 'i32', b: 'i32', nr: 'i32', data: 'i32', starts: 'i32', lens: 'i32', dists: 'i32',
  lit: 'i32', lenC: 'i32', distC: 'i32', distCodes: 'i32', reps: 'i32', repEnds: 'i32',
  cost: 'i32', cl: 'i32', cd: 'i32',
}, null, {
  n: 'i32', i: 'i32', pos: 'i32', r: 'i32', end: 'i32', L: 'i32',
  top: 'i32', bottom: 'i32', k: 'i32', k0: 'i32', d: 'i32', dist: 'i32', l: 'i32', ca: 'i32',
  c: 'f64', dc: 'f64', nc: 'f64', price: 'f64',
  pair: 'i32', mask: 'i32', base: 'v128', old: 'v128', next: 'v128', better: 'v128',
  ...repeatLocals,
}, (g, s) => {
  const i = g('i'), l = g('l'), k = g('k'), r = g('r'), end = g('end');
  const mem = (p: Code) => add(g('data'), p);
  const ca = (p: Code) => at(g('cost'), and(p, C(COST_MASK)), 3);
  const inc = (key: 'i' | 'l' | 'r' | 'end', by = one) => s(key, add(g(key), by));
  const dec = (key: 'k' | 'l') => s(key, sub(g(key), one));
  const distancePrice = (d: Code) => load64f(at(g('distC'), load8(add(g('distCodes'), d)), 3));
  const price = (d: Code) => fadd(g('c'), distancePrice(d));
  const update = (length: Code, distance?: Code) => {
    const target = add(i, length);
    return seq(
      s('ca', ca(target)),
      iff(flt(g('nc'), load64f(g('ca'))), seq(
        store64f(g('ca'), g('nc')),
        store16(at(g('cl'), target, 1), length),
        distance ? store16(at(g('cd'), target, 1), distance) : [],
      )),
    );
  };
  const match = (length: Code) => seq(
    s('nc', fadd(g('dc'), load64f(at(g('lenC'), length, 3)))),
    update(length, g('d')),
  );
  const pair = g('pair');
  const record = (lane: number, length: Code) => iff(and(g('mask'), C(1 << lane)), seq(
    store16(at(g('cl'), pair, 1), length, 2 * lane),
    store16(at(g('cd'), pair, 1), g('d'), 2 * lane),
  ));
  const position = g('pos');
  const repeat = (distance: Code, end: Code, setEnd: (value: Code) => Code, initialPrice: Code) => block(
    iff(le(end, position), seq(
      brIf(1, lt(position, distance)),
      brIf(1, gt(add(position, three), g('b'))),
      brIf(1, sub(load16(mem(position)), load16(mem(sub(position, distance))))),
      brIf(1, sub(load8(mem(add(position, C(2)))), load8(mem(add(sub(position, distance), C(2)))))),
      s('end', add(position, three)),
      whileDo(le(add(g('end'), C(16)), g('b')),
        iff(equal128(load128(mem(g('end'))), load128(mem(sub(g('end'), distance)))), inc('end', C(16)), br(2))),
      whileDo(lt(g('end'), g('b')),
        iff(eq(load8(mem(g('end'))), load8(mem(sub(g('end'), distance)))), inc('end'), br(2))),
      setEnd(g('end')),
    )),
    s('L', min(sub(end, position), C(MAXLEN))),
    iff(ge(g('L'), three), seq(
      s('d', distance), s('dc', fadd(g('c'), initialPrice)), match(g('L')),
      iff(lt(g('L'), C(REP_LONG)), seq(
        s('top', min(sub(g('L'), one), C(REP_SHORT))), s('l', three),
        whileDo(le(l, g('top')), match(l), inc('l')),
      )),
    )),
  );
  const slots = ([0, 1, 2, 3] as const).slice(0, Math.max(0, count));
  return seq(
    s('n', sub(g('b'), g('a'))),
    ...slots.map(j => seq(
      s(`d${j}`, load32(g('reps'), 4 * j)), s(`c${j}`, distancePrice(g(`d${j}`))),
    )),
    whileDo(le(i, C(COST_MASK)), store64f(at(g('cost'), i, 3), infinity), inc('i')),
    store64f(g('cost'), f64(0)),
    s('i', zero),
    whileDo(lt(i, g('n')),
      s('ca', ca(i)), s('c', load64f(g('ca'))), store64f(g('ca'), infinity),
      s('pos', add(g('a'), i)),
      s('nc', fadd(g('c'), load64f(at(g('lit'), load8(mem(g('pos'))), 3)))),
      update(one),
      ...(count < 0 ? [s('r', zero), whileDo(lt(r, g('nr')),
        s('d', load32(at(g('reps'), r, 2))),
        s('end', load32(at(g('repEnds'), r, 2))),
        repeat(g('d'), end, value => store32(at(g('repEnds'), r, 2), value), distancePrice(g('d'))),
        inc('r'),
      )] : slots.map(j => repeat(g(`d${j}`), g(`e${j}`), value => s(`e${j}`, value), g(`c${j}`)))),
      s('dc', infinity),
      s('k0', load32(at(g('starts'), g('pos'), 2))),
      s('k', sub(load32(at(g('starts'), g('pos'), 2), 4), one)),
      whileDo(ge(k, g('k0')),
        s('dist', load16(at(g('dists'), k, 1))),
        s('price', price(g('dist'))),
        iff(fle(g('price'), g('dc')), seq(s('dc', g('price')), s('d', g('dist')))),
        s('l', min(sub(g('n'), i), load16(at(g('lens'), k, 1)))),
        iff(eq(k, g('k0')), s('bottom', three),
          s('bottom', add(load16(at(g('lens'), sub(k, one), 1)), one))),
        s('base', splatF64(g('dc'))),
        whileDo(gt(l, g('bottom')),
          iff(eq(and(add(i, l), C(COST_MASK)), zero), seq(match(l), dec('l')), seq(
            s('pair', add(i, sub(l, one))), s('ca', ca(pair)),
            s('old', load128(g('ca'))),
            s('next', addF64x2(g('base'), load128(at(g('lenC'), sub(l, one), 3)))),
            s('better', ltF64x2(g('next'), g('old'))),
            s('mask', mask64x2(g('better'))),
            iff(g('mask'), seq(
              store128(g('ca'), select128(g('next'), g('old'), g('better'))),
              iff(eq(g('mask'), three), seq(
                store32(at(g('cl'), pair, 1), or(shl(l, C(16)), sub(l, one))),
                store32(at(g('cd'), pair, 1), or(shl(g('d'), C(16)), g('d'))),
              ), seq(record(0, sub(l, one)), record(1, l))),
            )),
            s('l', sub(l, C(2))),
          )),
        ),
        iff(ge(l, g('bottom')), match(l)),
        dec('k'),
      ),
      inc('i'),
    ),
  );
});

type Model = { lit: Float64Array; len: Float64Array; dist: Float64Array };
type Matches = { mStart: Int32Array; mLen: Uint16Array; mDist: Uint16Array; reps?: number[] };
type ParseFn = (a: number, b: number, nr: number, data: number, starts: number, lens: number,
  dists: number, lit: number, lenC: number, distC: number, distCodes: number, reps: number,
  repEnds: number, cost: number, cl: number, cd: number) => void;

const costAt = 0, litAt = (COST_MASK + 1) * 8, lenAt = litAt + 286 * 8,
  distAt = lenAt + (MAXLEN + 1) * 8, codesAt = distAt + 30 * 8;
const runs = new Map<number, ParseFn>();

export function parseChoicesWasm(data: Uint8Array, a: number, b: number, M: Matches, model: Model, codes: Uint8Array) {
  const nr = M.reps?.length ?? 0;
  const count = nr <= 4 ? nr : -1;
  let run = runs.get(count);
  if (!run) {
    const mod = new WebAssembly.Module(assemble([makeParse(count)]));
    const { exports } = new WebAssembly.Instance(mod, { env: { memory: workspace.memory } });
    run = exports[`parse${count}`] as ParseFn;
    runs.set(count, run);
  }
  const n = data.length, m = M.mLen.length;
  const borrowed = workspace.owner === M.mStart ? workspace.matches : undefined;
  const fixed = aligned(codesAt + codes.length);
  const dataAt = borrowed?.data ?? fixed;
  const starts = borrowed?.start ?? aligned(dataAt + n), lens = borrowed?.len ?? aligned(starts + 4 * (n + 1));
  const dists = borrowed?.dist ?? aligned(lens + 2 * m);
  const cl = borrowed?.choices ?? aligned(dists + 2 * m), cd = aligned(cl + 2 * (n + 1));
  const reps = borrowed ? fixed : aligned(cd + 2 * (n + 1)), ends = reps + nr * 4;
  const buffer = borrowed ? workspace.memory.buffer : reserve(ends + nr * 4);
  if (borrowed) new Uint8Array(buffer, codesAt, codes.length).set(codes);
  if (workspace.owner !== M.mStart) {
    new Uint8Array(buffer, codesAt, codes.length).set(codes);
    new Uint8Array(buffer, dataAt, n).set(data);
    new Int32Array(buffer, starts, n + 1).set(M.mStart);
    new Uint16Array(buffer, lens, m).set(M.mLen);
    new Uint16Array(buffer, dists, m).set(M.mDist);
    workspace.owner = M.mStart;
    workspace.matches = undefined;
  }
  new Float64Array(buffer, litAt, model.lit.length).set(model.lit);
  new Float64Array(buffer, lenAt, model.len.length).set(model.len);
  new Float64Array(buffer, distAt, model.dist.length).set(model.dist);
  if (nr) new Int32Array(buffer, reps, nr).set(M.reps!);
  new Int32Array(buffer, ends, nr).fill(0);
  run(a, b, nr, dataAt, starts, lens, dists, litAt, lenAt, distAt, codesAt, reps, ends, costAt, cl, cd);
  return { len: new Uint16Array(buffer, cl, b - a + 1), dist: new Uint16Array(buffer, cd, b - a + 1) };
}
