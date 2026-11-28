import {
  type Code, add, and, assemble, br, call, eq, fill, fn, ge, gt, i32, iff,
  le, load8, load16, load32, load128, loop, lt, matchingPrefix128, max, min, or, ret, select, seq,
  shl, shr, store16, store32, sub, mul, whileDo,
} from './wasm-code.ts';
import { aligned, reserve, workspace } from './wasm-memory.ts';

const WSIZE = 32768, MAXLEN = 258, MASK = 2 * WSIZE - 1;
const h3Size = 1 << 15, h4Size = 1 << 17;
const h4At = h3Size * 4, childAt = h4At + h4Size * 4;
const dataAt = childAt + 2 * (MASK + 1) * 4;
const C = i32, zero = C(0), one = C(1), missing = C(-1);
const u16At = (base: Code, index: Code) => add(base, shl(index, C(1)));
const u32At = (base: Code, index: Code) => add(base, shl(index, C(2)));
const child = (index: Code) => u32At(C(childAt), index);
const childSlot = (node: Code) => shl(and(node, C(MASK)), one);
const hash = (word: Code, bits: number) => shr(mul(word, C(0x9e3779b1)), C(32 - bits));

const advance = fn('', {
  i: 'i32', record: 'i32', n: 'i32', depth: 'i32',
  runs: 'i32', lens: 'i32', dists: 'i32', cap: 'i32', state: 'i32',
}, 'i32', {
  maxLen: 'i32', best: 'i32', pos: 'i32', h3: 'i32', p3: 'i32', key: 'i32', h4: 'i32',
  node: 'i32', nodeAt: 'i32', ltSlot: 'i32', gtSlot: 'i32', cutoff: 'i32',
  bestLt: 'i32', bestGt: 'i32', len: 'i32', d: 'i32', slot: 'i32', k: 'i32', visits: 'i32', prefix: 'i32',
}, (g, s) => {
  const at = g('pos'), nodeAt = g('nodeAt'), len = g('len');
  const cur = add(at, len), old = add(nodeAt, len);
  const hash3 = (p: Code) => or(or(shl(load8(p), C(16)), shl(load8(p, 1), C(8))), load8(p, 2));
  const save = (length: Code, distance: Code) => seq(
    s('k', load32(g('state'))),
    iff(ge(g('k'), g('cap')), ret(missing)),
    store16(u16At(g('lens'), g('k')), length),
    store16(u16At(g('dists'), g('k')), distance),
    store32(g('state'), add(g('k'), one)),
  );
  const clear = seq(store32(child(g('ltSlot')), missing), store32(child(g('gtSlot')), missing), ret(g('best')));
  const splice = seq(s('slot', childSlot(g('node'))),
    store32(child(g('ltSlot')), load32(child(g('slot')))),
    store32(child(g('gtSlot')), load32(child(g('slot')), 4)));
  return seq(
    s('maxLen', min(C(MAXLEN), sub(g('n'), g('i')))),
    s('best', C(2)),
    s('pos', add(C(dataAt), g('i'))),
    s('key', hash3(at)),
    s('h3', shl(hash(g('key'), 15), C(2))),
    s('p3', load32(g('h3'))),
    store32(g('h3'), g('i')),
    iff(and(g('record'), and(ge(g('p3'), zero), le(sub(g('i'), g('p3')), C(WSIZE)))),
      iff(eq(g('key'), hash3(add(C(dataAt), g('p3')))),
        seq(save(C(3), sub(g('i'), g('p3'))), s('best', C(3))))),

    iff(gt(add(g('i'), C(4)), g('n')), ret(g('best'))),
    s('h4', u32At(C(h4At), hash(or(shl(g('key'), C(8)), load8(at, 3)), 17))),
    s('node', load32(g('h4'))),
    store32(g('h4'), g('i')),
    s('ltSlot', childSlot(g('i'))),
    s('gtSlot', add(g('ltSlot'), one)),
    s('cutoff', sub(g('i'), C(WSIZE))),
    s('d', select(g('depth'), min(C(12), g('depth')), g('record'))),
    iff(or(lt(g('node'), zero), lt(g('node'), g('cutoff'))), clear),
    iff(and(eq(g('record'), zero), eq(g('node'), sub(g('i'), one))),
      iff(eq(load16(u16At(g('runs'), g('i'))), C(MAXLEN)), seq(splice, ret(C(MAXLEN))))),

    loop(
      s('nodeAt', add(C(dataAt), g('node'))),
      iff(eq(load8(old), load8(cur)), seq(
        s('len', max(add(len, one), min(min(load16(u16At(g('runs'), g('i'))),
          load16(u16At(g('runs'), g('node')))), g('maxLen')))),
        s('prefix', C(32)),
        whileDo(le(add(len, C(16)), g('maxLen')),
          s('prefix', matchingPrefix128(load128(old), load128(cur))),
          s('len', add(len, min(g('prefix'), C(16)))),
          iff(lt(g('prefix'), C(16)), br(2))),
        iff(ge(g('prefix'), C(16)), seq(
          whileDo(le(add(len, C(4)), g('maxLen')),
            iff(eq(load32(old), load32(cur)), s('len', add(len, C(4))), br(2))),
          whileDo(lt(len, g('maxLen')),
            iff(eq(load8(old), load8(cur)), s('len', add(len, one)), br(2))),
        )),
        iff(gt(len, g('best')), seq(s('best', len), iff(g('record'), save(len, sub(g('i'), g('node')))))),
        iff(ge(len, g('maxLen')), seq(splice, ret(g('best')))),
      )),
      iff(lt(load8(old), load8(cur)), seq(
        store32(child(g('ltSlot')), g('node')),
        s('ltSlot', add(childSlot(g('node')), one)),
        s('node', load32(child(g('ltSlot')))),
        s('bestLt', len), s('len', min(len, g('bestGt'))),
      ), seq(
        store32(child(g('gtSlot')), g('node')),
        s('gtSlot', childSlot(g('node'))),
        s('node', load32(child(g('gtSlot')))),
        s('bestGt', len), s('len', min(len, g('bestLt'))),
      )),
      iff(or(lt(g('node'), zero), lt(g('node'), g('cutoff'))), clear),
      s('d', sub(g('d'), one)),
      iff(le(g('d'), zero), clear),
      s('visits', sub(load32(g('state'), 4), one)),
      store32(g('state'), g('visits'), 4),
      iff(lt(g('visits'), zero), clear),
      br(0),
    ),
    ret(g('best')),
  );
});

const matches = fn('matches', {
  n: 'i32', depth: 'i32', runs: 'i32', starts: 'i32', lens: 'i32', dists: 'i32', cap: 'i32', state: 'i32',
}, 'i32', { i: 'i32', end: 'i32', best: 'i32', prevRun: 'i32', prevByte: 'i32', byte: 'i32' }, (g, s) => {
  const i = g('i'), n = g('n');
  const step = (record: Code) => call(0, i, record, n, g('depth'), g('runs'), g('lens'), g('dists'), g('cap'), g('state'));
  const mark = store32(u32At(g('starts'), i), load32(g('state')));
  const inc = s('i', add(i, one));
  return seq(
    fill(zero, missing, C(childAt)),
    store32(g('state'), zero), store32(g('state'), mul(n, C(12)), 4),
    s('prevByte', missing), s('i', sub(n, one)),
    whileDo(ge(i, zero),
      s('byte', load8(add(C(dataAt), i))),
      s('prevRun', select(min(C(MAXLEN), add(g('prevRun'), one)), one, eq(g('byte'), g('prevByte')))),
      store16(u16At(g('runs'), i), g('prevRun')),
      s('prevByte', g('byte')), s('i', sub(i, one)),
    ),
    s('i', zero),
    whileDo(lt(i, n),
      mark,
      iff(le(add(i, C(3)), n), seq(
        s('best', step(one)),
        iff(lt(g('best'), zero), ret(missing)),
        iff(eq(g('best'), C(MAXLEN)), seq(
          s('end', add(i, g('best'))), inc,
          whileDo(lt(i, g('end')), mark, iff(le(add(i, C(3)), n), s('best', step(zero))), inc),
          br(2),
        )),
      )),
      inc,
    ),
    mark, ret(load32(g('state'))),
  );
});

type MatchFn = (n: number, depth: number, runs: number, starts: number, lens: number,
  dists: number, cap: number, state: number) => number;

let run: MatchFn | undefined;

export function findMatchesWasm(data: Uint8Array, depth: number, borrow = false) {
  if (!run) {
    const mod = new WebAssembly.Module(assemble([advance, matches]));
    const { exports } = new WebAssembly.Instance(mod, { env: { memory: workspace.memory } });
    run = exports.matches as MatchFn;
  }
  workspace.owner = undefined;
  workspace.matches = undefined;
  const n = data.length, runs = aligned(dataAt + n), starts = aligned(runs + 2 * n);
  const lens = aligned(starts + 4 * (n + 1));
  for (let cap = Math.max(1024, n); ; cap *= 2) {
    const dists = aligned(lens + 2 * cap), state = aligned(dists + 2 * cap);
    const choices = state + 8;
    const buffer = reserve(choices + (borrow ? 4 * (n + 1) + 8 : 0));
    new Uint8Array(buffer, dataAt, n).set(data);
    const count = run(n, depth, runs, starts, lens, dists, cap, state);
    if (count < 0) continue;
    const mStart = new Int32Array(buffer, starts, n + 1);
    const mLen = new Uint16Array(buffer, lens, count);
    const mDist = new Uint16Array(buffer, dists, count);
    if (!borrow) return { mStart: mStart.slice(), mLen: mLen.slice(), mDist: mDist.slice() };
    workspace.owner = mStart;
    workspace.matches = { start: starts, len: lens, dist: dists, data: dataAt, choices };
    return { mStart, mLen, mDist };
  }
}
