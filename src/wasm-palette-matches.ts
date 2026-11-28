import {
  type Code, add, and, assemble, br, eq, fn, ge, gt, i32, iff, le, load8, load16, load32,
  load128, loop, lt, matchingPrefix128, max, min, ne, or, ret, select, seq, shl, store32, sub, whileDo,
} from './wasm-code.ts';

const C = i32, zero = C(0), one = C(1), missing = C(-1);
const u16 = (base: Code, i: Code) => add(base, shl(i, one));
const u32 = (base: Code, i: Code) => add(base, shl(i, C(2)));
const child = (base: Code, i: Code) => add(base, shl(and(i, C(32767)), C(3)));

const tree = fn('tree', {
  p: 'i32', q: 'i32', low: 'i32', maxLen: 'i32', same: 'i32', channels: 'i32', deep: 'i32',
  data: 'i32', runs: 'i32', cycles: 'i32', children: 'i32', alternatives: 'i32', codes: 'i32', state: 'i32',
}, 'i32', {
  less: 'i32', more: 'i32', lessPrefix: 'i32', morePrefix: 'i32', visits: 'i32',
  count: 'i32', longest: 'i32', flexible: 'i32', lastCode: 'i32', attempt: 'i32', slot: 'i32',
  distance: 'i32', len: 'i32', prefix: 'i32', code: 'i32', here: 'i32', there: 'i32',
}, (g, s) => {
  const len = g('len'), maxLen = g('maxLen'), p = g('p'), q = g('q'), dist = g('distance');
  const a = add(g('here'), len), b = add(g('there'), len);
  const save = seq(store32(u32(g('alternatives'), g('count')), or(shl(len, C(16)), dist)),
    s('count', add(g('count'), one)), s('lastCode', g('code')));
  const clear = seq(store32(g('less'), missing), store32(g('more'), missing));
  const done = ret(g('count'));
  return seq(
    s('less', child(g('children'), p)), s('more', add(g('less'), C(4))),
    s('longest', C(2)), s('lastCode', missing), s('here', add(g('data'), p)),
    s('visits', load32(g('state'))),
    loop(
      iff(or(lt(q, g('low')), ge(g('attempt'),
        select(C(144), select(C(112), C(56), lt(g('longest'), C(20))), g('deep')))), seq(clear, done)),
      iff(ge(g('attempt'), C(3)), seq(
        s('visits', sub(g('visits'), one)), store32(g('state'), g('visits')),
        iff(lt(g('visits'), zero), seq(clear, done)),
      )),
      s('slot', child(g('children'), q)), s('distance', sub(p, q)),
      s('there', add(g('data'), q)),
      s('len', min(g('lessPrefix'), g('morePrefix'))),
      iff(and(eq(len, zero), eq(load8(g('here')), load8(g('there')))),
        s('len', min(min(g('same'), load16(u16(g('runs'), q))), maxLen))),
      iff(and(gt(g('channels'), one), eq(dist, g('channels'))),
        s('len', max(len, min(maxLen, load16(u16(g('cycles'), p)))))),
      s('prefix', C(16)),
      whileDo(le(add(len, C(16)), maxLen),
        s('prefix', matchingPrefix128(load128(a), load128(b))),
        s('len', add(len, min(g('prefix'), C(16)))),
        iff(lt(g('prefix'), C(16)), br(2))),
      iff(ge(g('prefix'), C(16)), seq(
        whileDo(le(add(len, C(4)), maxLen),
          iff(ne(load32(a), load32(b)), br(2)), s('len', add(len, C(4)))),
        whileDo(lt(len, maxLen),
          iff(ne(load8(a), load8(b)), br(2)), s('len', add(len, one))),
      )),
      s('code', load8(add(g('codes'), dist))),
      iff(gt(len, g('longest')), seq(save, s('longest', len)),
        iff(and(and(ge(len, C(3)), ge(len, sub(g('longest'), one))),
          and(le(len, C(25)), lt(g('flexible'), C(4)))),
          iff(and(ne(g('code'), g('lastCode')), le(g('code'), add(g('lastCode'), C(5)))),
            seq(save, s('flexible', add(g('flexible'), one)))))),
      iff(eq(dist, C(32768)), seq(clear, done)),
      iff(eq(len, maxLen), seq(
        store32(g('less'), load32(g('slot'))), store32(g('more'), load32(g('slot'), 4)), done,
      )),
      iff(lt(load8(b), load8(a)), seq(
        store32(g('less'), q), s('less', add(g('slot'), C(4))),
        s('q', load32(g('less'))), s('lessPrefix', len),
      ), seq(
        store32(g('more'), q), s('more', g('slot')),
        s('q', load32(g('more'))), s('morePrefix', len),
      )),
      s('attempt', add(g('attempt'), one)), br(0),
    ),
    done,
  );
});

type Tree = (...args: number[]) => number;
const memory = new WebAssembly.Memory({ initial: 1 });
let search: Tree | undefined;

export function paletteMatchTree(data: Uint8Array, codes: Uint8Array) {
  if (!search) {
    const mod = new WebAssembly.Module(assemble([tree]));
    search = new WebAssembly.Instance(mod, { env: { memory } }).exports.tree as Tree;
  }
  const n = data.length;
  const runs = (n + 3) & ~3, cycles = (runs + 2 * (n + 1) + 3) & ~3;
  const children = (cycles + 2 * (n + 1) + 3) & ~3;
  const alternatives = children + 4 * 65536, codeAt = alternatives + 4 * 180;
  const state = (codeAt + codes.length + 3) & ~3;
  const pages = Math.ceil((state + 4 - memory.buffer.byteLength) / 65536);
  if (pages > 0) memory.grow(pages);
  const buffer = memory.buffer;
  new Uint8Array(buffer, 0, n).set(data);
  new Uint8Array(buffer, codeAt, codes.length).set(codes);
  new Int32Array(buffer, state, 1)[0] = 64 * n;
  return {
    run: new Uint16Array(buffer, runs, n + 1),
    cyclic: new Uint16Array(buffer, cycles, n + 1),
    children: new Int32Array(buffer, children, 65536),
    alternatives: new Uint32Array(buffer, alternatives, 180),
    search: (p: number, q: number, low: number, max: number, same: number, channels: number, deep: boolean) =>
      search!(p, q, low, max, same, channels, +deep, 0, runs, cycles, children, alternatives, codeAt, state),
  };
}
