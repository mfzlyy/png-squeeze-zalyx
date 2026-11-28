export type Code = number[];
export type Val = 'i32' | 'f64' | 'v128';

export function uleb(x: number): Code {
  const bytes = [];
  do { const b = x & 127; x >>>= 7; bytes.push(x ? b | 128 : b); } while (x);
  return bytes;
}

function sleb(x: number): Code {
  const bytes = [];
  for (;;) {
    const b = x & 127;
    x >>= 7;
    if ((x === 0 && !(b & 64)) || (x === -1 && (b & 64))) return [...bytes, b];
    bytes.push(b | 128);
  }
}

const val = { i32: 0x7f, f64: 0x7c, v128: 0x7b };
const seq = (...body: Code[]): Code => body.flat();
const sized = (bytes: Code): Code => [...uleb(bytes.length), ...bytes];
const vec = (rows: Code[]): Code => [...uleb(rows.length), ...rows.flat()];
const str = (s: string): Code => sized([...new TextEncoder().encode(s)]);
const section = (id: number, bytes: Code): Code => [id, ...sized(bytes)];

export const i32 = (x: number): Code => [0x41, ...sleb(x | 0)];
const binary = (opcode: number) => (a: Code, b: Code): Code => [...a, ...b, opcode];
export const add = binary(0x6a), sub = binary(0x6b), mul = binary(0x6c);
export const and = binary(0x71), or = binary(0x72), shl = binary(0x74), shr = binary(0x76);
export const eq = binary(0x46), ne = binary(0x47), lt = binary(0x48), gt = binary(0x4a),
  le = binary(0x4c), ge = binary(0x4e);
export const fadd = binary(0xa0), flt = binary(0x63), fle = binary(0x65);
export const eqz = (a: Code): Code => [...a, 0x45];
export const select = (a: Code, b: Code, condition: Code): Code => [...a, ...b, ...condition, 0x1b];
export const ret = (a: Code): Code => [...a, 0x0f];
export const call = (fn: number, ...args: Code[]): Code => [...args.flat(), 0x10, ...uleb(fn)];
export const iff = (condition: Code, yes: Code, no?: Code): Code =>
  [...condition, 0x04, 0x40, ...yes, ...(no ? [0x05, ...no] : []), 0x0b];
export const block = (...body: Code[]): Code => [0x02, 0x40, ...seq(...body), 0x0b];
export const loop = (...body: Code[]): Code => [0x03, 0x40, ...seq(...body), 0x0b];
export const br = (depth: number): Code => [0x0c, ...uleb(depth)];
export const brIf = (depth: number, condition: Code): Code => [...condition, 0x0d, ...uleb(depth)];
export const whileDo = (condition: Code, ...body: Code[]): Code =>
  block(loop(brIf(1, eqz(condition)), ...body, br(0)));
export const min = (a: Code, b: Code): Code => select(a, b, lt(a, b));
export const max = (a: Code, b: Code): Code => select(a, b, gt(a, b));
const load = (opcode: Code, align: number) => (at: Code, offset = 0): Code =>
  [...at, ...opcode, align, ...uleb(offset)];
const store = (opcode: Code, align: number) => (at: Code, value: Code, offset = 0): Code =>
  [...at, ...value, ...opcode, align, ...uleb(offset)];
export const load8 = load([0x2d], 0), load16 = load([0x2f], 1), load32 = load([0x28], 0),
  load64f = load([0x2b], 3), load128 = load([0xfd, 0], 0);
export const store16 = store([0x3b], 1), store32 = store([0x36], 2), store64f = store([0x39], 3),
  store128 = store([0xfd, 0x0b], 0);
export const fill = (at: Code, byte: Code, size: Code): Code => [...at, ...byte, ...size, 0xfc, 0x0b, 0];
export const equal128 = (a: Code, b: Code): Code => [...a, ...b, 0xfd, 0x23, 0xfd, ...uleb(0x63)];
export const matchingPrefix128 = (a: Code, b: Code): Code => [
  ...a, ...b, 0xfd, 0x24, 0xfd, ...uleb(0x64), 0x68,
];
export const splatF64 = (x: Code): Code => [...x, 0xfd, 0x14];
export const addF64x2 = (a: Code, b: Code): Code => [...a, ...b, 0xfd, ...uleb(0xf0)];
export const ltF64x2 = (a: Code, b: Code): Code => [...a, ...b, 0xfd, 0x49];
export const mask64x2 = (x: Code): Code => [...x, 0xfd, ...uleb(0xc4)];
export const select128 = (a: Code, b: Code, mask: Code): Code => [...a, ...b, ...mask, 0xfd, 0x52];
export const f64 = (x: number): Code => {
  const b = new Uint8Array(8);
  new DataView(b.buffer).setFloat64(0, x, true);
  return [0x44, ...b];
};

type Bindings = Record<string, Val>;
export function fn<P extends Bindings, L extends Bindings>(
  name: string, params: P, result: Val | null, locals: L,
  body: (get: (name: keyof (P & L)) => Code, set: (name: keyof (P & L), code: Code) => Code) => Code,
) {
  const names = [...Object.keys(params), ...Object.keys(locals)];
  return {
    name,
    type: [0x60, ...vec(Object.values(params).map(t => [val[t]])), ...vec(result ? [[val[result]]] : [])],
    code: [...vec(Object.values(locals).map(t => [1, val[t]])), ...body(
      key => [0x20, ...uleb(names.indexOf(String(key)))],
      (key, code) => [...code, 0x21, ...uleb(names.indexOf(String(key)))],
    ), 0x0b],
  };
}

export function assemble(functions: ReturnType<typeof fn>[]): Uint8Array {
  return Uint8Array.from([
    0, 0x61, 0x73, 0x6d, 1, 0, 0, 0,
    ...section(1, vec(functions.map(f => f.type))),
    ...section(2, vec([[...str('env'), ...str('memory'), 2, 0, 1]])),
    ...section(3, vec(functions.map((_, i) => uleb(i)))),
    ...section(7, vec(functions.flatMap((f, i) => f.name ? [[...str(f.name), 0, ...uleb(i)]] : []))),
    ...section(10, vec(functions.map(f => sized(f.code)))),
  ]);
}

export { seq };
