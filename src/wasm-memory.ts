export const workspace = {
  memory: new WebAssembly.Memory({ initial: 1 }),
  owner: undefined as object | undefined,
  matches: undefined as { start: number; len: number; dist: number; data: number; choices: number } | undefined,
};

export const aligned = (n: number) => Math.ceil(n / 8) * 8;

export function reserve(bytes: number): ArrayBuffer {
  const { memory } = workspace;
  const pages = Math.ceil((bytes - memory.buffer.byteLength) / 65536);
  if (pages > 0) memory.grow(pages);
  return memory.buffer;
}
