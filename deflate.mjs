import { deflateRawSync } from 'node:zlib';
import { paletteParser } from './src/wasm-palette.ts';
import { paletteMatchTree } from './src/wasm-palette-matches.ts';

const lengthBase = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const lengthExtra = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const lengthEnd = Uint16Array.from(lengthBase, (_, code) => lengthBase[code + 1] ?? 259);
const distanceBase = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const clOrder = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];
const lengthCode = new Uint8Array(259);
const distanceCode = new Uint8Array(32769);
for (let n = 0; n < lengthBase.length; n++) {
  lengthCode.fill(n, lengthBase[n], lengthBase[n + 1] ?? 259);
}
for (let n = 0; n < distanceBase.length; n++) {
  distanceCode.fill(n, distanceBase[n], distanceBase[n + 1] ?? 32769);
}
const distExtra = (c) => Math.max(0, (c >>> 1) - 1);
const pageShift = 20;
const pageSize = 1 << pageShift;
const pageMask = pageSize - 1;
const distExtras = Uint8Array.from(distanceBase, (_, code) => distExtra(code));

const workspace = {};

function scratch(name, Type, size) {
  if (!workspace[name] || workspace[name].length < size) workspace[name] = new Type(size);
  return workspace[name];
}

function matchTable(data, pitch, channels, deep, useWasm) {
  const n = data.length;
  const wasm = useWasm ? paletteMatchTree(data, distanceCode) : null;
  const words = scratch('words', Uint32Array, n + 3);
  const run = wasm?.run ?? scratch('run', Uint16Array, n + 1);
  const cyclic = wasm?.cyclic ?? scratch('cyclic', Uint16Array, n + 1);
  const children = wasm?.children ?? scratch('children', Int32Array, 65536);
  const heads = new Int32Array(1 << 17).fill(-1);
  const shortHeads = deep ? new Int32Array(1 << 16).fill(-1) : null;
  const shortLinks = deep ? new Int32Array(32768) : null;
  const longHeads = new Int32Array(1 << 18).fill(-1);
  const phraseHeads = deep ? new Int32Array(1 << 17).fill(-1) : null;
  const offsets = scratch('offsets', Uint32Array, n + 1);
  const pages = workspace.matchPages ??= [];
  const alternatives = wasm?.alternatives ?? new Uint32Array(180);
  let used = 0;
  let extraVisits = 64 * n;
  words[n] = run[n] = cyclic[n] = 0;
  for (let p = n - 1; p >= 0; p--) {
    words[p] = (words[p + 1] << 8) | data[p];
    run[p] = data[p] === data[p + 1] ? Math.min(258, run[p + 1] + 1) : 1;
    if (channels > 1) {
      cyclic[p] = p >= channels && data[p] === data[p - channels] ? Math.min(258, cyclic[p + 1] + 1) : 0;
    }
  }
  for (let p = 0; p + 2 < n; p++) {
    offsets[p] = used;
    const triple = words[p] & 0xffffff;
    const h = Math.imul(deep && p + 3 < n ? words[p] : triple, 0x1e35a7bd) >>> 15;
    let q = heads[h];
    heads[h] = p;
    const max = Math.min(258, n - p);
    const low = Math.max(0, p - 32768);
    const same = run[p];
    if (same === 258 && q === p - 1 && run[q] === 258) {
      const slot = (p & 32767) * 2;
      const child = (q & 32767) * 2;
      children[slot] = children[child];
      children[slot + 1] = children[child + 1];
      if (shortHeads) {
        const hash = Math.imul(triple, 0xc2b2ae35) >>> 16;
        shortLinks[p & 32767] = shortHeads[hash];
        shortHeads[hash] = p;
      }
      const page = used >>> pageShift;
      (pages[page] ??= new Uint32Array(pageSize))[used++ & pageMask] = (258 << 16) | 1;
      continue;
    }
    let long = -1;
    let phrase = -1;
    if (p + 8 < n && same < 258) {
      const h2 = same >= 4
        ? (Math.imul(same ^ words[p + same - 1], 0xc2b2ae35) ^ words[p]) >>> 14
        : (Math.imul(words[p], 0x9e3779b1) + Math.imul(words[p + 4], 0x85ebca6b)) >>> 14;
      long = longHeads[h2];
      longHeads[h2] = p;
    }
    if (phraseHeads && p + 16 <= n && same < 16) {
      const hash = (Math.imul(words[p] ^ words[p + 8], 0xc2b2ae35) +
        Math.imul(words[p + 4] ^ words[p + 12], 0x9e3779b1)) >>> 15;
      phrase = phraseHeads[hash];
      phraseHeads[hash] = p;
    }
    let count;
    if (wasm) count = wasm.search(p, q, low, max, same, channels, deep);
    else {
    const slot = (p & 32767) * 2;
    let less = slot;
    let more = slot + 1;
    let lessPrefix = 0;
    let morePrefix = 0;
    let inherited = false;
    count = 0;
    let longest = 2;
    let flexible = 0;
    let lastCode = -1;
    for (let attempt = 0; q >= low && attempt < (deep ? 144 : longest < 20 ? 112 : 56); attempt++) {
      if (attempt >= 3 && extraVisits-- <= 0) break;
      const child = (q & 32767) * 2;
      const distance = p - q;
      let l = Math.min(lessPrefix, morePrefix);
      if (l === 0 && data[p] === data[q]) l = Math.min(same, run[q], max);
      if (channels > 1 && distance === channels) l = Math.max(l, Math.min(max, cyclic[p]));
      while (l + 16 <= max && words[q + l] === words[p + l] && words[q + l + 4] === words[p + l + 4] &&
          words[q + l + 8] === words[p + l + 8] && words[q + l + 12] === words[p + l + 12]) l += 16;
      if (l + 8 <= max && words[q + l] === words[p + l] && words[q + l + 4] === words[p + l + 4]) l += 8;
      if (l + 4 <= max && words[q + l] === words[p + l]) l += 4;
      while (l < max && data[q + l] === data[p + l]) l++;
      if (l > longest) {
        alternatives[count++] = (l << 16) | distance;
        longest = l;
        lastCode = distanceCode[distance];
      } else if (l >= 3 && l >= longest - 1 && l <= 25 && flexible < 4) {
        const code = distanceCode[distance];
        if (code !== lastCode && code <= lastCode + 5) {
          alternatives[count++] = (l << 16) | distance;
          lastCode = code;
          flexible++;
        }
      }
      if (l === max) {
        if (distance === 32768) break;
        children[less] = children[child];
        children[more] = children[child + 1];
        inherited = true;
        break;
      }
      if (distance === 32768) break;
      if (data[q + l] < data[p + l]) {
        children[less] = q;
        less = child + 1;
        q = children[less];
        lessPrefix = l;
      } else {
        children[more] = q;
        more = child;
        q = children[more];
        morePrefix = l;
      }
    }
    if (!inherited) children[less] = children[more] = -1;
    }
    if (shortHeads) {
      const hash = Math.imul(triple, 0xc2b2ae35) >>> 16;
      let prev = shortHeads[hash];
      shortHeads[hash] = p;
      shortLinks[p & 32767] = prev;
      if (!count || (alternatives[0] & 65535) > 4) {
        for (let step = 0; prev >= low && step < 16; step++) {
          if ((words[prev] & 0xffffff) === triple) {
            const distance = p - prev;
            let i = 0;
            while (i < count && (alternatives[i] & 65535) < distance) i++;
            if (i === 0 || (alternatives[i - 1] >>> 16) < 3) {
              if (!count || (alternatives[0] & 65535) !== distance) {
                alternatives.copyWithin(i + 1, i, count++);
                alternatives[i] = (3 << 16) | distance;
              }
            }
            break;
          }
          if (p - prev === 32768) break;
          prev = shortLinks[prev & 32767];
        }
      }
    }
    if (long >= low && (words[long] & 0xffffff) === triple) {
      const distance = p - long;
      let i = 0;
      let covered = 2;
      while (i < count && (alternatives[i] & 65535) <= distance) {
        covered = Math.max(covered, alternatives[i++] >>> 16);
      }
      if (covered < max && data[long + covered] === data[p + covered]) {
        let l = Math.max(3, Math.min(same, run[long], max));
        while (l + 4 <= max && words[long + l] === words[p + l]) l += 4;
        while (l < max && data[long + l] === data[p + l]) l++;
        if (l > covered) {
          alternatives.copyWithin(i + 1, i, count++);
          alternatives[i] = (l << 16) | distance;
        }
      }
    }
    if (phrase >= low && words[phrase] === words[p] && words[phrase + 4] === words[p + 4] &&
        words[phrase + 8] === words[p + 8] && words[phrase + 12] === words[p + 12]) {
      const distance = p - phrase;
      let i = 0;
      let covered = 2;
      while (i < count && (alternatives[i] & 65535) <= distance) {
        covered = Math.max(covered, alternatives[i++] >>> 16);
      }
      if (covered < max && data[phrase + covered] === data[p + covered]) {
        let l = 16;
        while (l + 4 <= max && words[phrase + l] === words[p + l]) l += 4;
        while (l < max && data[phrase + l] === data[p + l]) l++;
        if (l > covered) {
          alternatives.copyWithin(i + 1, i, count++);
          alternatives[i] = (l << 16) | distance;
        }
      }
    }
    let before = 0;
    let bestLength = 2;
    const farthestRow = Math.min(32768, p, (deep ? 6 : 3) * pitch);
    for (let distance = pitch; distance && distance <= farthestRow; distance += pitch) {
      while (before < count && (alternatives[before] & 65535) <= distance) {
        bestLength = Math.max(bestLength, alternatives[before++] >>> 16);
      }
      if (bestLength === max) break;
      const prev = p - distance;
      if ((words[prev] & 0xffffff) !== triple) continue;
      if (data[prev + bestLength] !== data[p + bestLength]) continue;
      let l = Math.min(max, Math.max(3, Math.min(same, run[prev])));
      while (l + 4 <= max && words[prev + l] === words[p + l]) l += 4;
      while (l < max && data[prev + l] === data[p + l]) l++;
      if (l > bestLength) {
        alternatives.copyWithin(before + 1, before, count++);
        alternatives[before++] = (l << 16) | distance;
        bestLength = l;
      }
    }
    let longest = 2;
    for (let k = 0; k < count; k++) {
      const match = alternatives[k];
      const length = match >>> 16;
      if (length < longest - 1 || (length <= longest && length > 25)) continue;
      const page = used >>> pageShift;
      (pages[page] ??= new Uint32Array(pageSize))[used++ & pageMask] = match;
      longest = Math.max(longest, length);
    }
  }
  offsets.fill(used, Math.max(0, n - 2), n + 1);
  return { offsets, pages, run };
}

function tree(frequencies, limit) {
  let minimum = 0;
  for (;;) {
    const nodes = frequencies.length;
    const leaves = new Float64Array(nodes);
    const weight = new Uint32Array(nodes * 2);
    const parent = new Uint16Array(nodes * 2);
    const lengths = new Uint8Array(nodes);
    let count = 0;
    for (let i = 0; i < nodes; i++) {
      if (!frequencies[i]) continue;
      weight[i] = Math.max(frequencies[i], minimum);
      leaves[count++] = weight[i] * 512 + i;
    }
    if (count < 2) {
      lengths[leaves[0] & 511] = 1;
      return lengths;
    }
    leaves.subarray(0, count).sort();
    let leaf = 0;
    let branch = nodes;
    let top = nodes;
    const take = () => branch === top || (leaf < count && leaves[leaf] < (weight[branch] + 1) * 512)
      ? leaves[leaf++] & 511 : branch++;
    for (let k = 1; k < count; k++) {
      const a = take();
      const b = take();
      weight[top] = weight[a] + weight[b];
      parent[a] = top;
      parent[b] = top;
      top++;
    }
    for (let i = top - 1; i >= nodes; i--) {
      if (parent[i]) parent[i] = parent[parent[i]] + 1;
    }
    let longest = 0;
    for (let i = 0; i < nodes; i++) {
      if (!frequencies[i]) continue;
      lengths[i] = parent[parent[i]] + 1;
      if (lengths[i] > longest) longest = lengths[i];
    }
    if (longest <= limit) return lengths;
    minimum = minimum ? minimum * 2 : 2;
  }
}

function codes(lengths) {
  const count = new Uint16Array(16);
  for (const n of lengths) if (n) count[n]++;
  const next = new Uint16Array(16);
  for (let n = 1; n < 16; n++) next[n] = (next[n - 1] + count[n - 1]) << 1;
  return Uint16Array.from(lengths, (n) => {
    if (!n) return 0;
    let v = next[n]++;
    let r = 0;
    for (let k = 0; k < n; k++, v >>>= 1) r = (r << 1) | (v & 1);
    return r;
  });
}

function smooth(frequency) {
  const out = frequency.slice();
  for (let start = 0; start < frequency.length;) {
    const first = frequency[start];
    let end = start + 1;
    let sum = first;
    if (first) {
      const margin = Math.max(1, first * 0.15);
      while (end < frequency.length && frequency[end] && Math.abs(frequency[end] - first) <= margin) {
        sum += frequency[end++];
      }
      if (end - start >= 4) out.fill(Math.round(sum / (end - start)), start, end);
    }
    start = end;
  }
  return out;
}

function fitHeader(encoded, count) {
  if (count.reduce((total, frequency) => total + Number(frequency !== 0), 0) === 1) {
    count[count[0] ? 1 : 0] = 1;
  }
  const cl = tree(count, 7);
  let nc = 19;
  while (nc > 4 && cl[clOrder[nc - 1]] === 0) nc--;
  let cost = 17 + nc * 3;
  for (const [symbol, , bits] of encoded) cost += cl[symbol] + bits;
  return { cl, nc, cost, encoded };
}

function improveHeader(sizes, cl) {
  const length = new Uint16Array(sizes.length);
  const symbols = new Uint8Array(sizes.length);
  const cost = new Uint32Array(sizes.length + 1);
  for (let at = sizes.length - 1; at >= 0; at--) {
    const value = sizes[at];
    let end = at + 1;
    while (end < sizes.length && end - at < 138 && sizes[end] === value) end++;
    cost[at] = (cl[value] || 7) + cost[at + 1];
    length[at] = 1;
    symbols[at] = value;
    const sameAsPrevious = at > 0 && sizes[at - 1] === value;
    for (let span = 3; span <= end - at; span++) {
      if (span > 6 && value !== 0) break;
      let bits = Infinity;
      let symbol = 16;
      if (span <= 6 && sameAsPrevious) bits = (cl[16] || 7) + 2;
      if (value === 0) {
        const zero = span <= 10 ? 17 : 18;
        const zeroBits = (cl[zero] || 7) + (zero === 17 ? 3 : 7);
        if (zeroBits < bits) {
          bits = zeroBits;
          symbol = zero;
        }
      }
      const next = bits + cost[at + span];
      if (next < cost[at]) {
        cost[at] = next;
        length[at] = span;
        symbols[at] = symbol;
      }
    }
  }
  const encoded = [];
  const count = new Uint32Array(19);
  for (let at = 0; at < sizes.length; at += length[at]) {
    const symbol = symbols[at];
    const len = length[at];
    encoded.push([symbol, symbol < 16 ? 0 : len - (symbol === 18 ? 11 : 3),
      symbol === 16 ? 2 : symbol === 17 ? 3 : symbol === 18 ? 7 : 0]);
    count[symbol]++;
  }
  return fitHeader(encoded, count);
}

function dynamic(litFrequency, distFrequency, polish = 0) {
  const lit = tree(polish === 2 ? smooth(litFrequency) : litFrequency, 15);
  const dist = tree(polish === 2 ? smooth(distFrequency) : distFrequency, 15);
  let nl = lit.length;
  let nd = dist.length;
  while (nl > 257 && lit[nl - 1] === 0) nl--;
  while (nd > 1 && dist[nd - 1] === 0) nd--;
  const sizes = [...lit.subarray(0, nl), ...dist.subarray(0, nd)];
  const encoded = [];
  const count = new Uint32Array(19);
  const push = (symbol, value, bits) => {
    encoded.push([symbol, value, bits]);
    count[symbol]++;
  };
  for (let i = 0; i < sizes.length;) {
    const size = sizes[i];
    let end = i + 1;
    while (end < sizes.length && sizes[end] === size) end++;
    let run = end - i;
    i = end;
    if (!size) {
      while (run >= 11) {
        const take = Math.min(run, 138);
        push(18, take - 11, 7);
        run -= take;
      }
      if (run >= 3) {
        push(17, run - 3, 3);
        run = 0;
      }
    } else if (run >= 4) {
      push(size, 0, 0);
      run--;
      while (run >= 3) {
        const take = Math.min(run, 6);
        push(16, take - 3, 2);
        run -= take;
      }
    }
    while (run-- > 0) push(size, 0, 0);
  }
  let header = fitHeader(encoded, count);
  if (polish) {
    const alternative = improveHeader(sizes, header.cl);
    if (alternative.cost < header.cost) {
      header = alternative;
      const next = improveHeader(sizes, header.cl);
      if (next.cost < header.cost) header = next;
    }
  }
  let { cost } = header;
  for (let i = 0; i < lit.length; i++) cost += lit[i] * litFrequency[i];
  for (let i = 0; i < dist.length; i++) cost += (dist[i] + distExtra(i)) * distFrequency[i];
  for (let i = 0; i < lengthExtra.length; i++) cost += lengthExtra[i] * litFrequency[257 + i];
  return { ...header, lit, dist, nl, nd, cost };
}

function prices(frequency, fallback) {
  const total = frequency.reduce((sum, f) => sum + f, 0);
  return Uint8Array.from(frequency, (f) => f ? Math.round(4 * Math.max(1, Math.log2(total / f))) : fallback);
}

function frequentMatches(data, tokens, channels) {
  const weights = new Uint32Array(32769);
  for (const token of tokens) {
    const distance = token & 65535;
    if (token >= 256 && distance > channels) weights[distance] += token >>> 16;
  }
  const distances = [];
  for (let i = 0; i < 2; i++) {
    let best = 0;
    for (let d = channels + 1; d < weights.length; d++) {
      if (weights[d] > weights[best]) best = d;
    }
    if (weights[best] < data.length / 128) break;
    weights[best] = 0;
    const lengths = scratch(i ? 'moreRepeatLengths' : 'repeatLengths', Uint16Array, data.length + 1);
    lengths[data.length] = 0;
    lengths.fill(0, 0, best);
    for (let p = data.length - 1; p >= best; p--) {
      lengths[p] = data[p] === data[p - best] ? Math.min(258, lengths[p + 1] + 1) : 0;
    }
    distances.push({ distance: best, lengths });
  }
  return distances;
}

const parseCodes = { distanceCode, lengthCode, lengthBase, lengthEnd };

function parse(data, matches, blocks, channels, repeats, exact, useWasm) {
  const { offsets, pages, run } = matches;
  const n = data.length;
  const wasm = useWasm ? paletteParser(data, matches, repeats, parseCodes) : null;
  const cost = wasm ? null : scratch('cost', Uint32Array, n + 1);
  const chosen = wasm ? null : scratch('chosen', Uint32Array, n);
  const minima = new Uint32Array(512 * 5);
  const numRepeats = repeats?.length ?? 0;
  const out = [];
  for (const { start, end, lit, dist, literalPrices, distancePrices } of blocks) {
    const literalCost = exact ? Uint8Array.from(lit, (v, k) => v ? v * 4 : literalPrices[k]) : literalPrices;
    const matchCost = exact ? Uint8Array.from(dist, (v, k) => v ? v * 4 : distancePrices[k]) : distancePrices;
    const lc = Uint8Array.from(lengthExtra, (extra, code) => literalCost[257 + code] + 4 * extra);
    const dc = distExtras.map((extra, code) => matchCost[code] + 4 * extra);
    if (wasm) {
      const tokens = wasm(start, end, channels, literalCost, lc, dc);
      for (let p = start; p < end;) {
        const token = tokens[p];
        out.push(token);
        p += token < 256 ? 1 : token >>> 16;
      }
      continue;
    }
    cost[end] = 0;
    for (let p = end - 1; p >= start; p--) {
      let best = cost[p + 1] + literalCost[data[p]];
      let bestLength = 1;
      let distance = 0;
      const remaining = end - p;
      let covered = 2;
      let cheapest = Infinity;
      const stop = offsets[p + 1];
      const first = offsets[p];
      for (let at = first - numRepeats; at < stop; at++) {
        let match;
        if (at < first) {
          const rep = repeats[at - first + numRepeats];
          const length = rep.lengths[p];
          if (length < 3) continue;
          match = (length << 16) | rep.distance;
        } else {
          match = pages[at >>> pageShift][at & pageMask];
        }
        const max = Math.min(match >>> 16, remaining);
        const candidateDistance = match & 65535;
        const d = dc[distanceCode[candidateDistance]];
        if (candidateDistance <= channels && max === 258 && remaining >= 516) {
          const next = offsets[p + 258];
          const repeated = candidateDistance === 1 ? run[p + 258] === 258 && run[p] === 258
            : next < offsets[p + 259] && pages[next >>> pageShift][next & pageMask] === match;
          if (repeated) {
            const c = cost[p + 258] + lc[28] + d;
            if (c < best) { best = c; bestLength = 258; distance = candidateDistance; }
            break;
          }
        }
        const startLength = d >= cheapest ? covered + 1 : 3;
        if (max < startLength) continue;
        if (d <= cheapest) {
          covered = max;
          cheapest = d;
        }
        const startCode = lengthCode[startLength];
        const endCode = lengthCode[max];
        for (let code = startCode; code <= endCode; code++) {
          const low = Math.max(startLength, lengthBase[code]);
          const span = Math.min(lengthEnd[code], max + 1) - low;
          const left = p + low;
          let next = left;
          if (span > 1) {
            const lg = 31 - Math.clz32(span);
            const section = (lg - 1) * 512;
            const right = left + span - (1 << lg);
            const a = minima[section + (left & 511)];
            const b = right === left ? a : minima[section + (right & 511)];
            next = cost[a] < cost[b] ? a : b;
          }
          const c = cost[next] + lc[code] + d;
          if (c < best) { best = c; bestLength = next - p; distance = candidateDistance; }
        }
      }
      cost[p] = best;
      chosen[p] = bestLength === 1 ? data[p] : (bestLength << 16) | distance;
      const slot = p & 511;
      minima[slot] = best < cost[p + 1] ? p : p + 1;
      if (remaining >= 3) {
        let a = minima[slot];
        let b = minima[(p + 2) & 511];
        a = minima[512 + slot] = cost[a] < cost[b] ? a : b;
        if (remaining >= 7) {
          b = minima[512 + ((p + 4) & 511)];
          a = minima[1024 + slot] = cost[a] < cost[b] ? a : b;
          if (remaining >= 15) {
            b = minima[1024 + ((p + 8) & 511)];
            a = minima[1536 + slot] = cost[a] < cost[b] ? a : b;
            if (remaining >= 31) {
              b = minima[1536 + ((p + 16) & 511)];
              minima[2048 + slot] = cost[a] < cost[b] ? a : b;
            }
          }
        }
      }
    }
    for (let p = start; p < end;) {
      const token = chosen[p];
      out.push(token);
      p += token < 256 ? 1 : token >>> 16;
    }
  }
  return out;
}

function split(tokens, window = 1024) {
  window = Math.max(window, Math.ceil(tokens.length / 192));
  const windows = Math.ceil(tokens.length / window);
  const segments = [];
  const offsets = new Uint32Array(windows + 1);
  let raw = 0;
  for (let w = 0; w < windows; w++) {
    offsets[w] = raw;
    const litFreq = new Uint32Array(286);
    const distFreq = new Uint32Array(30);
    for (let i = w * window, end = Math.min(i + window, tokens.length); i < end; i++) {
      const t = tokens[i];
      if (t < 256) {
        litFreq[t]++;
        raw++;
      } else {
        const l = t >>> 16;
        litFreq[257 + lengthCode[l]]++;
        distFreq[distanceCode[t & 0xffff]]++;
        raw += l;
      }
    }
    segments.push({ litFreq, distFreq });
  }
  offsets[windows] = raw;
  const cost = new Float64Array(windows + 1);
  cost.fill(Infinity, 1);
  const from = new Uint32Array(windows + 1);
  const models = [];
  for (let start = 0; start < windows; start++) {
    const lf = new Uint32Array(286);
    const df = new Uint32Array(30);
    lf[256] = 1;
    const limit = Math.min(windows, start + Math.ceil(20480 / window));
    for (let end = start + 1; end <= limit; end++) {
      const { litFreq, distFreq } = segments[end - 1];
      for (let k = 0; k < lf.length; k++) lf[k] += litFreq[k];
      for (let k = 0; k < df.length; k++) df[k] += distFreq[k];
      if (end !== windows && end - start > 12 && (end - start) % 3 !== 0) continue;
      const model = dynamic(lf, df);
      const size = cost[start] + model.cost;
      if (size < cost[end]) {
        cost[end] = size;
        from[end] = start;
        models[end] = model;
      }
    }
  }
  const blocks = [];
  for (let end = windows; end;) {
    const start = from[end];
    const low = start * window;
    const high = Math.min(tokens.length, end * window);
    const [lit, dist] = histogram(tokens, low, high);
    blocks.push({
      start: offsets[start], end: offsets[end],
      low, high, literalPrices: prices(lit, 49), distancePrices: prices(dist, 36),
      ...models[end],
    });
    end = start;
  }
  return blocks.reverse();
}

function pack(data, tokens, blocks) {
  let carry = 0;
  let pending = 0;
  let at = 2;
  const out = Buffer.allocUnsafe(10 + Math.ceil(blocks.reduce((n, b) => n + b.cost, 0) / 8));
  out[0] = 0x78;
  out[1] = 0xda;
  const put = (value, count) => {
    carry |= value << pending;
    pending += count;
    while (pending >= 8) {
      out[at++] = carry & 255;
      carry >>>= 8;
      pending -= 8;
    }
  };
  for (let i = 0; i < blocks.length; i++) {
    const { low, high, lit, dist, nl, nd, nc, cl, encoded } = blocks[i];
    const lcodes = codes(lit);
    const dcodes = codes(dist);
    const ccodes = codes(cl);
    put(i === blocks.length - 1 ? 5 : 4, 3);
    put(nl - 257, 5);
    put(nd - 1, 5);
    put(nc - 4, 4);
    for (let j = 0; j < nc; j++) put(cl[clOrder[j]], 3);
    for (const [symbol, value, bits] of encoded) {
      put(ccodes[symbol], cl[symbol]);
      put(value, bits);
    }
    for (let t = low; t < high; t++) {
      const tok = tokens[t];
      if (tok < 256) put(lcodes[tok], lit[tok]);
      else {
        const l = tok >>> 16;
        const d = tok & 0xffff;
        const lcode = lengthCode[l];
        const dcode = distanceCode[d];
        put(lcodes[257 + lcode], lit[257 + lcode]);
        put(l - lengthBase[lcode], lengthExtra[lcode]);
        put(dcodes[dcode], dist[dcode]);
        put(d - distanceBase[dcode], distExtra(dcode));
      }
    }
    put(lcodes[256], lit[256]);
  }
  if (pending) out[at++] = carry & 255;
  let a = 1;
  let b = 0;
  for (let i = 0; i < data.length;) {
    const end = Math.min(i + 5552, data.length);
    for (; i < end; i++) {
      a += data[i];
      b += a;
    }
    a %= 65521;
    b %= 65521;
  }
  out.writeUInt32BE(((b << 16) | a) >>> 0, at);
  return out.subarray(0, at + 4);
}

function addToken(lit, dist, token, delta) {
  if (token < 256) lit[token] += delta;
  else {
    lit[257 + lengthCode[token >>> 16]] += delta;
    dist[distanceCode[token & 65535]] += delta;
  }
}

function histogram(tokens, low, high) {
  const lit = new Uint32Array(286);
  const dist = new Uint32Array(30);
  lit[256] = 1;
  for (let i = low; i < high; i++) addToken(lit, dist, tokens[i], 1);
  return [lit, dist];
}

function refineBlocks(tokens, blocks) {
  const cuts = [blocks[0].low, ...blocks.map(({ high }) => high)];
  for (let i = 1; i + 1 < cuts.length; i++) {
    const [left, cut, right] = [cuts[i - 1], cuts[i], cuts[i + 1]];
    const from = Math.max(left + 32, cut - 128);
    const to = Math.min(right - 32, cut + 128);
    if (from >= cut || to <= cut) continue;
    const [l, ld] = histogram(tokens, left, from);
    const [r, rd] = histogram(tokens, from, right);
    const trials = [...new Set([cut, from, to, cut - 96, cut - 48, cut + 48, cut + 96])]
      .filter((pos) => pos >= from && pos <= to).sort((a, b) => a - b);
    let best = Infinity;
    let at = from;
    for (const pos of trials) {
      for (; at < pos; at++) {
        addToken(l, ld, tokens[at], 1);
        addToken(r, rd, tokens[at], -1);
      }
      const cost = dynamic(l, ld).cost + dynamic(r, rd).cost;
      if (cost < best || cost === best && pos === cut) {
        best = cost;
        cuts[i] = pos;
      }
    }
  }
  return blocks.map((block, i) => ({ ...block, low: cuts[i], high: cuts[i + 1] }));
}

function polishBlocks(tokens, blocks) {
  return blocks.map(({ low, high, ...block }) => {
    const [lf, df] = histogram(tokens, low, high);
    const plain = dynamic(lf, df, 1);
    const smoothed = dynamic(lf, df, 2);
    const model = plain.cost <= smoothed.cost ? plain : smoothed;
    return { low, high, ...block, ...model };
  });
}

function greedy(data, { offsets, pages }) {
  const out = [];
  const n = data.length;
  for (let p = 0; p < n;) {
    let chosen = 0;
    for (let at = offsets[p]; at < offsets[p + 1]; at++) {
      const match = pages[at >>> pageShift][at & pageMask];
      if ((match >>> 16) > (chosen >>> 16) + 2) chosen = match;
    }
    const l = chosen >>> 16;
    const next = offsets[p + 1];
    const lazy = l <= 9 && p + 1 < n && next < offsets[p + 2] && pages[next >>> pageShift][next & pageMask] >>> 16 > l + 2;
    if (l < 3 || lazy || (l === 3 && (chosen & 65535) > 2048)) {
      out.push(data[p++]);
    } else {
      out.push(chosen);
      p += l;
    }
  }
  return out;
}

export function optimizeDeflate(data, pitch = 0, rounds = 2, channels = 1, deep = rounds >= 3, useWasm = true) {
  const matches = matchTable(data, pitch, channels, deep, useWasm);
  const initial = greedy(data, matches);
  let blocks = split(initial);
  let best = pack(data, initial, blocks);
  let repeats = null;
  for (let i = 0; i < rounds; i++) {
    const tokens = parse(data, matches, blocks, channels, repeats, deep && i >= 2 && i % 2 === 0, useWasm);
    if (deep && i === 1 && rounds > 2) repeats = frequentMatches(data, tokens, channels);
    blocks = split(tokens, deep && i >= 1 ? 768 : 1024);
    const stream = pack(data, tokens, blocks);
    if (best.length > stream.length) best = stream;
    if ((i >= 1 && (i <= 3 || (i & 1) === 1)) || rounds === 1) {
      const finer = split(tokens, deep ? 448 : 576);
      const polished = polishBlocks(tokens, finer);
      const alternative = pack(data, tokens, polished);
      if (best.length > alternative.length) best = alternative;
      if (i >= 1 && finer.length >= 2) {
        const refined = polishBlocks(tokens, refineBlocks(tokens, finer));
        const alternative = pack(data, tokens, refined);
        if (best.length > alternative.length) best = alternative;
      }
    }
  }
  return best;
}

export function mixDeflateBands(choices, pitch, channels, band = 60) {
  const height = choices[0].length / pitch;
  const mixed = Buffer.allocUnsafe(choices[0].length);
  for (let row = 0; row < height; row += band) {
    const end = Math.min(height, row + band);
    const rows = Math.min(end - row, 8);
    const at = row + Math.floor((end - row - rows) / 2);
    const sample = (raw) => raw.subarray(at * pitch, (at + rows) * pitch);
    let alternative;
    let smallest = Infinity;
    for (const raw of choices.slice(1)) {
      const bytes = deflateRawSync(sample(raw), { level: 5, memLevel: 7 }).length;
      if (bytes < smallest) {
        smallest = bytes;
        alternative = raw;
      }
    }
    let selected = choices[0];
    if (alternative) {
      const base = sample(selected);
      const next = sample(alternative);
      if (!base.equals(next) &&
          optimizeDeflate(next, pitch, 1, channels).length < optimizeDeflate(base, pitch, 1, channels).length) {
        selected = alternative;
      }
    }
    mixed.set(selected.subarray(row * pitch, end * pitch), row * pitch);
  }
  return mixed;
}
