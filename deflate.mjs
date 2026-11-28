const lengthBase = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const lengthExtra = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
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

function matchTable(data) {
  const n = data.length;
  const words = new Uint32Array(n + 3);
  const run = new Uint16Array(n + 1);
  const links = new Int32Array(n);
  const heads = new Int32Array(1 << 17).fill(-1);
  const innerRun = new Int32Array(1 << 17).fill(-1);
  const capacity = 2 * n;
  const lengths = new Uint16Array(capacity);
  const distances = new Uint16Array(capacity);
  for (let p = n - 1; p >= 0; p--) {
    words[p] = (words[p + 1] << 8) | data[p];
    run[p] = data[p] === data[p + 1] ? Math.min(258, run[p + 1] + 1) : 1;
  }
  for (let p = 0; p + 2 < n; p++) {
    const triple = words[p] & 0xffffff;
    const h = (Math.imul(triple, 0x1e35a7bd) >>> 15);
    let q = heads[h];
    links[p] = q;
    heads[h] = p;
    const max = Math.min(258, n - p);
    const low = Math.max(0, p - 32768);
    const same = run[p];
    let nearLength = 2;
    let bestLength = 2;
    let nearDistance = 0;
    let bestDistance = 0;
    if (same >= 3 && same < 258) {
      const runHash = (Math.imul(words[p + same - 1] ^ (same << 21), 0x1e35a7bd) >>> 15);
      const r = innerRun[runHash];
      innerRun[runHash] = p;
      if (r >= low && run[r] === same && (words[r] & 0xff) === data[p]) {
        let l = same;
        while (l + 4 <= max && words[r + l] === words[p + l]) l += 4;
        while (l < max && data[r + l] === data[p + l]) l++;
        bestLength = l;
        bestDistance = p - r;
      }
    }
    for (let misses = 0; q >= low && misses < 28; misses++, q = links[q]) {
      if ((words[q] & 0xffffff) !== triple) continue;
      const distance = p - q;
      const target = distance <= 256 ? nearLength : bestLength;
      if (target >= max || data[q + target] !== data[p + target]) continue;
      let l = Math.max(3, Math.min(same, run[q], max));
      while (l + 4 <= max && words[q + l] === words[p + l]) l += 4;
      while (l < max && data[q + l] === data[p + l]) l++;
      if (distance <= 256 && l > nearLength) {
        nearLength = l;
        nearDistance = distance;
      }
      if (l > bestLength || (l === bestLength && distance < bestDistance)) {
        bestLength = l;
        bestDistance = distance;
      }
      if (l === max && (nearLength >= max || distance > 256)) break;
    }
    if (nearDistance !== 0 && nearDistance !== bestDistance) {
      lengths[p] = nearLength;
      distances[p] = nearDistance;
    }
    if (bestDistance !== 0) {
      lengths[n + p] = bestLength;
      distances[n + p] = bestDistance;
    }
  }
  return { lengths, distances };
}

function tree(frequencies, limit) {
  let minimum = 0;
  for (;;) {
    const heap = [];
    const nodes = frequencies.length;
    const weight = new Uint32Array(nodes * 2);
    const parent = new Uint16Array(nodes * 2);
    const lengths = new Uint8Array(nodes);
    const before = (a, b) => weight[a] < weight[b] || (weight[a] === weight[b] && a < b);
    const add = (id) => {
      let i = heap.length;
      heap.push(id);
      while (i > 0) {
        const p = (i - 1) >>> 1;
        if (!before(id, heap[p])) break;
        heap[i] = heap[p];
        i = p;
      }
      heap[i] = id;
    };
    const remove = () => {
      const root = heap[0];
      const last = heap.pop();
      if (!heap.length) return root;
      let i = 0;
      while (i * 2 + 1 < heap.length) {
        let c = i * 2 + 1;
        if (c + 1 < heap.length && before(heap[c + 1], heap[c])) c++;
        if (!before(heap[c], last)) break;
        heap[i] = heap[c];
        i = c;
      }
      heap[i] = last;
      return root;
    };
    for (let i = 0; i < nodes; i++) {
      if (!frequencies[i]) continue;
      weight[i] = Math.max(frequencies[i], minimum);
      add(i);
    }
    if (heap.length < 2) {
      lengths[heap[0] ?? 0] = 1;
      return lengths;
    }
    let top = nodes;
    while (heap.length > 1) {
      const a = remove();
      const b = remove();
      weight[top] = weight[a] + weight[b];
      parent[a] = top;
      parent[b] = top;
      add(top++);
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

function dynamic(litFrequency, distFrequency) {
  const lit = tree(litFrequency, 15);
  const dist = tree(distFrequency, 15);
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
  const cl = tree(count, 7);
  let nc = 19;
  while (nc > 4 && cl[clOrder[nc - 1]] === 0) nc--;
  let cost = 17 + nc * 3;
  for (const [symbol, , bits] of encoded) cost += cl[symbol] + bits;
  for (let i = 0; i < lit.length; i++) cost += lit[i] * litFrequency[i];
  for (let i = 0; i < dist.length; i++) cost += (dist[i] + distExtra(i)) * distFrequency[i];
  for (let i = 0; i < lengthExtra.length; i++) cost += lengthExtra[i] * litFrequency[257 + i];
  return { lit, dist, nl, nd, nc, cl, encoded, cost };
}

function parse(data, matches, blocks) {
  const { lengths, distances } = matches;
  const n = data.length;
  const cost = new Uint32Array(n + 1);
  const chosen = new Uint16Array(n);
  const chosenFar = new Uint8Array(n);
  const out = [];
  for (const { start, end, lit, dist } of blocks) {
    const literalCost = Uint8Array.from(lit, (v) => (v || 13) * 4);
    const lc = Uint8Array.from(lengthCode, (code) => ((lit[257 + code] || 12) + lengthExtra[code]) * 4);
    const dc = Uint8Array.from(distanceCode, (code) => ((dist[code] || 11) + distExtra(code)) * 4);
    cost[end] = 0;
    for (let p = end - 1; p >= start; p--) {
      let best = cost[p + 1] + literalCost[data[p]];
      let bestLength = 1;
      let far = 0;
      const remaining = end - p;
      for (let k = 0; k < 2; k++) {
        const at = k === 0 ? p : n + p;
        const max = Math.min(lengths[at], remaining);
        if (max < 3) continue;
        const d = dc[distances[at]];
        if (max >= 48) {
          const last = cost[p + max] + lc[max] + d;
          if (last < best) { best = last; bestLength = max; far = k; }
          for (let l = max - 1; l >= max - 4; l--) {
            const c = cost[p + l] + lc[l] + d;
            if (c < best) { best = c; bestLength = l; far = k; }
          }
          for (let l = 18; l < max - 4; l = l < 67 ? l + 16 : l + 32) {
            const c = cost[p + l] + lc[l] + d;
            if (c < best) { best = c; bestLength = l; far = k; }
          }
        }
        const exact = Math.min(max, max >= 48 ? 11 : 47);
        for (let l = 3; l <= exact; l++) {
          const c = cost[p + l] + lc[l] + d;
          if (c < best) { best = c; bestLength = l; far = k; }
        }
      }
      cost[p] = best;
      chosen[p] = bestLength;
      chosenFar[p] = far;
    }
    for (let p = start; p < end;) {
      const m = chosen[p];
      out.push(m === 1 ? data[p] : (m << 16) | distances[p + (chosenFar[p] ? n : 0)]);
      p += m;
    }
  }
  return out;
}

function split(tokens) {
  const window = 1024;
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
    for (let end = start + 1; end <= Math.min(windows, start + 20); end++) {
      const { litFreq, distFreq } = segments[end - 1];
      for (let k = 0; k < lf.length; k++) lf[k] += litFreq[k];
      for (let k = 0; k < df.length; k++) df[k] += distFreq[k];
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
    blocks.push({
      start: offsets[start], end: offsets[end],
      low: start * window, high: Math.min(tokens.length, end * window),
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

export function optimizeDeflate(data, rounds = 2) {
  const matches = matchTable(data);
  let blocks = [{
    start: 0, end: data.length,
    lit: new Uint8Array(286).fill(8),
    dist: new Uint8Array(30).fill(5),
  }];
  let best = null;
  for (let i = 0; i < rounds; i++) {
    const tokens = parse(data, matches, blocks);
    blocks = split(tokens);
    const stream = pack(data, tokens, blocks);
    if (!best || best.length > stream.length) best = stream;
  }
  return best;
}
