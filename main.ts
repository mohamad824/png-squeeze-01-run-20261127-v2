// main.ts — png-squeeze-01-run-20261127 entry v2
//
// One program, 8 screenshots (1280x720 RGBA, 8 bit). Writes each back losslessly
// as the smallest PNG it can, in 60 s total, deterministically.
//
// Method (written from first principles, no copied encoder):
//  * decode input PNG (own decoder, inflate via node zlib), reduce colour form
//    (palette <=256 colours, grey / grey+alpha, RGB / RGBA),
//  * choose the per-row PNG filter with a beam search whose step cost is the
//    true incremental greedy-LZ77 bit cost of that row after the rows before it,
//  * compress the filtered bytes with an optimal-parsing DEFLATE (dynamic
//    programming shortest path over LZ77 parses, true bit costs under the
//    current Huffman lengths, iterated a fixed number of times), trying fixed
//    and dynamic Huffman blocks and keeping the smaller,
//  * fall back per image to node zlib level 9 on the same filtered bytes
//    whenever that is smaller (verified by re-inflating), so v2 never loses
//    to the zlib path on any image.
// Budgets are fixed counts / sizes only. No clock, no randomness, no network,
// no file reads outside /input, /output, /tmp, /bot.
//
// Pure JavaScript in a .ts file (no TS-only syntax), Node 22 stdlib only.

import { readFileSync, writeFileSync, mkdirSync } from 'node:fs';
import { inflateSync, deflateSync } from 'node:zlib';
import { join } from 'node:path';

const IDS = ['i001', 'i002', 'i003', 'i004', 'i005', 'i006', 'i007', 'i008'];
const WIDTH = 1280;
const HEIGHT = 720;
const MAX_MATCH = 258;
const WINDOW = 32768;
const HASH_BITS = 15;
const HASH_SIZE = 1 << HASH_BITS;

// ---------------------------------------------------------------- CRC32 / Adler32
const CRC_TABLE = new Int32Array(256);
for (let n = 0; n < 256; n++) {
  let c = n;
  for (let k = 0; k < 8; k++) c = (c & 1) ? (0xEDB88320 ^ (c >>> 1)) : (c >>> 1);
  CRC_TABLE[n] = c;
}
function crc32(buf, start, end) {
  let c = 0xFFFFFFFF;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ buf[i]) & 0xFF] ^ (c >>> 8);
  return (c ^ 0xFFFFFFFF) >>> 0;
}
function adler32(buf) {
  let a = 1, b = 0;
  const MOD = 65521;
  let i = 0;
  const n = buf.length;
  while (i < n) {
    const chunk = Math.min(n - i, 5552);
    for (let j = 0; j < chunk; j++) { a += buf[i++]; b += a; }
    a %= MOD; b %= MOD;
  }
  return ((b << 16) | a) >>> 0;
}

// ---------------------------------------------------------------- DEFLATE tables (RFC 1951)
const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];

const LEN_CODE = new Uint16Array(259);     // length -> code 257..285 (needs >8 bits)
const LEN_CODE_EXTRA = new Uint8Array(259);
for (let c = 0; c < 29; c++) {
  const base = LEN_BASE[c], span = 1 << LEN_EXTRA[c];
  for (let l = base; l < base + span && l <= 258; l++) { LEN_CODE[l] = 257 + c; LEN_CODE_EXTRA[l] = LEN_EXTRA[c]; }
}
LEN_CODE[258] = 285; LEN_CODE_EXTRA[258] = 0;
const DIST_CODE = new Uint8Array(32769);   // distance -> code 0..29
const DIST_CODE_EXTRA = new Uint8Array(32769);
for (let c = 0; c < 30; c++) {
  const base = DIST_BASE[c], span = 1 << DIST_EXTRA[c];
  for (let d = base; d < base + span && d <= 32768; d++) { DIST_CODE[d] = c; DIST_CODE_EXTRA[d] = DIST_EXTRA[c]; }
}

// Fixed Huffman lengths.
const FIXED_LIT_LEN = new Uint8Array(288);
for (let i = 0; i < 288; i++) FIXED_LIT_LEN[i] = (i < 144) ? 8 : (i < 256) ? 9 : (i < 280) ? 7 : 8;
const FIXED_DIST_LEN = new Uint8Array(30).fill(5);

// Fixed bit costs (used by the filter estimator and as iteration-0 costs).
const FIXED_LEN_COST = new Float64Array(259);
for (let l = 3; l <= 258; l++) FIXED_LEN_COST[l] = FIXED_LIT_LEN[LEN_CODE[l]] + LEN_CODE_EXTRA[l];
const FIXED_DIST_COST = new Float64Array(32769);
for (let d = 1; d <= 32768; d++) FIXED_DIST_COST[d] = 5 + DIST_CODE_EXTRA[d];

// Candidate match lengths for the DP, by longest-match length.
// Short lengths are all tried (they steer the parse onto good positions);
// long lengths are sampled at code boundaries plus the maximum itself.
const CAND_LEN = new Array(259);
for (let L = 0; L <= 258; L++) {
  const s = [];
  if (L >= 3) {
    const hi = Math.min(L, 10);
    for (let l = 3; l <= hi; l++) s.push(l);
    const extra = [12, 16, 24, 32, 48, 64, 96, 128, 192, 258];
    for (const l of extra) if (l > 10 && l < L) s.push(l);
    if (L > 10) s.push(L);
  }
  CAND_LEN[L] = s;
}
// Shorter candidate set for the second (closest-distance) match.
const CAND_LEN2 = new Array(259);
for (let L = 0; L <= 258; L++) {
  const s = [];
  if (L >= 3) {
    for (const l of [3, 4, 5, 6, 8, 10, 12, 16, 24, 32, 48, 64, 96, 128, 192, 258]) {
      if (l <= L) s.push(l);
    }
    if (s[s.length - 1] !== L) s.push(L);
  }
  CAND_LEN2[L] = s;
}

// ---------------------------------------------------------------- Bit writer (LSB-first stream)
class BitWriter {
  constructor(capacity) {
    this.buf = new Uint8Array(Math.max(1024, capacity));
    this.pos = 0;
    this.bitbuf = 0;
    this.bitcnt = 0;
  }
  grow(need) {
    if (this.pos + need + 8 > this.buf.length) {
      const nb = new Uint8Array(Math.max(this.buf.length * 2, this.pos + need + 1024));
      nb.set(this.buf.subarray(0, this.pos));
      this.buf = nb;
    }
  }
  // Write the low `len` bits of `value`, LSB first (header fields, extra bits).
  putBits(value, len) {
    this.bitbuf |= (value << this.bitcnt);
    this.bitcnt += len;
    while (this.bitcnt >= 8) {
      this.grow(1);
      this.buf[this.pos++] = this.bitbuf & 0xFF;
      this.bitbuf >>>= 8;
      this.bitcnt -= 8;
    }
  }
  // Write a Huffman code given its bit-reversed form (see buildCodes).
  putCode(revCode, len) { this.putBits(revCode, len); }
  alignByte() {
    if (this.bitcnt > 0) {
      this.grow(1);
      this.buf[this.pos++] = this.bitbuf & 0xFF;
      this.bitbuf = 0; this.bitcnt = 0;
    }
  }
  bytes() { return this.buf.subarray(0, this.pos); }
}

// ---------------------------------------------------------------- Huffman lengths (length-limited)
function huffmanLengths(freq, maxLen) {
  const n = freq.length;
  const lengths = new Uint8Array(n);
  let syms = [];
  for (let s = 0; s < n; s++) if (freq[s] > 0) syms.push(s);
  if (syms.length === 0) return lengths;
  if (syms.length === 1) { lengths[syms[0]] = 1; return lengths; }
  // Binary heap of node indices, ordered by (freq, insertion order) for determinism.
  const nf = [];      // node freq
  const nl = [];      // node left child (-1 leaf)
  const nr = [];      // node right child
  const ns = [];      // node symbol (-1 internal)
  const leafNode = new Int32Array(n).fill(-1); // symbol -> leaf node index
  for (const s of syms) { leafNode[s] = nf.length; nf.push(freq[s]); nl.push(-1); nr.push(-1); ns.push(s); }
  const heap = [];
  const less = (a, b) => (nf[a] !== nf[b]) ? nf[a] < nf[b] : a < b;
  const heapPush = (x) => {
    heap.push(x);
    let i = heap.length - 1;
    while (i > 0) {
      const p = (i - 1) >> 1;
      if (!less(heap[i], heap[p])) break;
      const t = heap[i]; heap[i] = heap[p]; heap[p] = t;
      i = p;
    }
  };
  for (let i = 0; i < nf.length; i++) heapPush(i);
  const heapPop = () => {
    const top = heap[0];
    const last = heap.pop();
    if (heap.length > 0) {
      heap[0] = last;
      let i = 0;
      for (;;) {
        const l = i * 2 + 1, r = l + 1;
        let m = i;
        if (l < heap.length && less(heap[l], heap[m])) m = l;
        if (r < heap.length && less(heap[r], heap[m])) m = r;
        if (m === i) break;
        const t = heap[i]; heap[i] = heap[m]; heap[m] = t;
        i = m;
      }
    }
    return top;
  };
  while (heap.length > 1) {
    const a = heapPop(), b = heapPop();
    const id = nf.length;
    nf.push(nf[a] + nf[b]); nl.push(a); nr.push(b); ns.push(-1);
    heapPush(id);
  }
  const root = heap[0];
  // Depths via stack.
  const depth = new Int32Array(nf.length);
  const stack = [root];
  depth[root] = 0;
  while (stack.length) {
    const u = stack.pop();
    if (nl[u] >= 0) {
      depth[nl[u]] = depth[u] + 1; depth[nr[u]] = depth[u] + 1;
      stack.push(nl[u]); stack.push(nr[u]);
    }
  }
  // Cap at maxLen, count lengths, fix Kraft overflow in exact integer units.
  const blCount = new Int32Array(maxLen + 1);
  for (const s of syms) {
    let d = depth[leafNode[s]];
    if (d > maxLen) d = maxLen;
    if (d < 1) d = 1;
    lengths[s] = d;
    blCount[d]++;
  }
  // Kraft numerator in units of 2^-maxLen; valid iff <= 2^maxLen.
  let kraft = 0;
  for (let d = 1; d <= maxLen; d++) kraft += blCount[d] * (1 << (maxLen - d));
  const limit = 1 << maxLen;
  while (kraft > limit) {
    let m = maxLen - 1;
    while (m > 0 && blCount[m] === 0) m--;
    if (m <= 0) break; // cannot happen for n <= 2^maxLen; guard anyway
    blCount[m]--; blCount[m + 1] += 2; blCount[maxLen]--;
    kraft -= 1;
  }
  // Reassign: shortest lengths to the most frequent symbols.
  syms.sort((a, b) => (freq[b] - freq[a]) || (a - b));
  const lenList = [];
  for (let d = 1; d <= maxLen; d++) for (let k = 0; k < blCount[d]; k++) lenList.push(d);
  for (let i = 0; i < syms.length; i++) lengths[syms[i]] = lenList[i] || 1;
  return lengths;
}

// Canonical codes from lengths; also bit-reversed codes for the LSB-first writer.
function buildCodes(lengths) {
  const n = lengths.length;
  let maxLen = 0;
  for (const l of lengths) if (l > maxLen) maxLen = l;
  const blCount = new Int32Array(maxLen + 1);
  for (const l of lengths) if (l) blCount[l]++;
  const nextCode = new Int32Array(maxLen + 1);
  let code = 0;
  for (let bits = 1; bits <= maxLen; bits++) {
    code = (code + blCount[bits - 1]) << 1;
    nextCode[bits] = code;
  }
  const codes = new Uint32Array(n);
  const rev = new Uint32Array(n);
  for (let s = 0; s < n; s++) {
    const l = lengths[s];
    if (!l) continue;
    const c = nextCode[l]++;
    codes[s] = c;
    let r = 0;
    for (let i = 0; i < l; i++) r = (r << 1) | ((c >> i) & 1);
    rev[s] = r;
  }
  return { codes, rev, maxLen };
}

// ---------------------------------------------------------------- PNG decode (input)
function decodePng(path) {
  const b = readFileSync(path);
  if (b.length < 8 || b[0] !== 0x89 || b[1] !== 0x50 || b[2] !== 0x4E || b[3] !== 0x47) {
    throw new Error('not a PNG: ' + path);
  }
  let pos = 8;
  let width = 0, height = 0, bitDepth = 0, colorType = 0, interlace = 0;
  let plte = null, trns = null;
  const idatParts = [];
  while (pos + 8 <= b.length) {
    const len = b.readUInt32BE(pos);
    const type = b.toString('ascii', pos + 4, pos + 8);
    const data = b.subarray(pos + 8, pos + 8 + len);
    if (type === 'IHDR') {
      width = data.readUInt32BE(0); height = data.readUInt32BE(4);
      bitDepth = data[8]; colorType = data[9]; interlace = data[12];
    } else if (type === 'PLTE') {
      plte = data;
    } else if (type === 'tRNS') {
      trns = data;
    } else if (type === 'IDAT') {
      idatParts.push(data);
    } else if (type === 'IEND') {
      break;
    }
    pos += 12 + len;
  }
  if (bitDepth !== 8 || interlace !== 0) throw new Error('unsupported PNG (bitDepth/interlace)');
  const ch = colorType === 6 ? 4 : colorType === 2 ? 3 : colorType === 4 ? 2 : colorType === 0 ? 1 : colorType === 3 ? 1 : 0;
  if (ch === 0) throw new Error('unsupported colour type ' + colorType);
  const raw = inflateSync(Buffer.concat(idatParts));
  const stride = width * ch;
  const rgba = new Uint8Array(width * height * 4);
  const prev = new Uint8Array(stride);
  let p = 0;
  for (let y = 0; y < height; y++) {
    const f = raw[p++];
    const cur = new Uint8Array(stride);
    for (let x = 0; x < stride; x++) {
      const a = x >= ch ? cur[x - ch] : 0;
      const bb = prev[x];
      const c = x >= ch ? prev[x - ch] : 0;
      let v = raw[p + x];
      if (f === 1) v = (v + a) & 255;
      else if (f === 2) v = (v + bb) & 255;
      else if (f === 3) v = (v + ((a + bb) >> 1)) & 255;
      else if (f === 4) {
        const pa = Math.abs(bb - c), pb = Math.abs(a - c), pc = Math.abs(a + bb - 2 * c);
        v = (v + ((pa <= pb && pa <= pc) ? a : (pb <= pc ? bb : c))) & 255;
      }
      cur[x] = v;
    }
    p += stride;
    for (let x = 0; x < width; x++) {
      const o = (y * width + x) * 4;
      if (colorType === 6) {
        rgba[o] = cur[x * 4]; rgba[o + 1] = cur[x * 4 + 1]; rgba[o + 2] = cur[x * 4 + 2]; rgba[o + 3] = cur[x * 4 + 3];
      } else if (colorType === 2) {
        rgba[o] = cur[x * 3]; rgba[o + 1] = cur[x * 3 + 1]; rgba[o + 2] = cur[x * 3 + 2]; rgba[o + 3] = 255;
      } else if (colorType === 0) {
        rgba[o] = rgba[o + 1] = rgba[o + 2] = cur[x]; rgba[o + 3] = 255;
      } else if (colorType === 4) {
        rgba[o] = rgba[o + 1] = rgba[o + 2] = cur[x * 2]; rgba[o + 3] = cur[x * 2 + 1];
      } else { // palette
        const idx = cur[x];
        rgba[o] = plte[idx * 3]; rgba[o + 1] = plte[idx * 3 + 1]; rgba[o + 2] = plte[idx * 3 + 2];
        rgba[o + 3] = (trns && idx < trns.length) ? trns[idx] : 255;
      }
    }
    prev.set(cur);
  }
  return { width, height, rgba };
}

// ---------------------------------------------------------------- Colour-form reduction
// Returns { colorType, bpp, rowLen, rawRows, palette, trns }
// rawRows: Uint8Array(height * rowLen) of per-pixel bytes (no filter byte).
function reduceColour(rgba, width, height) {
  const npix = width * height;
  const seen = new Set();
  let allGrey = true, allOpaque = true;
  let overflow = false;
  for (let i = 0; i < rgba.length; i += 4) {
    const r = rgba[i], g = rgba[i + 1], bl = rgba[i + 2], a = rgba[i + 3];
    if (r !== g || g !== bl) allGrey = false;
    if (a !== 255) allOpaque = false;
    if (!overflow) {
      seen.add((r << 24) | (g << 16) | (bl << 8) | a);
      if (seen.size > 256) overflow = true;
    }
  }
  let colorType, bpp, rowLen;
  let palette = null, trns = null;
  if (allGrey && allOpaque) {
    // Grey beats palette here: same 1 byte/px stream, but no PLTE chunk
    // (up to ~780 bytes) and the grey values are the natural bytes.
    colorType = 0; bpp = 1; rowLen = width;
    const rawRows = new Uint8Array(npix);
    for (let i = 0; i < npix; i++) rawRows[i] = rgba[i * 4];
    return { colorType, bpp, rowLen, rawRows, palette: null, trns: null };
  }
  if (!overflow) {
    // Palette. Order entries by luminance so neighbouring indices are close
    // in value (helps the Sub filter and the literal costs).
    const cols = [];
    for (const key of seen) {
      cols.push([(key >>> 24) & 255, (key >>> 16) & 255, (key >>> 8) & 255, key & 255]);
    }
    cols.sort((p, q) => {
      const lp = p[0] * 3 + p[1] * 6 + p[2];
      const lq = q[0] * 3 + q[1] * 6 + q[2];
      if (lp !== lq) return lp - lq;
      if (p[0] !== q[0]) return p[0] - q[0];
      if (p[1] !== q[1]) return p[1] - q[1];
      if (p[2] !== q[2]) return p[2] - q[2];
      return p[3] - q[3];
    });
    const indexOf = new Map();
    palette = new Uint8Array(cols.length * 3);
    const alphas = new Uint8Array(cols.length);
    let needTrns = false;
    for (let i = 0; i < cols.length; i++) {
      const c = cols[i];
      indexOf.set((c[0] << 24) | (c[1] << 16) | (c[2] << 8) | c[3], i);
      palette[i * 3] = c[0]; palette[i * 3 + 1] = c[1]; palette[i * 3 + 2] = c[2];
      alphas[i] = c[3];
      if (c[3] !== 255) needTrns = true;
    }
    if (needTrns) {
      let last = cols.length - 1;
      while (last > 0 && alphas[last] === 255) last--;
      trns = alphas.subarray(0, last + 1);
    }
    colorType = 3; bpp = 1; rowLen = width;
    const rawRows = new Uint8Array(npix);
    for (let i = 0; i < npix; i++) {
      rawRows[i] = indexOf.get((rgba[i * 4] << 24) | (rgba[i * 4 + 1] << 16) | (rgba[i * 4 + 2] << 8) | rgba[i * 4 + 3]);
    }
    return { colorType, bpp, rowLen, rawRows, palette, trns };
  }
  if (allGrey) {
    colorType = 4; bpp = 2; rowLen = width * 2;
    const rawRows = new Uint8Array(npix * 2);
    for (let i = 0; i < npix; i++) { rawRows[i * 2] = rgba[i * 4]; rawRows[i * 2 + 1] = rgba[i * 4 + 3]; }
    return { colorType, bpp, rowLen, rawRows, palette: null, trns: null };
  }
  if (allOpaque) {
    colorType = 2; bpp = 3; rowLen = width * 3;
    const rawRows = new Uint8Array(npix * 3);
    for (let i = 0; i < npix; i++) {
      rawRows[i * 3] = rgba[i * 4]; rawRows[i * 3 + 1] = rgba[i * 4 + 1]; rawRows[i * 3 + 2] = rgba[i * 4 + 2];
    }
    return { colorType, bpp, rowLen, rawRows, palette: null, trns: null };
  }
  colorType = 6; bpp = 4; rowLen = width * 4;
  const rawRows = new Uint8Array(npix * 4);
  rawRows.set(rgba);
  return { colorType, bpp, rowLen, rawRows, palette: null, trns: null };
}

// ---------------------------------------------------------------- PNG filters
// Write one filtered row (filter byte + rowLen bytes) into out at outOff.
// raw: rawRows buffer; rawOff: offset of this row; prevOff: offset of the row
// above, or -1 for the first row (above = zeros).
function filterRowInto(out, outOff, raw, rawOff, prevOff, rowLen, bpp, filter) {
  out[outOff] = filter;
  const o = outOff + 1;
  if (filter === 0) {
    out.set(raw.subarray(rawOff, rawOff + rowLen), o);
    return;
  }
  if (filter === 1) {
    for (let x = 0; x < rowLen; x++) {
      out[o + x] = (raw[rawOff + x] - (x >= bpp ? raw[rawOff + x - bpp] : 0)) & 255;
    }
    return;
  }
  if (filter === 2) {
    if (prevOff < 0) { out.set(raw.subarray(rawOff, rawOff + rowLen), o); return; }
    for (let x = 0; x < rowLen; x++) out[o + x] = (raw[rawOff + x] - raw[prevOff + x]) & 255;
    return;
  }
  if (filter === 3) {
    for (let x = 0; x < rowLen; x++) {
      const a = x >= bpp ? raw[rawOff + x - bpp] : 0;
      const bb = prevOff < 0 ? 0 : raw[prevOff + x];
      out[o + x] = (raw[rawOff + x] - ((a + bb) >> 1)) & 255;
    }
    return;
  }
  // Paeth
  for (let x = 0; x < rowLen; x++) {
    const a = x >= bpp ? raw[rawOff + x - bpp] : 0;
    const bb = prevOff < 0 ? 0 : raw[prevOff + x];
    const c = (prevOff < 0 || x < bpp) ? 0 : raw[prevOff + x - bpp];
    const p = a + bb - c;
    const pa = Math.abs(p - a), pb = Math.abs(p - bb), pc = Math.abs(p - c);
    const pr = (pa <= pb && pa <= pc) ? a : (pb <= pc ? bb : c);
    out[o + x] = (raw[rawOff + x] - pr) & 255;
  }
}

// ---------------------------------------------------------------- Filter choice: beam search
// Step cost = true incremental greedy-LZ77 bit cost of the row (filter byte
// included) after the previous filtered row(s), under fixed-Huffman bit costs.
// A row's filter changes the bytes that later rows can match against, so a
// per-row greedy choice is myopic; the beam keeps several partial filter
// sequences alive and scores them by their accumulated real cost.
const EST_HASH_BITS = 13;
const EST_HASH_SIZE = 1 << EST_HASH_BITS;
function estHash(b0, b1, b2) {
  return (Math.imul(((b0 << 16) | (b1 << 8) | b2), 2654435761) >>> (32 - EST_HASH_BITS)) & (EST_HASH_SIZE - 1);
}
function buildEstHash(hist, histLen) {
  const H = new Int32Array(EST_HASH_SIZE).fill(-1);
  for (let i = 0; i + 2 < histLen; i++) H[estHash(hist[i], hist[i + 1], hist[i + 2])] = i;
  return H;
}
// Greedy LZ77 bit cost of the filt portion of scratch.
// scratch[0..histLen) = history (previous filtered row), scratch[histLen..histLen+rowBytes) = candidate row.
// Hhist: hash table over the history (positions 0..histLen-1). A copy is made
// per call so within-row matches can be inserted as the scan proceeds.
function estimateRowCost(scratch, histLen, rowBytes, Hhist) {
  const H = Hhist.slice();
  const end = histLen + rowBytes;
  const ps = new Float64Array(rowBytes + 1);
  for (let k = 0; k < rowBytes; k++) ps[k + 1] = ps[k] + FIXED_LIT_LEN[scratch[histLen + k]];
  const maxLen = Math.min(64, rowBytes);
  let cost = 0;
  let p = histLen;
  while (p < end) {
    let bestLen = 0, bestDist = 0;
    if (p + 2 < end) {
      const h = estHash(scratch[p], scratch[p + 1], scratch[p + 2]);
      const q = H[h];
      if (q >= 0 && p - q <= WINDOW) {
        const cap = Math.min(maxLen, end - p);
        let len = 0;
        while (len < cap && scratch[q + len] === scratch[p + len]) len++;
        if (len >= 3) { bestLen = len; bestDist = p - q; }
      }
      H[h] = p;
    }
    if (bestLen >= 3) {
      const litSum = ps[p - histLen + bestLen] - ps[p - histLen];
      const mc = FIXED_LEN_COST[bestLen] + FIXED_DIST_COST[bestDist];
      if (mc < litSum) {
        cost += mc;
        for (let k = 1; k < bestLen; k++) {
          const pp = p + k;
          if (pp + 2 < end) H[estHash(scratch[pp], scratch[pp + 1], scratch[pp + 2])] = pp;
        }
        p += bestLen;
        continue;
      }
    }
    cost += FIXED_LIT_LEN[scratch[p]];
    p++;
  }
  return cost;
}

function chooseFilters(rawRows, height, rowLen, bpp) {
  const rowBytes = 1 + rowLen;
  const beamW = rowLen <= 1280 ? 3 : 2;
  // Beam item: filters so far, accumulated estimated bits, last filtered row.
  let beam = [{ filters: new Uint8Array(height), cost: 0, hist: new Uint8Array(rowBytes), histValid: false }];
  const filt = new Uint8Array(rowBytes);
  const scratch = new Uint8Array(2 * rowBytes);
  for (let r = 0; r < height; r++) {
    const rawOff = r * rowLen;
    const prevOff = r === 0 ? -1 : (r - 1) * rowLen;
    const cands = [];
    for (let bi = 0; bi < beam.length; bi++) {
      const item = beam[bi];
      const effHistLen = item.histValid ? rowBytes : 0;
      if (effHistLen) scratch.set(item.hist.subarray(0, effHistLen), 0);
      const Hhist = buildEstHash(scratch, effHistLen);
      for (let f = 0; f < 5; f++) {
        filterRowInto(filt, 0, rawRows, rawOff, prevOff, rowLen, bpp, f);
        scratch.set(filt, effHistLen);
        const c = estimateRowCost(scratch, effHistLen, rowBytes, Hhist);
        cands.push({ cost: item.cost + c, bi, f, filt: filt.slice() });
      }
    }
    cands.sort((a, b) => (a.cost - b.cost) || (a.bi - b.bi) || (a.f - b.f));
    const next = [];
    const keep = Math.min(beamW, cands.length);
    for (let k = 0; k < keep; k++) {
      const cc = cands[k];
      const parent = beam[cc.bi];
      const nf = new Uint8Array(height);
      nf.set(parent.filters.subarray(0, r));
      nf[r] = cc.f;
      const nh = new Uint8Array(rowBytes);
      nh.set(cc.filt, 0);
      next.push({ filters: nf, cost: cc.cost, hist: nh, histValid: true });
    }
    beam = next;
  }
  return beam[0].filters;
}

// Build the full filtered stream from raw rows + chosen filters.
function buildFiltered(rawRows, filters, height, rowLen, bpp) {
  const rowBytes = 1 + rowLen;
  const out = new Uint8Array(height * rowBytes);
  for (let r = 0; r < height; r++) {
    filterRowInto(out, r * rowBytes, rawRows, r * rowLen, r === 0 ? -1 : (r - 1) * rowLen, rowLen, bpp, filters[r]);
  }
  return out;
}

// ---------------------------------------------------------------- Optimal-parsing DEFLATE
function hash3(data, i) {
  return (Math.imul(((data[i] << 16) | (data[i + 1] << 8) | data[i + 2]), 2654435761) >>> (32 - HASH_BITS)) & (HASH_SIZE - 1);
}
function matchLenAt(data, q, i, cap) {
  let len = 0;
  while (len < cap && data[q + len] === data[i + len]) len++;
  return len;
}

// One pass over the stream: for every position, the longest match (tie: smallest
// distance) and the closest match of length >= 3 (tie: longest). The longest
// match is independent of any cost model, so it is computed once and reused by
// every DP iteration. Positions inside a long match inherit the match of the
// position before them (shifted by one), which makes flat regions O(1) each.
function findMatches(data) {
  const n = data.length;
  const len1 = new Uint16Array(n);
  const dist1 = new Uint16Array(n);
  const len2 = new Uint16Array(n);
  const dist2 = new Uint16Array(n);
  const head = new Int32Array(HASH_SIZE).fill(-1);
  const prev = new Int32Array(n);
  // The chain walk always runs, seeded with the inherited match: the
  // quick-reject (a candidate must agree at byte bestLen to beat it) keeps
  // it cheap, and skipping the walk whenever the inherited match was long
  // systematically under-reported match lengths by ~90 bytes on these
  // screenshots (avg found 141 vs true 232), which starved the DP.
  const maxChain = n > 1000000 ? 32 : 64;
  const goodEnough = MAX_MATCH;
  let prevLen = 0, prevDist = 0;
  for (let i = 0; i < n; i++) {
    let bestLen = 0, bestDist = 0, closeLen = 0, closeDist = 0;
    if (prevLen > 1) {
      const L = Math.min(prevLen - 1, MAX_MATCH, n - i);
      if (L >= 3) { bestLen = L; bestDist = prevDist; closeLen = L; closeDist = prevDist; }
    }
    if (i + 2 < n) {
      const h = hash3(data, i);
      let q = head[h];
      const maxLenHere = Math.min(MAX_MATCH, n - i);
      {
        let steps = 0;
        while (q >= 0 && steps < maxChain) {
          const d = i - q;
          if (d > WINDOW) break;
          let len = -1;
          // Closest tracker: chain entries arrive in increasing distance, so
          // the first entry with a real match is the closest one.
          if (closeDist === 0 || d < closeDist) {
            len = matchLenAt(data, q, i, maxLenHere);
            if (len >= 3) { closeLen = len; closeDist = d; }
          }
          if (bestLen < maxLenHere) {
            if (len < 0) {
              // Quick reject: a match longer than bestLen must agree at byte bestLen.
              if (data[q + bestLen] === data[i + bestLen]) len = matchLenAt(data, q, i, maxLenHere);
            }
            if (len >= 3 && len > bestLen) {
              bestLen = len; bestDist = d;
              if (len >= goodEnough) break;
            }
          }
          q = prev[q];
          steps++;
        }
      }
      prev[i] = head[h];
      head[h] = i;
    }
    len1[i] = bestLen; dist1[i] = bestDist;
    len2[i] = closeLen; dist2[i] = closeDist;
    prevLen = bestLen; prevDist = bestDist;
  }
  return { len1, dist1, len2, dist2 };
}

// Dynamic-programming shortest path over LZ77 parses of data[start..end).
// Costs are true bit costs under the current Huffman lengths. Returns the
// parse as packed ops: literal byte (0..255), or match
// 0x80000000 | (len << 16) | dist.
function dpParse(data, start, end, M, litCost, lenCost, distCost) {
  const m = end - start;
  const dp = new Float64Array(m + 1);
  const prevPos = new Int32Array(m + 1);
  const choiceLen = new Uint16Array(m + 1);
  const choiceDist = new Int32Array(m + 1);
  for (let i = 1; i <= m; i++) dp[i] = Infinity;
  dp[0] = 0;
  for (let i = 0; i < m; i++) {
    const base = dp[i];
    if (base === Infinity) continue;
    const gi = start + i;
    const lc = base + litCost[data[gi]];
    if (lc < dp[i + 1]) { dp[i + 1] = lc; prevPos[i + 1] = i; choiceLen[i + 1] = 0; }
    // A match may not run past the end of this block (the parse is per block).
    const maxL = end - gi;
    const L1 = M.len1[gi] < maxL ? M.len1[gi] : maxL;
    if (L1 >= 3) {
      const bb = base + distCost[M.dist1[gi]];
      const cl = CAND_LEN[L1];
      for (let k = 0; k < cl.length; k++) {
        const L = cl[k];
        const c2 = bb + lenCost[L];
        if (c2 < dp[i + L]) { dp[i + L] = c2; prevPos[i + L] = i; choiceLen[i + L] = L; choiceDist[i + L] = M.dist1[gi]; }
      }
    }
    const L2 = M.len2[gi] < maxL ? M.len2[gi] : maxL;
    if (L2 >= 3 && M.dist2[gi] !== M.dist1[gi]) {
      const bb = base + distCost[M.dist2[gi]];
      const cl = CAND_LEN2[L2];
      for (let k = 0; k < cl.length; k++) {
        const L = cl[k];
        const c2 = bb + lenCost[L];
        if (c2 < dp[i + L]) { dp[i + L] = c2; prevPos[i + L] = i; choiceLen[i + L] = L; choiceDist[i + L] = M.dist2[gi]; }
      }
    }
  }
  let cnt = 0;
  let p = m;
  while (p > 0) { cnt++; p = prevPos[p]; }
  const ops = new Int32Array(cnt);
  p = m;
  let idx = cnt;
  while (p > 0) {
    const pp = prevPos[p];
    const L = choiceLen[p];
    if (L === 0) ops[--idx] = data[start + pp];
    else ops[--idx] = (0x80000000 | (L << 16) | choiceDist[p]);
    p = pp;
  }
  return { ops, cost: dp[m] };
}

function countFreqs(ops) {
  const litFreq = new Uint32Array(288);
  const distFreq = new Uint32Array(30);
  for (let i = 0; i < ops.length; i++) {
    const u = ops[i] >>> 0;
    if ((u & 0x80000000) === 0) {
      litFreq[u]++;
    } else {
      const L = (u >>> 16) & 0x1FF;
      const D = u & 0xFFFF;
      litFreq[LEN_CODE[L]]++;
      distFreq[DIST_CODE[D]]++;
    }
  }
  litFreq[256]++; // end of block
  return { litFreq, distFreq };
}

function fillCosts(litLen, distLen, litCost, lenCost, distCost) {
  // A symbol absent from the current Huffman code has length 0, but using it
  // is NOT free: the next code must include it, at up to 15 bits. Costing it
  // at 0 makes the DP emit zero-cost literals and diverge (a flat 128 KB
  // block blew up 14x). Charge the maximum code length instead.
  for (let s = 0; s < 288; s++) litCost[s] = litLen[s] > 0 ? litLen[s] : 15;
  for (let l = 3; l <= 258; l++) {
    const c = litLen[LEN_CODE[l]];
    lenCost[l] = (c > 0 ? c : 15) + LEN_CODE_EXTRA[l];
  }
  for (let d = 1; d <= 32768; d++) {
    const c = distLen[DIST_CODE[d]];
    distCost[d] = (c > 0 ? c : 15) + DIST_CODE_EXTRA[d];
  }
}

// RLE of the literal+distance code lengths for a dynamic block header.
function rleLengths(lengths) {
  const items = [];
  let i = 0;
  const n = lengths.length;
  while (i < n) {
    const v = lengths[i];
    if (v === 0) {
      let run = 0;
      while (i + run < n && lengths[i + run] === 0) run++;
      let rem = run;
      while (rem >= 11) { const take = Math.min(rem, 138); items.push({ sym: 18, extra: take - 11, extraBits: 7 }); rem -= take; }
      if (rem >= 3) { items.push({ sym: 17, extra: rem - 3, extraBits: 3 }); rem = 0; }
      while (rem > 0) { items.push({ sym: 0, extra: 0, extraBits: 0 }); rem--; }
      i += run;
    } else {
      items.push({ sym: v, extra: 0, extraBits: 0 });
      i++;
      let run = 0;
      while (i + run < n && lengths[i + run] === v) run++;
      let rem = run;
      while (rem >= 3) { const take = Math.min(rem, 6); items.push({ sym: 16, extra: take - 3, extraBits: 2 }); rem -= take; }
      while (rem > 0) { items.push({ sym: v, extra: 0, extraBits: 0 }); rem--; }
      i += run;
    }
  }
  return items;
}
const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];

function dynamicHeaderInfo(litLen, distLen) {
  let hlit = 286;
  while (hlit > 257 && litLen[hlit - 1] === 0) hlit--;
  let hdist = 30;
  while (hdist > 1 && distLen[hdist - 1] === 0) hdist--;
  const lengths = new Uint8Array(hlit + hdist);
  lengths.set(litLen.subarray(0, hlit), 0);
  lengths.set(distLen.subarray(0, hdist), hlit);
  const items = rleLengths(lengths);
  const clFreq = new Uint32Array(19);
  for (const it of items) clFreq[it.sym]++;
  const clLen = huffmanLengths(clFreq, 7);
  let hclen = 19;
  while (hclen > 4 && clLen[CL_ORDER[hclen - 1]] === 0) hclen--;
  let headerBits = 5 + 5 + 4 + 3 * hclen;
  for (const it of items) headerBits += clLen[it.sym] + it.extraBits;
  return { hlit, hdist, hclen, clLen, items, headerBits };
}

function dataBits(ops, litLen, distLen, fixed) {
  let bits = 0;
  for (let i = 0; i < ops.length; i++) {
    const u = ops[i] >>> 0;
    if ((u & 0x80000000) === 0) {
      bits += fixed ? FIXED_LIT_LEN[u] : litLen[u];
    } else {
      const L = (u >>> 16) & 0x1FF;
      const D = u & 0xFFFF;
      if (fixed) bits += FIXED_LEN_COST[L] + FIXED_DIST_COST[D];
      else bits += litLen[LEN_CODE[L]] + LEN_CODE_EXTRA[L] + distLen[DIST_CODE[D]] + DIST_CODE_EXTRA[D];
    }
  }
  bits += fixed ? FIXED_LIT_LEN[256] : litLen[256];
  return bits;
}

function emitOps(bw, ops, litCodes, litLen, distCodes, distLen) {
  for (let i = 0; i < ops.length; i++) {
    const u = ops[i] >>> 0;
    if ((u & 0x80000000) === 0) {
      bw.putCode(litCodes.rev[u], litLen[u]);
    } else {
      const L = (u >>> 16) & 0x1FF;
      const D = u & 0xFFFF;
      const lc = LEN_CODE[L];
      bw.putCode(litCodes.rev[lc], litLen[lc]);
      if (LEN_CODE_EXTRA[L]) bw.putBits(L - LEN_BASE[lc - 257], LEN_CODE_EXTRA[L]);
      const dc = DIST_CODE[D];
      bw.putCode(distCodes.rev[dc], distLen[dc]);
      if (DIST_CODE_EXTRA[D]) bw.putBits(D - DIST_BASE[dc], DIST_CODE_EXTRA[D]);
    }
  }
  bw.putCode(litCodes.rev[256], litLen[256]);
}

// Encode one block: iterate DP + Huffman lengths a fixed number of times,
// then emit the smaller of a fixed-Huffman and a dynamic-Huffman block.
function encodeBlock(data, start, end, M, passes, bw, isFinal, costs) {
  const { litCost, lenCost, distCost } = costs;
  let litLen = FIXED_LIT_LEN;
  let distLen = FIXED_DIST_LEN;
  fillCosts(litLen, distLen, litCost, lenCost, distCost);
  let ops = null;
  for (let pass = 0; pass < passes; pass++) {
    const res = dpParse(data, start, end, M, litCost, lenCost, distCost);
    ops = res.ops;
    const { litFreq, distFreq } = countFreqs(ops);
    litLen = huffmanLengths(litFreq, 15);
    distLen = huffmanLengths(distFreq, 15);
    // A block with no matches still needs one distance code.
    let anyDist = false;
    for (let d = 0; d < 30; d++) if (distLen[d] > 0) { anyDist = true; break; }
    if (!anyDist) distLen[0] = 1;
    fillCosts(litLen, distLen, litCost, lenCost, distCost);
  }
  const fixedBits = 3 + dataBits(ops, null, null, true);
  const hdr = dynamicHeaderInfo(litLen, distLen);
  const dynBits = 3 + hdr.headerBits + dataBits(ops, litLen, distLen, false);
  if (fixedBits <= dynBits) {
    const litCodes = buildCodes(FIXED_LIT_LEN);
    const distCodes = buildCodes(FIXED_DIST_LEN);
    bw.putBits(isFinal ? 1 : 0, 1);
    bw.putBits(1, 2); // BTYPE 01 fixed
    emitOps(bw, ops, litCodes, FIXED_LIT_LEN, distCodes, FIXED_DIST_LEN);
  } else {
    const litCodes = buildCodes(litLen);
    const distCodes = buildCodes(distLen);
    const clCodes = buildCodes(hdr.clLen);
    bw.putBits(isFinal ? 1 : 0, 1);
    bw.putBits(2, 2); // BTYPE 10 dynamic
    bw.putBits(hdr.hlit - 257, 5);
    bw.putBits(hdr.hdist - 1, 5);
    bw.putBits(hdr.hclen - 4, 4);
    for (let k = 0; k < hdr.hclen; k++) bw.putBits(hdr.clLen[CL_ORDER[k]], 3);
    for (const it of hdr.items) {
      bw.putCode(clCodes.rev[it.sym], hdr.clLen[it.sym]);
      if (it.extraBits) bw.putBits(it.extra, it.extraBits);
    }
    emitOps(bw, ops, litCodes, litLen, distCodes, distLen);
  }
}

// Full optimal-parsing deflate of the filtered bytes -> one zlib stream.
function deflateOptimal(data, blockSize, passes) {
  const n = data.length;
  const M = findMatches(data);
  const costs = {
    litCost: new Float64Array(288),
    lenCost: new Float64Array(259),
    distCost: new Float64Array(32769),
  };
  const bw = new BitWriter(Math.floor(n * 0.85) + 4096);
  const nBlocks = Math.max(1, Math.ceil(n / blockSize));
  for (let b = 0; b < nBlocks; b++) {
    const start = b * blockSize;
    const end = Math.min(n, start + blockSize);
    encodeBlock(data, start, end, M, passes, bw, b === nBlocks - 1, costs);
  }
  bw.alignByte();
  const def = bw.bytes();
  const out = new Uint8Array(2 + def.length + 4);
  out[0] = 0x78; out[1] = 0x9C;
  out.set(def, 2);
  const ad = adler32(data);
  out[2 + def.length] = (ad >>> 24) & 255;
  out[2 + def.length + 1] = (ad >>> 16) & 255;
  out[2 + def.length + 2] = (ad >>> 8) & 255;
  out[2 + def.length + 3] = ad & 255;
  return out;
}

// ---------------------------------------------------------------- PNG encode (output)
function chunk(type, data) {
  const out = new Uint8Array(12 + data.length);
  out[0] = (data.length >>> 24) & 255; out[1] = (data.length >>> 16) & 255;
  out[2] = (data.length >>> 8) & 255; out[3] = data.length & 255;
  out[4] = type.charCodeAt(0); out[5] = type.charCodeAt(1);
  out[6] = type.charCodeAt(2); out[7] = type.charCodeAt(3);
  out.set(data, 8);
  const crc = crc32(out, 4, 8 + data.length);
  out[8 + data.length] = (crc >>> 24) & 255; out[9 + data.length] = (crc >>> 16) & 255;
  out[10 + data.length] = (crc >>> 8) & 255; out[11 + data.length] = crc & 255;
  return out;
}
function encodePng(width, height, colorType, bitDepth, palette, trns, zlibStream) {
  const ihdr = new Uint8Array(13);
  ihdr[0] = (width >>> 24) & 255; ihdr[1] = (width >>> 16) & 255;
  ihdr[2] = (width >>> 8) & 255; ihdr[3] = width & 255;
  ihdr[4] = (height >>> 24) & 255; ihdr[5] = (height >>> 16) & 255;
  ihdr[6] = (height >>> 8) & 255; ihdr[7] = height & 255;
  ihdr[8] = bitDepth; ihdr[9] = colorType; ihdr[10] = 0; ihdr[11] = 0; ihdr[12] = 0;
  const parts = [new Uint8Array([0x89, 0x50, 0x4E, 0x47, 0x0D, 0x0A, 0x1A, 0x0A])];
  parts.push(chunk('IHDR', ihdr));
  if (palette) parts.push(chunk('PLTE', palette));
  if (trns) parts.push(chunk('tRNS', trns));
  parts.push(chunk('IDAT', zlibStream));
  parts.push(chunk('IEND', new Uint8Array(0)));
  let total = 0;
  for (const p of parts) total += p.length;
  const out = new Uint8Array(total);
  let o = 0;
  for (const p of parts) { out.set(p, o); o += p.length; }
  return out;
}

// ---------------------------------------------------------------- Per-image pipeline
// Byte-wise equality for Uint8Array/Buffer (Uint8Array has no .equals).
function arraysEqual(a, b) {
  if (a.length !== b.length) return false;
  for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return false;
  return true;
}

function encodeImage(inputPath, outputPath) {
  const { width, height, rgba } = decodePng(inputPath);
  const { colorType, bpp, rowLen, rawRows, palette, trns } = reduceColour(rgba, width, height);
  // Filter candidates: the five uniform filters, plus the beam search on
  // small (1-byte/px) images, where it has won before. Rank them by their
  // REAL zlib size: the beam's estimator only sees one previous row, so it
  // systematically underrates filter None, whose wins come from matches to
  // rows further back (repeated UI rows, text lines). The ranking by actual
  // compressed size keeps whichever assignment truly wins.
  const candidates = [];
  if (rowLen <= 1280) candidates.push(chooseFilters(rawRows, height, rowLen, bpp));
  for (let f = 0; f < 5; f++) candidates.push(new Uint8Array(height).fill(f));
  let filtered = null;
  let bestRankLen = Infinity;
  for (const cand of candidates) {
    const f = buildFiltered(rawRows, cand, height, rowLen, bpp);
    const z = deflateSync(f, { level: 6 });
    if (z.length < bestRankLen) { bestRankLen = z.length; filtered = f; }
  }

  // Work budget by size (fixed counts, never the clock).
  const blockSize = 131072;
  const passes = 3;

  let best = null; // Uint8Array zlib stream
  try {
    const opt = deflateOptimal(filtered, blockSize, passes);
    // Verify the optimal stream re-inflates to exactly the filtered bytes.
    const back = inflateSync(opt);
    if (arraysEqual(back, filtered)) best = opt;
  } catch (e) {
    best = null;
  }
  // Fallback: node zlib level 9 on the same filtered bytes; keep the smaller.
  const z = deflateSync(filtered, { level: 9 });
  if (!best || z.length < best.length) {
    const back = inflateSync(z);
    if (arraysEqual(back, filtered)) best = z;
  }
  if (!best) throw new Error('no valid deflate stream for ' + inputPath);
  const png = encodePng(width, height, colorType, 8, palette, trns, best);
  if (png.length > 4194304) throw new Error('answer over 4 MiB for ' + inputPath);
  // Full lossless check: decode what we wrote and compare every pixel.
  const check = decodePngBuffer(png);
  if (check.width !== width || check.height !== height || !arraysEqual(check.rgba, rgba)) {
    throw new Error('lossless check failed for ' + inputPath);
  }
  mkdirSync(join(outputPath, '..'), { recursive: true });
  writeFileSync(outputPath, png);
  return png.length;
}

// Decode a PNG from a buffer (same logic as decodePng, minus the file read).
function decodePngBuffer(b) {
  b = Buffer.from(b);
  if (b.length < 8 || b[0] !== 0x89 || b[1] !== 0x50) throw new Error('not a PNG');
  let pos = 8;
  let width = 0, height = 0, bitDepth = 0, colorType = 0, interlace = 0;
  let plte = null, trns = null;
  const idatParts = [];
  while (pos + 8 <= b.length) {
    const len = b.readUInt32BE(pos);
    const type = b.toString('ascii', pos + 4, pos + 8);
    const data = b.subarray(pos + 8, pos + 8 + len);
    if (type === 'IHDR') {
      width = data.readUInt32BE(0); height = data.readUInt32BE(4);
      bitDepth = data[8]; colorType = data[9]; interlace = data[12];
    } else if (type === 'PLTE') plte = data;
    else if (type === 'tRNS') trns = data;
    else if (type === 'IDAT') idatParts.push(data);
    else if (type === 'IEND') break;
    pos += 12 + len;
  }
  if (bitDepth !== 8 || interlace !== 0) throw new Error('unsupported PNG');
  const ch = colorType === 6 ? 4 : colorType === 2 ? 3 : colorType === 4 ? 2 : colorType === 0 ? 1 : colorType === 3 ? 1 : 0;
  if (ch === 0) throw new Error('unsupported colour type ' + colorType);
  const raw = inflateSync(Buffer.concat(idatParts));
  const stride = width * ch;
  const rgba = new Uint8Array(width * height * 4);
  const prev = new Uint8Array(stride);
  let p = 0;
  for (let y = 0; y < height; y++) {
    const f = raw[p++];
    const cur = new Uint8Array(stride);
    for (let x = 0; x < stride; x++) {
      const a = x >= ch ? cur[x - ch] : 0;
      const bb = prev[x];
      const c = x >= ch ? prev[x - ch] : 0;
      let v = raw[p + x];
      if (f === 1) v = (v + a) & 255;
      else if (f === 2) v = (v + bb) & 255;
      else if (f === 3) v = (v + ((a + bb) >> 1)) & 255;
      else if (f === 4) {
        const pa = Math.abs(bb - c), pb = Math.abs(a - c), pc = Math.abs(a + bb - 2 * c);
        v = (v + ((pa <= pb && pa <= pc) ? a : (pb <= pc ? bb : c))) & 255;
      }
      cur[x] = v;
    }
    p += stride;
    for (let x = 0; x < width; x++) {
      const o = (y * width + x) * 4;
      if (colorType === 6) {
        rgba[o] = cur[x * 4]; rgba[o + 1] = cur[x * 4 + 1]; rgba[o + 2] = cur[x * 4 + 2]; rgba[o + 3] = cur[x * 4 + 3];
      } else if (colorType === 2) {
        rgba[o] = cur[x * 3]; rgba[o + 1] = cur[x * 3 + 1]; rgba[o + 2] = cur[x * 3 + 2]; rgba[o + 3] = 255;
      } else if (colorType === 0) {
        rgba[o] = rgba[o + 1] = rgba[o + 2] = cur[x]; rgba[o + 3] = 255;
      } else if (colorType === 4) {
        rgba[o] = rgba[o + 1] = rgba[o + 2] = cur[x * 2]; rgba[o + 3] = cur[x * 2 + 1];
      } else {
        const idx = cur[x];
        rgba[o] = plte[idx * 3]; rgba[o + 1] = plte[idx * 3 + 1]; rgba[o + 2] = plte[idx * 3 + 2];
        rgba[o + 3] = (trns && idx < trns.length) ? trns[idx] : 255;
      }
    }
    prev.set(cur);
  }
  return { width, height, rgba };
}

// Bulletproof fallback: stored (uncompressed) RGBA, filter None. Used only if
// the main pipeline throws for an instance, so every instance still answers.
function encodeStoredFallback(inputPath, outputPath) {
  const { width, height, rgba } = decodePng(inputPath);
  const rowLen = width * 4;
  const filtered = new Uint8Array(height * (1 + rowLen));
  for (let y = 0; y < height; y++) {
    filtered[y * (1 + rowLen)] = 0;
    filtered.set(rgba.subarray(y * rowLen, (y + 1) * rowLen), y * (1 + rowLen) + 1);
  }
  const z = deflateSync(filtered, { level: 0 });
  const png = encodePng(width, height, 6, 8, null, null, z);
  mkdirSync(join(outputPath, '..'), { recursive: true });
  writeFileSync(outputPath, png);
  return png.length;
}

// ---------------------------------------------------------------- main
function main() {
  const inputDir = process.env.MAKEFUN_INPUT_DIR || '/input';
  const outputDir = process.env.MAKEFUN_OUTPUT_DIR || '/output';
  for (const id of IDS) {
    const inPath = join(inputDir, id, 'image.png');
    const outPath = join(outputDir, id, 'image.png');
    try {
      encodeImage(inPath, outPath);
    } catch (e) {
      encodeStoredFallback(inPath, outPath);
    }
  }
}
main();
