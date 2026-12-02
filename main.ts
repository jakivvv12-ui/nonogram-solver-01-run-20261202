import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const U = 0, F = 1, E = 2;
let work = 0;
const WORK_CAP = 4000000;

function parseClue(s: string): number[] {
  const a = s.trim().split(/\s+/).filter((x) => x.length > 0).map(Number);
  return a.length === 1 && a[0] === 0 ? [] : a;
}

function makeLine(n: number, blocks: number[]) {
  const k = blocks.length;
  const starts: number[] = [];
  let s = k + 1;
  for (let j = 0; j < k; j++) { starts.push(s); s += blocks[j]!; }
  const S = s;
  const tF = new Int32Array(S).fill(-1);
  const tE = new Int32Array(S).fill(-1);
  const acc = new Uint8Array(S);
  for (let j = 0; j <= k; j++) {
    tE[j] = j;
    if (j < k) tF[j] = starts[j]!;
  }
  for (let j = 0; j < k; j++) {
    for (let r = 1; r <= blocks[j]!; r++) {
      const id = starts[j]! + r - 1;
      if (r < blocks[j]!) tF[id] = id + 1;
      else tE[id] = j + 1;
    }
  }
  acc[k] = 1;
  if (k > 0) acc[starts[k - 1]! + blocks[k - 1]! - 1] = 1;
  return { n, S, tF, tE, acc, fw: new Uint8Array((n + 1) * S), bw: new Uint8Array((n + 1) * S), cells: new Int8Array(n) };
}

type Line = ReturnType<typeof makeLine>;

function solveLine(L: Line): [number, number][] | null {
  work++;
  const { n, S, tF, tE, acc, fw, bw, cells } = L;
  fw.fill(0); bw.fill(0);
  fw[0] = 1;
  for (let p = 0; p < n; p++) {
    const c = cells[p]!;
    const base = p * S, nb = (p + 1) * S;
    for (let s = 0; s < S; s++) {
      if (!fw[base + s]) continue;
      if (c !== E && tF[s]! >= 0) fw[nb + tF[s]!] = 1;
      if (c !== F && tE[s]! >= 0) fw[nb + tE[s]!] = 1;
    }
  }
  for (let s = 0; s < S; s++) bw[n * S + s] = acc[s]!;
  for (let p = n - 1; p >= 0; p--) {
    const c = cells[p]!;
    const base = p * S, nb = (p + 1) * S;
    for (let s = 0; s < S; s++) {
      let ok = 0;
      if (c !== E && tF[s]! >= 0 && bw[nb + tF[s]!]) ok = 1;
      if (!ok && c !== F && tE[s]! >= 0 && bw[nb + tE[s]!]) ok = 1;
      bw[base + s] = ok;
    }
  }
  if (!bw[0]) return null;
  const out: [number, number][] = [];
  for (let p = 0; p < n; p++) {
    const c = cells[p]!;
    const base = p * S, nb = (p + 1) * S;
    let canF = false, canE = false;
    for (let s = 0; s < S; s++) {
      if (!fw[base + s] || !bw[base + s]) continue;
      if (c !== E && tF[s]! >= 0 && bw[nb + tF[s]!]) canF = true;
      if (c !== F && tE[s]! >= 0 && bw[nb + tE[s]!]) canE = true;
      if (canF && canE) break;
    }
    if (c === F && !canF) return null;
    if (c === E && !canE) return null;
    if (c === U) {
      if (canF && !canE) out.push([p, F]);
      else if (canE && !canF) out.push([p, E]);
      else if (!canF && !canE) return null;
    }
  }
  return out;
}

class Solver {
  W: number; H: number; lines: Line[]; grid: Int8Array;
  constructor(W: number, H: number, rc: number[][], cc: number[][]) {
    this.W = W; this.H = H;
    this.lines = [];
    for (let r = 0; r < H; r++) this.lines.push(makeLine(W, rc[r]!));
    for (let c = 0; c < W; c++) this.lines.push(makeLine(H, cc[c]!));
    this.grid = new Int8Array(W * H);
  }
  unknowns(g: Int8Array): number {
    let n = 0;
    for (let i = 0; i < g.length; i++) if (g[i] === U) n++;
    return n;
  }
  propagate(g: Int8Array, seed: number[]): boolean {
    const H = this.H, W = this.W;
    const q: number[] = [];
    const inq = new Uint8Array(H + W);
    const push = (id: number) => { if (!inq[id]) { inq[id] = 1; q.push(id); } };
    for (const id of seed) push(id);
    for (let head = 0; head < q.length; head++) {
      const id = q[head]!;
      inq[id] = 0;
      const L = this.lines[id]!;
      if (id < H) {
        const r = id;
        for (let c = 0; c < W; c++) L.cells[c] = g[r * W + c]!;
        const ch = solveLine(L);
        if (ch === null) return false;
        for (const [c, v] of ch) { g[r * W + c] = v; push(H + c); }
      } else {
        const c = id - H;
        for (let r = 0; r < H; r++) L.cells[r] = g[r * W + c]!;
        const ch = solveLine(L);
        if (ch === null) return false;
        for (const [r, v] of ch) { g[r * W + c] = v; push(r); }
      }
      if (work > WORK_CAP) return false;
    }
    return true;
  }
  trySet(g: Int8Array, idx: number, v: number): Int8Array | null {
    const ng = new Int8Array(g);
    ng[idx] = v;
    const r = Math.floor(idx / this.W), c = idx % this.W;
    return this.propagate(ng, [r, this.H + c]) ? ng : null;
  }
  search(g0: Int8Array): Int8Array | null {
    let g = g0;
    while (true) {
      if (work > WORK_CAP) return null;
      const unk: number[] = [];
      const rowU = new Int32Array(this.H), colU = new Int32Array(this.W);
      for (let i = 0; i < g.length; i++) if (g[i] === U) {
        unk.push(i);
        rowU[Math.floor(i / this.W)]!++;
        colU[i % this.W]!++;
      }
      if (unk.length === 0) return g;
      unk.sort((a, b) => {
        const sa = rowU[Math.floor(a / this.W)]! + colU[a % this.W]!;
        const sb = rowU[Math.floor(b / this.W)]! + colU[b % this.W]!;
        return sa - sb || a - b;
      });
      let progressed = false;
      let best: { f: Int8Array; e: Int8Array; score: number } | null = null;
      for (const idx of unk) {
        if (work > WORK_CAP) return null;
        const rf = this.trySet(g, idx, F);
        const re = this.trySet(g, idx, E);
        if (rf === null && re === null) return null;
        if (rf === null) { g = re!; progressed = true; break; }
        if (re === null) { g = rf; progressed = true; break; }
        let common = false;
        const seeds: number[] = [];
        for (let i = 0; i < g.length; i++) {
          if (g[i] === U && rf[i] !== U && rf[i] === re[i]) {
            g[i] = rf[i]!;
            common = true;
            seeds.push(Math.floor(i / this.W), this.H + (i % this.W));
          }
        }
        if (common) {
          if (!this.propagate(g, seeds)) return null;
          progressed = true;
          break;
        }
        const score = this.unknowns(rf) * this.unknowns(re);
        if (best === null || score < best.score) best = { f: rf, e: re, score };
      }
      if (progressed) continue;
      if (best === null) return null;
      const kids = this.unknowns(best.f) <= this.unknowns(best.e) ? [best.f, best.e] : [best.e, best.f];
      for (const kid of kids) {
        const sol = this.search(kid);
        if (sol !== null) return sol;
        if (work > WORK_CAP) return null;
      }
      return null;
    }
  }
  solve(): Int8Array {
    const seed: number[] = [];
    for (let i = 0; i < this.H + this.W; i++) seed.push(i);
    if (!this.propagate(this.grid, seed)) return this.grid;
    const sol = this.search(this.grid);
    return sol ?? this.grid;
  }
}

for (const id of readdirSync(I).sort()) {
  const lines = readFileSync(join(I, id, 'puzzle.txt'), 'utf8').split('\n');
  const [W, H] = lines[0]!.trim().split(/\s+/).map(Number);
  const rc: number[][] = [], cc: number[][] = [];
  for (let r = 0; r < H!; r++) rc.push(parseClue(lines[1 + r] ?? '0'));
  for (let c = 0; c < W!; c++) cc.push(parseClue(lines[1 + H! + c] ?? '0'));
  const g = new Solver(W!, H!, rc, cc).solve();
  const rows: string[] = [];
  for (let r = 0; r < H!; r++) {
    let s = '';
    for (let c = 0; c < W!; c++) s += g[r * W! + c] === F ? '#' : '.';
    rows.push(s);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), rows.join('\n') + '\n');
}
