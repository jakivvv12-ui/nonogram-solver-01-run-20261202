import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const U = 0, F = 1, E = 2;
let work = 0;
const WORK_CAP = 2000000000;

function parseClue(s: string): number[] {
  const a = s.trim().split(/\s+/).filter((x) => x.length > 0).map(Number);
  return a.length === 1 && a[0] === 0 ? [] : a;
}

function makeLine(n: number, blocks: number[]) {
  const k = blocks.length;
  const m = n + 1;
  const size = (k + 1) * m;
  return {
    n, k, b: blocks, m,
    Fw: new Uint8Array(size), Bw: new Uint8Array(size), SR: new Uint8Array(size), BR: new Uint8Array(size), VS: new Uint8Array(size),
    pF: new Int32Array(m), pE: new Int32Array(m), diff: new Int32Array(m),
    C: new Float64Array(size), SC: new Float64Array(m),
    cells: new Int8Array(n),
  };
}

type Line = ReturnType<typeof makeLine>;

function solveLine(L: Line): [number, number][] | null {
  const { n, k, b, m, Fw, Bw, SR, BR, VS, pF, pE, diff, cells } = L;
  work += n * (k + 1) * 5;
  pF[0] = 0; pE[0] = 0;
  for (let i = 0; i < n; i++) {
    pF[i + 1] = pF[i]! + (cells[i] === F ? 1 : 0);
    pE[i + 1] = pE[i]! + (cells[i] === E ? 1 : 0);
  }
  Fw.fill(0); Fw[0] = 1;
  for (let j = 0; j < k; j++) {
    let sr = 0;
    for (let s = 0; s <= n; s++) {
      sr = Fw[j * m + s] || (s > 0 && sr && cells[s - 1] !== F) ? 1 : 0;
      SR[j * m + s] = sr;
    }
    const bb = b[j]!;
    for (let s = 0; s + bb <= n; s++) {
      if (!SR[j * m + s] || pE[s + bb] !== pE[s]) continue;
      const end = s + bb;
      if (end === n) Fw[(j + 1) * m + n] = 1;
      else if (cells[end] !== F) Fw[(j + 1) * m + end + 1] = 1;
    }
  }
  Bw.fill(0); VS.fill(0);
  for (let i = n; i >= 0; i--) Bw[k * m + i] = pF[n] === pF[i] ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const bb = b[j]!;
    for (let s = 0; s + bb <= n; s++) {
      const end = s + bb;
      VS[j * m + s] = pE[end] === pE[s] && (end === n || (cells[end] !== F && Bw[(j + 1) * m + end + 1])) ? 1 : 0;
    }
    for (let i = n; i >= 0; i--) {
      let ok = 0;
      if (i + bb <= n && VS[j * m + i]) ok = 1;
      if (!ok && i < n && cells[i] !== F && Bw[j * m + i + 1]) ok = 1;
      Bw[j * m + i] = ok;
    }
  }
  if (!Bw[0]) return null;
  diff.fill(0);
  for (let j = 0; j < k; j++) {
    const bb = b[j]!;
    for (let s = 0; s + bb <= n; s++) {
      if (SR[j * m + s] && VS[j * m + s]) { diff[s]!++; diff[s + bb]!--; }
    }
  }
  for (let j = 0; j <= k; j++) {
    let br = 0;
    for (let p = 0; p < n; p++) {
      br = cells[p] !== F && (Fw[j * m + p] || br) ? 1 : 0;
      BR[j * m + p] = br;
    }
  }
  const out: [number, number][] = [];
  let run = 0;
  for (let p = 0; p < n; p++) {
    run += diff[p]!;
    const canF = run > 0;
    let canE = false;
    if (cells[p] !== F) {
      for (let j = 0; j <= k; j++) if (BR[j * m + p] && Bw[j * m + p + 1]) { canE = true; break; }
      if (!canE) {
        for (let j = 1; j <= k; j++) {
          const s = p - b[j - 1]!;
          if (s >= 0 && SR[(j - 1) * m + s] && VS[(j - 1) * m + s]) { canE = true; break; }
        }
      }
    }
    const c = cells[p]!;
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

function countLine(L: Line, cap: number): number {
  const { n, k, b, m, pF, pE, C, SC, cells } = L;
  work += n * (k + 1) * 2;
  pF[0] = 0; pE[0] = 0;
  for (let i = 0; i < n; i++) {
    pF[i + 1] = pF[i]! + (cells[i] === F ? 1 : 0);
    pE[i + 1] = pE[i]! + (cells[i] === E ? 1 : 0);
  }
  C.fill(0); C[0] = 1;
  for (let j = 0; j < k; j++) {
    let sc = 0;
    for (let s = 0; s <= n; s++) {
      sc = Math.min(cap, C[j * m + s]! + (s > 0 && cells[s - 1] !== F ? sc : 0));
      SC[s] = sc;
    }
    const bb = b[j]!;
    for (let s = 0; s + bb <= n; s++) {
      if (SC[s]! <= 0 || pE[s + bb] !== pE[s]) continue;
      const end = s + bb;
      if (end === n) C[(j + 1) * m + n] = Math.min(cap, C[(j + 1) * m + n]! + SC[s]!);
      else if (cells[end] !== F) C[(j + 1) * m + end + 1] = Math.min(cap, C[(j + 1) * m + end + 1]! + SC[s]!);
    }
  }
  let total = 0;
  for (let i = 0; i <= n; i++) if (C[k * m + i]! > 0 && pF[n] === pF[i]) total = Math.min(cap, total + C[k * m + i]!);
  return total;
}

function placementsOf(L: Line, cap: number): Uint8Array[] {
  const { n, k, b, m, Bw, VS, pF, pE, cells } = L;
  pF[0] = 0; pE[0] = 0;
  for (let i = 0; i < n; i++) {
    pF[i + 1] = pF[i]! + (cells[i] === F ? 1 : 0);
    pE[i + 1] = pE[i]! + (cells[i] === E ? 1 : 0);
  }
  Bw.fill(0); VS.fill(0);
  for (let i = n; i >= 0; i--) Bw[k * m + i] = pF[n] === pF[i] ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const bb = b[j]!;
    for (let s = 0; s + bb <= n; s++) {
      const end = s + bb;
      VS[j * m + s] = pE[end] === pE[s] && (end === n || (cells[end] !== F && Bw[(j + 1) * m + end + 1])) ? 1 : 0;
    }
    for (let i = n; i >= 0; i--) {
      let ok = 0;
      if (i + bb <= n && VS[j * m + i]) ok = 1;
      if (!ok && i < n && cells[i] !== F && Bw[j * m + i + 1]) ok = 1;
      Bw[j * m + i] = ok;
    }
  }
  const out: Uint8Array[] = [];
  const path = new Uint8Array(n);
  const rec = (j: number, i: number): void => {
    if (out.length >= cap) return;
    if (j === k) {
      if (pF[n] === pF[i]) {
        for (let p = i; p < n; p++) path[p] = E;
        out.push(new Uint8Array(path));
      }
      return;
    }
    const bb = b[j]!;
    if (i + bb <= n && VS[j * m + i]) {
      for (let p = i; p < i + bb; p++) path[p] = F;
      const end = i + bb;
      if (end === n) rec(k, n);
      else { path[end] = E; rec(j + 1, end + 1); }
    }
    if (i < n && cells[i] !== F && Bw[j * m + i + 1]) { path[i] = E; rec(j, i + 1); }
  };
  if (Bw[0]) rec(0, 0);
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
    const H = this.H, W = this.W;
    const load = (id: number): void => {
      const L = this.lines[id]!;
      if (id < H) { for (let c = 0; c < W; c++) L.cells[c] = g[id * W + c]!; }
      else { const c = id - H; for (let r = 0; r < H; r++) L.cells[r] = g[r * W + c]!; }
    };
    while (true) {
      if (work > WORK_CAP) return null;
      if (this.unknowns(g) === 0) return g;
      const rowU = new Int32Array(H), colU = new Int32Array(W);
      for (let i = 0; i < g.length; i++) if (g[i] === U) { rowU[Math.floor(i / W)]!++; colU[i % W]!++; }
      const counts: { id: number; count: number; unk: number }[] = [];
      for (let id = 0; id < H + W; id++) {
        const unk = id < H ? rowU[id]! : colU[id - H]!;
        if (unk === 0) continue;
        load(id);
        const count = countLine(this.lines[id]!, 100000);
        if (count === 0) return null;
        counts.push({ id, count, unk });
      }
      if (counts.length === 0) return g;
      counts.sort((a, b) => a.count - b.count || a.unk - b.unk || a.id - b.id);
      const unkList: number[] = [];
      for (let i = 0; i < g.length; i++) if (g[i] === U) unkList.push(i);
      const forced = new Map<number, number>();
      let best: { f: Int8Array; e: Int8Array; score: number } | null = null;
      for (const idx of unkList) {
        if (work > WORK_CAP) return null;
        const rf = this.trySet(g, idx, F);
        const re = this.trySet(g, idx, E);
        if (rf === null && re === null) return null;
        if (rf === null) { forced.set(idx, E); continue; }
        if (re === null) { forced.set(idx, F); continue; }
        for (let i = 0; i < g.length; i++) {
          if (g[i] === U && rf[i] !== U && rf[i] === re[i]) {
            const old = forced.get(i);
            if (old !== undefined && old !== rf[i]) return null;
            forced.set(i, rf[i]!);
          }
        }
        const score = this.unknowns(rf) * this.unknowns(re);
        if (best === null || score < best.score) best = { f: rf, e: re, score };
      }
      if (forced.size > 0) {
        const seeds: number[] = [];
        for (const [i, v] of forced) { g[i] = v; seeds.push(Math.floor(i / W), H + (i % W)); }
        if (!this.propagate(g, seeds)) return null;
        continue;
      }
      const minLine = counts[0]!;
      if (minLine.count <= 160) {
        load(minLine.id);
        const pls = placementsOf(this.lines[minLine.id]!, 160);
        const kids: { g: Int8Array; unk: number }[] = [];
        for (const pl of pls) {
          const ng = new Int8Array(g);
          const seeds: number[] = [minLine.id];
          if (minLine.id < H) {
            for (let c = 0; c < W; c++) { ng[minLine.id * W + c] = pl[c]!; seeds.push(H + c); }
          } else {
            const c = minLine.id - H;
            for (let r = 0; r < H; r++) { ng[r * W + c] = pl[r]!; seeds.push(r); }
          }
          if (this.propagate(ng, seeds)) kids.push({ g: ng, unk: this.unknowns(ng) });
          if (work > WORK_CAP) return null;
        }
        kids.sort((a, b) => a.unk - b.unk);
        for (const kid of kids) {
          const sol = this.search(kid.g);
          if (sol !== null) return sol;
          if (work > WORK_CAP) return null;
        }
        return null;
      }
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
    work = 0;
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
