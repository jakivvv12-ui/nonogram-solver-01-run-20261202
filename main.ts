import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const U = 0, F = 1, E = 2;
let work = 0;
const WORK_CAP = 2000000000;
let deadline = Infinity;
const T0 = Date.now();

function parseClue(s: string): number[] {
  const a = s.trim().split(/\s+/).filter((x) => x.length > 0).map(Number);
  return a.length === 1 && a[0] === 0 ? [] : a;
}

function makeLine(n: number, blocks: number[]) {
  const k = blocks.length;
  return {
    n, k, b: blocks,
    fwd: new Uint8Array((k + 1) * (n + 1)),
    bwd: new Uint8Array((k + 1) * (n + 2)),
    eB: new Int32Array(n + 1), fB: new Int32Array(n + 1),
    canE: new Uint8Array(n), mark: new Int32Array(n + 1),
    chP: new Int32Array(n), chV: new Int8Array(n),
    cells: new Int8Array(n),
  };
}

type Line = ReturnType<typeof makeLine>;

function solveLine(L: Line): number {
  const { n, k, b, fwd, bwd, eB, fB, canE, mark, chP, chV, cells } = L;
  work += n * (k + 1) * 4;
  eB[0] = 0; fB[0] = 0;
  for (let i = 0; i < n; i++) {
    eB[i + 1] = eB[i]! + (cells[i] === E ? 1 : 0);
    fB[i + 1] = fB[i]! + (cells[i] === F ? 1 : 0);
  }
  const W1 = n + 1;
  for (let i = 0; i <= n; i++) fwd[i] = fB[i] === 0 ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = b[j - 1]!;
    for (let i = 1; i <= n; i++) {
      let ok = fwd[j * W1 + i - 1] === 1 && cells[i - 1] !== F;
      const s = i - len;
      if (!ok && s >= 0 && eB[i] === eB[s]) {
        if (j === 1) ok = fwd[s] === 1;
        else ok = s >= 1 && cells[s - 1] !== F && fwd[(j - 1) * W1 + s - 1] === 1;
      }
      fwd[j * W1 + i] = ok ? 1 : 0;
    }
  }
  if (fwd[k * W1 + n] !== 1) return -1;
  const W2 = n + 2;
  for (let i = 0; i <= n; i++) bwd[k * W2 + i] = fB[n] === fB[i] ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = b[j]!;
    for (let i = n - 1; i >= 0; i--) {
      let ok = cells[i] !== F && bwd[j * W2 + i + 1] === 1;
      const e = i + len;
      if (!ok && e <= n && eB[e] === eB[i]) {
        if (j === k - 1) ok = bwd[k * W2 + e] === 1;
        else ok = e < n && cells[e] !== F && bwd[(j + 1) * W2 + e + 1] === 1;
      }
      bwd[j * W2 + i] = ok ? 1 : 0;
    }
  }
  canE.fill(0);
  for (let c = 0; c < n; c++) {
    if (cells[c] === F) continue;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * W1 + c] === 1 && bwd[j * W2 + c + 1] === 1) { canE[c] = 1; break; }
    }
  }
  mark.fill(0);
  for (let j = 0; j < k; j++) {
    const len = b[j]!;
    for (let s = 0; s + len <= n; s++) {
      if (eB[s + len] !== eB[s]) continue;
      const left = j === 0 ? fwd[s] === 1 : s >= 1 && cells[s - 1] !== F && fwd[j * W1 + s - 1] === 1;
      if (!left) continue;
      const e = s + len;
      const right = j === k - 1 ? bwd[k * W2 + e] === 1 : e < n && cells[e] !== F && bwd[(j + 1) * W2 + e + 1] === 1;
      if (!right) continue;
      mark[s]!++;
      mark[e]!--;
    }
  }
  let run = 0, cnt = 0;
  for (let c = 0; c < n; c++) {
    run += mark[c]!;
    const f = run > 0;
    const e = canE[c] === 1;
    if (!f && !e) return -1;
    if (cells[c] === U) {
      if (f && !e) { chP[cnt] = c; chV[cnt] = F; cnt++; }
      else if (e && !f) { chP[cnt] = c; chV[cnt] = E; cnt++; }
    }
  }
  return cnt;
}

function countLine(L: Line, cap: number): number {
  work += L.n * L.S;
  const { n, S, tF, tE, acc, cells } = L;
  let dp = new Float64Array(S), nd = new Float64Array(S);
  dp[0] = 1;
  for (let p = 0; p < n; p++) {
    nd.fill(0);
    const c = cells[p]!;
    for (let s = 0; s < S; s++) {
      const v = dp[s]!;
      if (v === 0) continue;
      if (c !== E && tF[s]! >= 0) nd[tF[s]!] = Math.min(cap, nd[tF[s]!]! + v);
      if (c !== F && tE[s]! >= 0) nd[tE[s]!] = Math.min(cap, nd[tE[s]!]! + v);
    }
    const t = dp; dp = nd; nd = t;
  }
  let total = 0;
  for (let s = 0; s < S; s++) if (acc[s]) total = Math.min(cap, total + dp[s]!);
  return total;
}

function placementsOf(L: Line, cap: number): Uint8Array[] {
  const { n, S, tF, tE, acc, bw, cells } = L;
  bw.fill(0);
  for (let s = 0; s < S; s++) bw[n * S + s] = acc[s]!;
  for (let p = n - 1; p >= 0; p--) {
    const c = cells[p]!;
    for (let s = 0; s < S; s++) {
      let ok = 0;
      if (c !== E && tF[s]! >= 0 && bw[(p + 1) * S + tF[s]!]) ok = 1;
      if (!ok && c !== F && tE[s]! >= 0 && bw[(p + 1) * S + tE[s]!]) ok = 1;
      bw[p * S + s] = ok;
    }
  }
  const out: Uint8Array[] = [];
  const path = new Uint8Array(n);
  const rec = (p: number, s: number): void => {
    if (out.length >= cap) return;
    if (p === n) { if (acc[s]) out.push(new Uint8Array(path)); return; }
    const c = cells[p]!;
    if (c !== F && tE[s]! >= 0 && bw[(p + 1) * S + tE[s]!]) { path[p] = E; rec(p + 1, tE[s]!); }
    if (c !== E && tF[s]! >= 0 && bw[(p + 1) * S + tF[s]!]) { path[p] = F; rec(p + 1, tF[s]!); }
  };
  if (bw[0]) rec(0, 0);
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
        const cnt = solveLine(L);
        if (cnt < 0) return false;
        for (let i = 0; i < cnt; i++) { const c = L.chP[i]!; g[r * W + c] = L.chV[i]!; push(H + c); }
      } else {
        const c = id - H;
        for (let r = 0; r < H; r++) L.cells[r] = g[r * W + c]!;
        const cnt = solveLine(L);
        if (cnt < 0) return false;
        for (let i = 0; i < cnt; i++) { const r = L.chP[i]!; g[r * W + c] = L.chV[i]!; push(r); }
      }
      if (work > WORK_CAP || Date.now() > deadline) return false;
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
    const H = this.H, W = this.W;
    let branchBest: { f: Int8Array; e: Int8Array; score: number; cell: number } | null = null;
    let restart = 0, nodeLimit = 250, nodes = 0, aborted = false;
    const dead = new Set<string>();
    const settle = (g: Int8Array, depth: number): number => {
      for (let moved = true; moved;) {
        moved = false;
        branchBest = null;
        if (this.unknowns(g) === 0) return 1;
        const rowU = new Int32Array(H), colU = new Int32Array(W);
        for (let i = 0; i < g.length; i++) if (g[i] === U) { rowU[Math.floor(i / W)]!++; colU[i % W]!++; }
        for (let cell = 0; cell < g.length; cell++) {
          if (g[cell] !== U) continue;
          if (rowU[Math.floor(cell / W)]! > 20 && colU[cell % W]! > 20) continue;
          if (work > WORK_CAP || Date.now() > deadline) return -1;
          const trial = (v: number): Int8Array | null => {
            const ng = this.trySet(g, cell, v);
            if (ng === null || depth === 0) return ng;
            const saved = branchBest;
            const st = settle(ng, depth - 1);
            branchBest = saved;
            return st >= 0 ? ng : null;
          };
          const a = trial(F);
          if (a !== null && this.unknowns(a) === 0) { g.set(a); return 1; }
          const b = trial(E);
          if (a === null && b === null) return -1;
          if (b !== null && this.unknowns(b) === 0 && a === null) { g.set(b); return 1; }
          if (a === null) { g.set(b!); moved = true; continue; }
          if (b === null) { g.set(a); moved = true; continue; }
          let changed = false;
          const seeds: number[] = [];
          for (let i = 0; i < g.length; i++) {
            if (g[i] === U && a[i] !== U && a[i] === b[i]) {
              g[i] = a[i]!;
              changed = true;
              seeds.push(Math.floor(i / W), H + (i % W));
            }
          }
          if (changed) {
            if (!this.propagate(g, seeds)) return -1;
            moved = true;
          } else {
            const score = this.unknowns(a) * this.unknowns(b);
            if (branchBest === null || score < branchBest.score) branchBest = { f: a, e: b, score, cell };
          }
        }
      }
      return this.unknowns(g) === 0 ? 1 : 0;
    };
    const branchCell = (g: Int8Array): number => {
      let best = -1, bestCount = Infinity;
      for (let y = 0; y < H; y++) {
        let n = 0, first = -1;
        for (let x = 0; x < W; x++) if (g[y * W + x] === U) { n++; if (first < 0) first = y * W + x; }
        if (n > 0 && n < bestCount) { bestCount = n; best = first; }
      }
      for (let x = 0; x < W; x++) {
        let n = 0, first = -1;
        for (let y = 0; y < H; y++) if (g[y * W + x] === U) { n++; if (first < 0) first = y * W + x; }
        if (n > 0 && n < bestCount) { bestCount = n; best = first; }
      }
      return best;
    };
    const visit = (g: Int8Array, deep: boolean): Int8Array | null => {
      if (++nodes > nodeLimit) { aborted = true; return null; }
      const st = settle(g, deep ? 1 : 0);
      if (st === 1) return g;
      if (st !== 0) return null;
      const deadKey = String.fromCharCode(...g);
      if (dead.has(deadKey)) return null;
      if (branchBest !== null) {
        const ordered = this.unknowns(branchBest.f) <= this.unknowns(branchBest.e) ? [branchBest.f, branchBest.e] : [branchBest.e, branchBest.f];
        const kids = (restart + branchBest.cell) % 2 === 0 ? ordered : [ordered[1]!, ordered[0]!];
        for (const kid of kids) {
          const sol = visit(new Int8Array(kid), false);
          if (sol !== null) return sol;
          if (work > WORK_CAP) return null;
        }
        if (!aborted) dead.add(deadKey);
        return null;
      }
      const cell = branchCell(g);
      if (cell < 0) return null;
      for (const v of (restart + cell) % 2 === 0 ? [F, E] : [E, F]) {
        const ng = new Int8Array(g);
        ng[cell] = v;
        const r = Math.floor(cell / W), c = cell % W;
        if (!this.propagate(ng, [r, H + c])) continue;
        const sol = visit(ng, false);
        if (sol !== null) return sol;
        if (work > WORK_CAP) return null;
      }
      if (!aborted) dead.add(deadKey);
      return null;
    };
    for (restart = 0; restart < 40 && work <= WORK_CAP; restart++) {
      nodes = 0;
      aborted = false;
      nodeLimit = 250 * (1 << Math.min(restart, 5));
      const sol = visit(new Int8Array(g0), W * H > 2500 && restart === 0);
      if (sol !== null) return sol;
      if (!aborted) return null;
    }
    return null;
  }
  solve(): Int8Array {
    work = 0;
    deadline = Math.min(Date.now() + (this.W * this.H > 2500 ? 5000 : this.W * this.H > 1500 ? 9000 : 3000), T0 + 52000);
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
