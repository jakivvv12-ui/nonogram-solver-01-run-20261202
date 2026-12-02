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
    cache: new Map<string, [number, number][] | null>(), countCache: new Map<string, number>(),
    cells: new Int8Array(n),
  };
}

type Line = ReturnType<typeof makeLine>;

function solveLineRaw(L: Line): [number, number][] | null {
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

function solveLine(L: Line): [number, number][] | null {
  return solveLineRaw(L);
}

function countLineRaw(L: Line, cap: number): number {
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

function countLine(L: Line, cap: number): number {
  return countLineRaw(L, cap);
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

function makeAuto(blocks: number[], maxRem: number) {
  const k = blocks.length;
  const starts: number[] = [];
  let s = k + 1;
  for (let j = 0; j < k; j++) { starts.push(s); s += blocks[j]!; }
  const S = s;
  const tF = new Int32Array(S).fill(-1);
  const tE = new Int32Array(S).fill(-1);
  const acc = new Uint8Array(S);
  for (let j = 0; j <= k; j++) { tE[j] = j; if (j < k) tF[j] = starts[j]!; }
  for (let j = 0; j < k; j++) {
    for (let r = 1; r <= blocks[j]!; r++) {
      const id = starts[j]! + r - 1;
      if (r < blocks[j]!) tF[id] = id + 1;
      else tE[id] = j + 1;
    }
  }
  acc[k] = 1;
  if (k > 0) acc[starts[k - 1]! + blocks[k - 1]! - 1] = 1;
  const feas = new Uint8Array(S * (maxRem + 1));
  const cnt = new Float64Array(S * (maxRem + 1));
  for (let st = 0; st < S; st++) { feas[st * (maxRem + 1)] = acc[st]!; cnt[st * (maxRem + 1)] = acc[st]!; }
  for (let rem = 1; rem <= maxRem; rem++) {
    for (let st = 0; st < S; st++) {
      let f = 0, c = 0;
      if (tF[st]! >= 0 && feas[tF[st]! * (maxRem + 1) + rem - 1]) { f = 1; c += cnt[tF[st]! * (maxRem + 1) + rem - 1]!; }
      if (tE[st]! >= 0 && feas[tE[st]! * (maxRem + 1) + rem - 1]) { f = 1; c += cnt[tE[st]! * (maxRem + 1) + rem - 1]!; }
      feas[st * (maxRem + 1) + rem] = f;
      cnt[st * (maxRem + 1) + rem] = Math.min(1000000, c);
    }
  }
  return { S, tF, tE, acc, feas, cnt, stride: maxRem + 1 };
}

class Solver {
  W: number; H: number; lines: Line[]; grid: Int8Array; rc: number[][]; cc: number[][];
  constructor(W: number, H: number, rc: number[][], cc: number[][]) {
    this.W = W; this.H = H; this.rc = rc; this.cc = cc;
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
    const H = this.H, W = this.W;
    const settle = (g: Int8Array): number => {
      // 1 solved, 0 stuck, -1 contradiction/cap
      for (let moved = true; moved;) {
        moved = false;
        if (this.unknowns(g) === 0) return 1;
        for (let cell = 0; cell < g.length; cell++) {
          if (g[cell] !== U) continue;
          if (work > WORK_CAP) return -1;
          const a = this.trySet(g, cell, F);
          if (a !== null && this.unknowns(a) === 0) { g.set(a); return 1; }
          const b = this.trySet(g, cell, E);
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
    const visit = (g: Int8Array): Int8Array | null => {
      const st = settle(g);
      if (st === 1) return g;
      if (st !== 0) return null;
      const cell = branchCell(g);
      if (cell < 0) return null;
      for (const v of [F, E]) {
        const ng = new Int8Array(g);
        ng[cell] = v;
        const r = Math.floor(cell / W), c = cell % W;
        if (!this.propagate(ng, [r, H + c])) continue;
        const sol = visit(ng);
        if (sol !== null) return sol;
        if (work > WORK_CAP) return null;
      }
      return null;
    };
    return visit(new Int8Array(g0));
  }
  solveByRows(fixed: Int8Array): Int8Array | null {
    const W = this.W, H = this.H;
    const maxRem = Math.max(W, H);
    const colA = this.cc.map((b) => makeAuto(b, maxRem));
    const rowA = this.rc.map((b) => makeAuto(b, maxRem));
    const out = new Int8Array(W * H);
    const dead = new Set<string>();
    let nodes = 0;
    const dfs = (r: number, colStates: Uint8Array): boolean => {
      if (r === H) {
        for (let c = 0; c < W; c++) if (!colA[c]!.acc[colStates[c]!]) return false;
        return true;
      }
      const key = r + ':' + String.fromCharCode(...colStates);
      if (dead.has(key)) return false;
      const ra = rowA[r]!;
      const bits = new Uint8Array(W);
      const next = new Uint8Array(W);
      const pls: { bits: Uint8Array; next: Uint8Array; score: number }[] = [];
      const gen = (c: number, rs: number): void => {
        if (pls.length >= 20000 || nodes > 3000000) return;
        nodes++;
        if (c === W) {
          if (ra.acc[rs]) {
            let score = 0;
            for (let cc = 0; cc < W; cc++) score += Math.log1p(colA[cc]!.cnt[next[cc]! * colA[cc]!.stride + (H - r - 1)]!);
            pls.push({ bits: new Uint8Array(bits), next: new Uint8Array(next), score });
          }
          return;
        }
        const fx = fixed[r * W + c]!;
        const ca = colA[c]!;
        const cs = colStates[c]!;
        for (let vi = 0; vi < 2; vi++) {
          const v = vi === 0 ? 1 : 0;
          if (fx === F && v !== 1) continue;
          if (fx === E && v !== 0) continue;
          const nr = v === 1 ? ra.tF[rs]! : ra.tE[rs]!;
          if (nr < 0 || !ra.feas[nr * ra.stride + (W - c - 1)]) continue;
          const nc = v === 1 ? ca.tF[cs]! : ca.tE[cs]!;
          if (nc < 0 || !ca.feas[nc * ca.stride + (H - r - 1)]) continue;
          bits[c] = v;
          next[c] = nc;
          gen(c + 1, nr);
        }
      };
      gen(0, 0);
      pls.sort((a, b) => a.score - b.score);
      for (const pl of pls) {
        for (let c = 0; c < W; c++) out[r * W + c] = pl.bits[c] === 1 ? F : E;
        if (dfs(r + 1, pl.next)) return true;
        if (nodes > 3000000) return false;
      }
      dead.add(key);
      return false;
    };
    return dfs(0, new Uint8Array(W)) ? out : null;
  }
  solve(): Int8Array {
    work = 0;
    const seed: number[] = [];
    for (let i = 0; i < this.H + this.W; i++) seed.push(i);
    if (!this.propagate(this.grid, seed)) return this.grid;
    if (this.unknowns(this.grid) === 0) return this.grid;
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
