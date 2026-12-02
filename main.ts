import { readdirSync, readFileSync, mkdirSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
const I = process.env.MAKEFUN_INPUT_DIR || '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR || '/output';
const U = 0, F = 1, E = 2, CAP = 2000000000, T0 = Date.now();
let work = 0, deadline = Infinity;
function parseClue(s: string): number[] {
  const t = s.trim();
  if (t === '' || t === '0') return [];
  return t.split(/\s+/).map(Number).filter((x) => x > 0);
}
function makeLine(n: number, b: number[]) {
  const k = b.length;
  return { n, k, b, fwd: new Uint8Array((k + 1) * (n + 1)), bwd: new Uint8Array((k + 1) * (n + 2)), eB: new Int32Array(n + 1), fB: new Int32Array(n + 1), canE: new Uint8Array(n), mark: new Int32Array(n + 1), chP: new Int32Array(n), chV: new Int8Array(n), cells: new Int8Array(n) };
}
type Line = ReturnType<typeof makeLine>;
function solveLine(L: Line): number {
  const { n, k, b, fwd, bwd, eB, fB, canE, mark, chP, chV, cells } = L;
  work += n * (k + 1) * 4;
  eB[0] = 0; fB[0] = 0;
  for (let i = 0; i < n; i++) { eB[i + 1] = eB[i]! + (cells[i] === E ? 1 : 0); fB[i + 1] = fB[i]! + (cells[i] === F ? 1 : 0); }
  const W1 = n + 1;
  for (let i = 0; i <= n; i++) fwd[i] = fB[i] === 0 ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = b[j - 1]!;
    for (let i = 1; i <= n; i++) {
      let ok = fwd[j * W1 + i - 1] === 1 && cells[i - 1] !== F;
      const s = i - len;
      if (!ok && s >= 0 && eB[i] === eB[s]) ok = j === 1 ? fwd[s] === 1 : s >= 1 && cells[s - 1] !== F && fwd[(j - 1) * W1 + s - 1] === 1;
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
      if (!ok && e <= n && eB[e] === eB[i]) ok = j === k - 1 ? bwd[k * W2 + e] === 1 : e < n && cells[e] !== F && bwd[(j + 1) * W2 + e + 1] === 1;
      bwd[j * W2 + i] = ok ? 1 : 0;
    }
  }
  canE.fill(0);
  for (let c = 0; c < n; c++) {
    if (cells[c] === F) continue;
    for (let j = 0; j <= k; j++) if (fwd[j * W1 + c] === 1 && bwd[j * W2 + c + 1] === 1) { canE[c] = 1; break; }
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
      mark[s]!++; mark[e]!--;
    }
  }
  let run = 0, cnt = 0;
  for (let c = 0; c < n; c++) {
    run += mark[c]!;
    const f = run > 0, e = canE[c] === 1;
    if (!f && !e) return -1;
    if (cells[c] === U) {
      if (f && !e) { chP[cnt] = c; chV[cnt] = F; cnt++; }
      else if (e && !f) { chP[cnt] = c; chV[cnt] = E; cnt++; }
    }
  }
  return cnt;
}
class Solver {
  W: number; H: number; lines: Line[]; grid: Int8Array;
  constructor(W: number, H: number, rc: number[][], cc: number[][]) {
    this.W = W; this.H = H; this.lines = [];
    for (let r = 0; r < H; r++) this.lines.push(makeLine(W, rc[r]!));
    for (let c = 0; c < W; c++) this.lines.push(makeLine(H, cc[c]!));
    this.grid = new Int8Array(W * H);
  }
  unknowns(g: Int8Array): number { let n = 0; for (let i = 0; i < g.length; i++) if (g[i] === U) n++; return n; }
  propagate(g: Int8Array, seed: number[]): boolean {
    const H = this.H, W = this.W, q: number[] = [], inq = new Uint8Array(H + W);
    const push = (id: number) => { if (!inq[id]) { inq[id] = 1; q.push(id); } };
    for (const id of seed) push(id);
    for (let head = 0; head < q.length; head++) {
      const id = q[head]!; inq[id] = 0;
      const L = this.lines[id]!;
      if (id < H) {
        for (let c = 0; c < W; c++) L.cells[c] = g[id * W + c]!;
        const cnt = solveLine(L);
        if (cnt < 0) return false;
        for (let i = 0; i < cnt; i++) { const c = L.chP[i]!; g[id * W + c] = L.chV[i]!; push(H + c); }
      } else {
        const c = id - H;
        for (let r = 0; r < H; r++) L.cells[r] = g[r * W + c]!;
        const cnt = solveLine(L);
        if (cnt < 0) return false;
        for (let i = 0; i < cnt; i++) { const r = L.chP[i]!; g[r * W + c] = L.chV[i]!; push(r); }
      }
      if (work > CAP || Date.now() > deadline) return false;
    }
    return true;
  }
  trySet(g: Int8Array, idx: number, v: number): Int8Array | null {
    const ng = new Int8Array(g); ng[idx] = v;
    return this.propagate(ng, [Math.floor(idx / this.W), this.H + (idx % this.W)]) ? ng : null;
  }
  belief: Float64Array = new Float64Array(0);
  marginals(p: Float64Array, b: number[]): Float64Array {
    const n = p.length, k = b.length, W1 = n + 1, W2 = n + 2;
    const F = new Float64Array((k + 1) * W1), B = new Float64Array((k + 1) * W2);
    F[0] = 1;
    for (let i = 1; i <= n; i++) F[i] = F[i - 1]! * (1 - p[i - 1]!);
    for (let j = 1; j <= k; j++) {
      const len = b[j - 1]!;
      for (let i = 1; i <= n; i++) {
        let v = F[j * W1 + i - 1]! * (1 - p[i - 1]!);
        const s = i - len;
        if (s >= 0) {
          let bw = 1;
          for (let t = s; t < i; t++) bw *= p[t]!;
          v += (j === 1 ? F[s]! : s >= 1 ? F[(j - 1) * W1 + s - 1]! * (1 - p[s - 1]!) : 0) * bw;
        }
        F[j * W1 + i] = v;
      }
    }
    const Z = F[k * W1 + n]!;
    if (!(Z > 0)) return new Float64Array(p);
    B[k * W2 + n] = 1;
    for (let i = n - 1; i >= 0; i--) B[k * W2 + i] = B[k * W2 + i + 1]! * (1 - p[i]!);
    for (let j = k - 1; j >= 0; j--) {
      const len = b[j]!;
      for (let i = n - 1; i >= 0; i--) {
        let v = B[j * W2 + i + 1]! * (1 - p[i]!);
        const e = i + len;
        if (e <= n) {
          let bw = 1;
          for (let t = i; t < e; t++) bw *= p[t]!;
          v += bw * (j === k - 1 ? B[k * W2 + e]! : e < n ? B[(j + 1) * W2 + e + 1]! * (1 - p[e]!) : 0);
        }
        B[j * W2 + i] = v;
      }
    }
    const out = new Float64Array(n);
    for (let j = 0; j < k; j++) {
      const len = b[j]!;
      for (let s = 0; s + len <= n; s++) {
        const e = s + len;
        let bw = 1;
        for (let t = s; t < e; t++) bw *= p[t]!;
        const left = j === 0 ? F[s]! : s >= 1 ? F[j * W1 + s - 1]! * (1 - p[s - 1]!) : 0;
        const right = j === k - 1 ? B[k * W2 + e]! : e < n ? B[(j + 1) * W2 + e + 1]! * (1 - p[e]!) : 0;
        const w = left * bw * right / Z;
        for (let t = s; t < e; t++) out[t]! += w;
      }
    }
    return out;
  }
  bp(g: Int8Array): Float64Array {
    const H = this.H, W = this.W, N = W * H;
    const a = new Float64Array(N), b = new Float64Array(N), p = new Float64Array(N);
    const sig = (x: number) => 1 / (1 + Math.exp(-x));
    const logit = (q: number) => { q = Math.min(0.999999, Math.max(0.000001, q)); return Math.log(q / (1 - q)); };
    const clamp = (x: number) => Math.max(-20, Math.min(20, x));
    for (let it = 0; it < 90; it++) {
      let change = 0;
      for (let y = 0; y < H; y++) {
        const line = new Float64Array(W);
        for (let x = 0; x < W; x++) { const i = y * W + x; line[x] = g[i] === F ? 0.999999 : g[i] === E ? 0.000001 : sig(b[i]!); }
        const m = this.marginals(line, this.lines[y]!.b);
        for (let x = 0; x < W; x++) { const i = y * W + x; if (g[i] === U) { const nv = 0.5 * a[i]! + 0.5 * clamp(logit(m[x]!) - b[i]!); change = Math.max(change, Math.abs(nv - a[i]!)); a[i] = nv; } }
      }
      for (let x = 0; x < W; x++) {
        const line = new Float64Array(H);
        for (let y = 0; y < H; y++) { const i = y * W + x; line[y] = g[i] === F ? 0.999999 : g[i] === E ? 0.000001 : sig(a[i]!); }
        const m = this.marginals(line, this.lines[H + x]!.b);
        for (let y = 0; y < H; y++) { const i = y * W + x; if (g[i] === U) { const nv = 0.5 * b[i]! + 0.5 * clamp(logit(m[y]!) - a[i]!); change = Math.max(change, Math.abs(nv - b[i]!)); b[i] = nv; } }
      }
      if (change < 1e-5) break;
    }
    for (let i = 0; i < N; i++) p[i] = g[i] === F ? 1 : g[i] === E ? 0 : sig(a[i]! + b[i]!);
    return p;
  }
  lineCost(x: Uint8Array, b: number[]): number {
    const n = x.length, k = b.length, W1 = n + 1, INF = 1000000000;
    const pref = new Int32Array(n + 1);
    for (let i = 0; i < n; i++) pref[i + 1] = pref[i]! + x[i]!;
    const dp = new Int32Array((k + 1) * W1).fill(INF);
    for (let i = 0; i <= n; i++) dp[i] = pref[i]!;
    for (let j = 1; j <= k; j++) {
      const len = b[j - 1]!;
      for (let i = 1; i <= n; i++) {
        let v = dp[j * W1 + i - 1]! + x[i - 1]!;
        const s = i - len;
        if (s >= 0) {
          const prev = j === 1 ? dp[s]! : s >= 1 ? dp[(j - 1) * W1 + s - 1]! + x[s - 1]! : INF;
          v = Math.min(v, prev + len - (pref[i]! - pref[s]!));
        }
        dp[j * W1 + i] = v;
      }
    }
    return dp[k * W1 + n]!;
  }
  bpSolve(g0: Int8Array): Int8Array | null {
    const H = this.H, W = this.W, N = W * H;
    const p = this.bp(g0);
    this.belief = p;
    const bin = new Uint8Array(N);
    for (let i = 0; i < N; i++) bin[i] = g0[i] === F ? 1 : g0[i] === E ? 0 : p[i]! >= 0.5 ? 1 : 0;
    const badR = new Uint8Array(H), badC = new Uint8Array(W), buf = new Uint8Array(Math.max(W, H));
    for (let y = 0; y < H; y++) { for (let x = 0; x < W; x++) buf[x] = bin[y * W + x]!; if (this.lineCost(buf.subarray(0, W), this.lines[y]!.b) > 0) badR[y] = 1; }
    for (let x = 0; x < W; x++) { for (let y = 0; y < H; y++) buf[y] = bin[y * W + x]!; if (this.lineCost(buf.subarray(0, H), this.lines[H + x]!.b) > 0) badC[x] = 1; }
    const seed: number[] = [];
    for (let i = 0; i < H + W; i++) seed.push(i);
    for (const th of [0.99999, 0.999999, 0.9999999, 0.99999999]) {
      const g = new Int8Array(N);
      for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) {
        const i = y * W + x;
        if (g0[i] !== U) g[i] = g0[i]!;
        else if (badR[y] === 1 || badC[x] === 1 || (p[i]! < th && p[i]! > 1 - th)) g[i] = U;
        else g[i] = bin[i] === 1 ? F : E;
      }
      if (!this.propagate(g, seed)) continue;
      if (this.unknowns(g) === 0) return g;
      const sol = this.search(g);
      if (sol !== null) return sol;
      if (Date.now() > deadline) return null;
    }
    return null;
  }
  search(g0: Int8Array): Int8Array | null {
    const H = this.H, W = this.W, cells = W * H;
    const candLimit = cells > 2500 ? 28 : 1000000;
    const branchLimit = cells > 2500 ? 14 : 1000000;
    let nodes = 0;
    const candidates = (g: Int8Array, limit: number): number[] => {
      const rowU = new Int32Array(H), colU = new Int32Array(W);
      for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) if (g[y * W + x] === U) { rowU[y]!++; colU[x]!++; }
      const lines: { u: number; id: number }[] = [];
      for (let y = 0; y < H; y++) if (rowU[y]! > 0) lines.push({ u: rowU[y]!, id: y });
      for (let x = 0; x < W; x++) if (colU[x]! > 0) lines.push({ u: colU[x]!, id: H + x });
      lines.sort((a, b) => a.u - b.u || a.id - b.id);
      const out: number[] = [], seen = new Uint8Array(cells);
      for (const line of lines) {
        let taken = 0;
        if (line.id < H) {
          const y = line.id;
          for (let x = 0; x < W && taken < (cells > 2500 ? 3 : 1000000); x++) { const i = y * W + x; if (g[i] === U && !seen[i]) { seen[i] = 1; out.push(i); taken++; if (out.length >= limit) return out; } }
        } else {
          const x = line.id - H;
          for (let y = 0; y < H && taken < (cells > 2500 ? 3 : 1000000); y++) { const i = y * W + x; if (g[i] === U && !seen[i]) { seen[i] = 1; out.push(i); taken++; if (out.length >= limit) return out; } }
        }
      }
      return out;
    };
    const dfs = (g: Int8Array): Int8Array | null => {
      if (Date.now() > deadline || work > CAP) return null;
      nodes++;
      let best: { a: Int8Array; b: Int8Array; score: number; cell: number } | null = null;
      for (let round = 0; ; round++) {
        if (this.unknowns(g) === 0) return g;
        best = null;
        let changed = false;
        const cands = candidates(g, round === 0 ? candLimit : branchLimit);
        for (const cell of cands) {
          if (g[cell] !== U) continue;
          if (Date.now() > deadline || work > CAP) return null;
          const a = this.trySet(g, cell, F);
          const b = this.trySet(g, cell, E);
          if (a === null && b === null) return null;
          if (a !== null && this.unknowns(a) === 0) return a;
          if (b !== null && this.unknowns(b) === 0) return b;
          if (a === null) { g.set(b!); changed = true; break; }
          if (b === null) { g.set(a); changed = true; break; }
          const seeds: number[] = [];
          for (let i = 0; i < cells; i++) {
            if (g[i] === U && a[i] !== U && a[i] === b[i]) { g[i] = a[i]!; seeds.push(Math.floor(i / W), H + (i % W)); }
          }
          if (seeds.length > 0) {
            if (!this.propagate(g, seeds)) return null;
            changed = true; break;
          }
          const score = this.unknowns(a) * this.unknowns(b);
          if (best === null || score < best.score) best = { a, b, score, cell };
        }
        if (!changed) break;
        if (round > 200) break;
      }
      if (this.unknowns(g) === 0) return g;
      if (best === null) return null;
      const ordered = this.belief.length === cells ? (this.belief[best.cell]! >= 0.5 ? [best.a, best.b] : [best.b, best.a]) : (this.unknowns(best.a) <= this.unknowns(best.b) ? [best.a, best.b] : [best.b, best.a]);
      for (const kid of ordered) {
        const sol = dfs(new Int8Array(kid));
        if (sol !== null) return sol;
        if (Date.now() > deadline || work > CAP) return null;
      }
      return null;
    };
    return dfs(new Int8Array(g0));
  }
  solve(): Int8Array {
    work = 0;
    deadline = Math.min(Date.now() + (this.W * this.H > 2500 ? 12000 : this.W * this.H > 1500 ? 9000 : 3000), T0 + 52000);
    const seed: number[] = [];
    for (let i = 0; i < this.H + this.W; i++) seed.push(i);
    if (!this.propagate(this.grid, seed)) return this.grid;
    if (this.W * this.H > 2500) { const bpSol = this.bpSolve(this.grid); if (bpSol !== null) return bpSol; } return this.search(this.grid) ?? this.grid;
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
  for (let r = 0; r < H!; r++) { let s = ''; for (let c = 0; c < W!; c++) s += g[r * W! + c] === F ? '#' : '.'; rows.push(s); }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), rows.join('\n') + '\n');
}
