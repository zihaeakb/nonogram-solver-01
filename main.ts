// Nonogram solver: exact line DP + cavity belief propagation + probing + DFS.
// One run answers a whole set (10 puzzles) in /input, writing /output/<id>/solution.txt.
// Deterministic: every budget is a count of work, never the wall clock.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const U = 0, F = 1, E = 2; // unknown, filled, empty

// ---- exact line solve: forced cells of one line, or false on contradiction ----
// fwd[j][i]: blocks 0..j-1 fit in [0,i). bwd[j][i]: blocks j..k-1 fit in [i,L).
// A cell is forced by the placements that cover it (diff array) vs those that leave it empty.
function solveLine(ln, cl, out) {
  const L = ln.length, k = cl.length;
  const pF = new Int16Array(L + 1), pE = new Int16Array(L + 1);
  for (let i = 0; i < L; i++) { pF[i + 1] = pF[i] + (ln[i] === F ? 1 : 0); pE[i + 1] = pE[i] + (ln[i] === E ? 1 : 0); }
  const noF = (a, b) => pF[b] - pF[a] === 0;
  const noE = (a, b) => pE[b] - pE[a] === 0;
  const W1 = L + 1;
  const fwd = new Uint8Array((k + 1) * W1);
  for (let i = 0; i <= L; i++) fwd[i] = noF(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = cl[j - 1];
    for (let i = 1; i <= L; i++) {
      let v = (ln[i - 1] !== F && fwd[j * W1 + i - 1]) ? 1 : 0;
      const s = i - len;
      if (!v && s >= 0 && noE(s, i)) {
        if (j === 1) v = fwd[s] ? 1 : 0;
        else if (s >= 1 && ln[s - 1] !== F && fwd[(j - 1) * W1 + s - 1]) v = 1;
      }
      fwd[j * W1 + i] = v;
    }
  }
  if (!fwd[k * W1 + L]) return false;
  const W2 = L + 2;
  const bwd = new Uint8Array((k + 1) * W2);
  for (let i = 0; i <= L; i++) bwd[k * W2 + i] = noF(i, L) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = cl[j];
    for (let i = L - 1; i >= 0; i--) {
      let v = (ln[i] !== F && bwd[j * W2 + i + 1]) ? 1 : 0;
      const e = i + len;
      if (!v && e <= L && noE(i, e)) {
        if (j === k - 1) v = bwd[k * W2 + e] ? 1 : 0;
        else if (e < L && ln[e] !== F && bwd[(j + 1) * W2 + e + 1]) v = 1;
      }
      bwd[j * W2 + i] = v;
    }
  }
  const diff = new Int16Array(L + 1);
  for (let j = 0; j < k; j++) {
    const len = cl[j];
    for (let s = 0; s + len <= L; s++) {
      if (!noE(s, s + len)) continue;
      const left = j === 0 ? fwd[s] : (s >= 1 && ln[s - 1] !== F && fwd[j * W1 + s - 1]);
      if (!left) continue;
      const e = s + len;
      const right = j === k - 1 ? bwd[k * W2 + e] : (e < L && ln[e] !== F && bwd[(j + 1) * W2 + e + 1]);
      if (!right) continue;
      diff[s]++; diff[e]--;
    }
  }
  let run = 0;
  for (let i = 0; i < L; i++) {
    run += diff[i];
    const canF = run > 0;
    let canE = ln[i] !== F;
    if (canE) {
      canE = false;
      for (let j = 0; j <= k; j++) if (fwd[j * W1 + i] && bwd[j * W2 + i + 1]) { canE = true; break; }
    }
    if (!canF && !canE) return false;
    out[i] = canF && canE ? U : canF ? F : E;
  }
  return true;
}

// ---- puzzle helpers ----
function cluesOfLine(cells) {
  const out = [];
  let run = 0;
  for (const c of cells) {
    if (c === F) run++;
    else if (run > 0) { out.push(run); run = 0; }
  }
  if (run > 0) out.push(run);
  return out;
}
function verify(p, g) {
  const { w: W, h: H, rows, cols } = p;
  const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  for (let y = 0; y < H; y++) if (!same(cluesOfLine(g.subarray(y * W, (y + 1) * W)), rows[y])) return false;
  for (let x = 0; x < W; x++) {
    const col = [];
    for (let y = 0; y < H; y++) col.push(g[y * W + x]);
    if (!same(cluesOfLine(col), cols[x])) return false;
  }
  return true;
}

// ---- propagation to a fixed point, with dirty-line tracking ----
// Returns {status: 'solved'|'stuck'|'contradiction', work} (work = line solves spent).
function lineSolve(p, g, budget, dr, dc) {
  const { w: W, h: H, rows, cols } = p;
  const rD = dr || new Uint8Array(H).fill(1);
  const cD = dc || new Uint8Array(W).fill(1);
  const rB = new Int8Array(W), rO = new Int8Array(W);
  const cB = new Int8Array(H), cO = new Int8Array(H);
  let work = 0;
  for (let more = true; more;) {
    more = false;
    for (let y = 0; y < H; y++) {
      if (!rD[y]) continue;
      rD[y] = 0;
      let unk = 0;
      for (let x = 0; x < W; x++) { rB[x] = g[y * W + x]; if (rB[x] === U) unk++; }
      if (!unk) continue;
      if (++work > budget) return { status: 'stuck', work };
      if (!solveLine(rB, rows[y], rO)) return { status: 'contradiction', work };
      for (let x = 0; x < W; x++) if (rO[x] !== rB[x]) { g[y * W + x] = rO[x]; cD[x] = 1; more = true; }
    }
    for (let x = 0; x < W; x++) {
      if (!cD[x]) continue;
      cD[x] = 0;
      let unk = 0;
      for (let y = 0; y < H; y++) { cB[y] = g[y * W + x]; if (cB[y] === U) unk++; }
      if (!unk) continue;
      if (++work > budget) return { status: 'stuck', work };
      if (!solveLine(cB, cols[x], cO)) return { status: 'contradiction', work };
      for (let y = 0; y < H; y++) if (cO[y] !== cB[y]) { g[y * W + x] = cO[y]; rD[y] = 1; more = true; }
    }
  }
  for (let i = 0; i < g.length; i++) if (g[i] === U) return { status: 'stuck', work };
  return { status: verify(p, g) ? 'solved' : 'contradiction', work };
}

// ---- probing: try each unknown cell both ways; rule out contradictions, keep agreements ----
function trial(p, g, cell, v, budget) {
  const gg = g.slice();
  gg[cell] = v;
  const dr = new Uint8Array(p.h), dc = new Uint8Array(p.w);
  dr[(cell / p.w) | 0] = 1;
  dc[cell % p.w] = 1;
  const r = lineSolve(p, gg, budget, dr, dc);
  return { g: gg, status: r.status, work: r.work };
}
function probe(p, g, budget) {
  let work = 0;
  let r = lineSolve(p, g, budget);
  work += r.work;
  if (r.status !== 'stuck' || work > budget) return { status: r.status, work };
  for (let moved = true; moved;) {
    moved = false;
    for (let cell = 0; cell < g.length; cell++) {
      if (g[cell] !== U) continue;
      const a = trial(p, g, cell, F, budget - work);
      work += a.work;
      if (a.status === 'solved') { g.set(a.g); return { status: 'solved', work }; }
      const b = trial(p, g, cell, E, budget - work);
      work += b.work;
      if (work > budget) return { status: 'stuck', work };
      if (b.status === 'solved' && a.status === 'contradiction') { g.set(b.g); return { status: 'solved', work }; }
      if (a.status === 'contradiction' && b.status === 'contradiction') return { status: 'contradiction', work };
      let changed = false;
      if (a.status === 'contradiction') { g.set(b.g); changed = true; }
      else if (b.status === 'contradiction') { g.set(a.g); changed = true; }
      else {
        for (let i = 0; i < g.length; i++) {
          if (g[i] === U && a.g[i] !== U && a.g[i] === b.g[i]) { g[i] = a.g[i]; changed = true; }
        }
        if (changed) {
          r = lineSolve(p, g, budget - work);
          work += r.work;
          if (r.status !== 'stuck') return { status: r.status, work };
        }
      }
      if (changed) moved = true;
    }
  }
  return { status: 'stuck', work };
}

// ---- belief propagation over the line factors ----
// lineMarg(priors, clue): per-cell marginal P(filled) of the line, CAVITY-correct:
// the message a line sends to a cell excludes that cell's own prior (else BP
// feeds a cell's belief back into itself and collapses onto a wrong confident point).
// fwd/bwd are weighted by the priors; a cell's cavity marginal is A/(A+B) where
// filled = q*A and empty = (1-q)*B under the full prior q.
function lineMarg(pr, cl) {
  const L = pr.length, k = cl.length;
  const m = new Float64Array(L);
  if (k === 0) return m;
  const q = new Float64Array(L);
  for (let i = 0; i < L; i++) q[i] = Math.min(0.999, Math.max(0.001, pr[i]));
  const pf = new Float64Array(L + 1); pf[0] = 1;
  const pe = new Float64Array(L + 1); pe[0] = 1;
  for (let i = 0; i < L; i++) { pf[i + 1] = pf[i] * q[i]; pe[i + 1] = pe[i] * (1 - q[i]); }
  const sE = new Float64Array(L + 1); sE[L] = 1;
  for (let i = L - 1; i >= 0; i--) sE[i] = sE[i + 1] * (1 - q[i]);
  const W1 = L + 1;
  const fwd = new Float64Array((k + 1) * W1);
  for (let i = 0; i <= L; i++) fwd[i] = pe[i];
  for (let j = 1; j <= k; j++) {
    const len = cl[j - 1];
    for (let i = 1; i <= L; i++) {
      let v = fwd[j * W1 + i - 1] * (1 - q[i - 1]);
      const s = i - len;
      if (s >= 0) {
        const blk = pf[i] / pf[s];
        if (j === 1) v += fwd[s] * blk;
        else if (s >= 1) v += fwd[(j - 1) * W1 + s - 1] * (1 - q[s - 1]) * blk;
      }
      fwd[j * W1 + i] = v;
    }
  }
  const Z = fwd[k * W1 + L];
  if (!(Z > 0)) { m.fill(0.5); return m; }
  const W2 = L + 2;
  const bwd = new Float64Array((k + 1) * W2);
  for (let i = 0; i <= L; i++) bwd[k * W2 + i] = sE[i];
  for (let j = k - 1; j >= 0; j--) {
    const len = cl[j];
    for (let i = L - 1; i >= 0; i--) {
      let v = (1 - q[i]) * bwd[j * W2 + i + 1];
      const e = i + len;
      if (e <= L) {
        const blk = pf[e] / pf[i];
        if (j === k - 1) v += blk * bwd[k * W2 + e];
        else if (e < L) v += blk * (1 - q[e]) * bwd[(j + 1) * W2 + e + 1];
      }
      bwd[j * W2 + i] = v;
    }
  }
  const diff = new Float64Array(L + 1);
  for (let j = 0; j < k; j++) {
    const len = cl[j];
    for (let s = 0; s + len <= L; s++) {
      const e = s + len;
      const blk = pf[e] / pf[s];
      const left = j === 0 ? pe[s] : (s >= 1 ? fwd[j * W1 + s - 1] * (1 - q[s - 1]) : 0);
      const right = j === k - 1 ? sE[e] : (e < L ? (1 - q[e]) * bwd[(j + 1) * W2 + e + 1] : 0);
      const w = left * blk * right;
      if (w > 0) { diff[s] += w; diff[e] -= w; }
    }
  }
  let run = 0;
  for (let i = 0; i < L; i++) {
    run += diff[i];
    const A = run / q[i];
    const B = (Z - run) / (1 - q[i]);
    const s = A + B;
    m[i] = s > 0 ? Math.min(1, Math.max(0, A / s)) : 0.5;
  }
  return m;
}

// One BP sweep = all rows then all columns, damped 0.5. Stops when the mean
// message change is tiny or the sweep cap is hit. Counts sweeps in budget.
function runBP(p, g, qr, qc, cap, budget) {
  const { w: W, h: H, rows, cols } = p;
  const pr = new Float64Array(Math.max(W, H));
  let sweeps = 0;
  for (let s = 0; s < cap && sweeps < budget.n; s++) {
    sweeps++;
    budget.n--;
    let sum = 0, n = 0;
    for (let y = 0; y < H; y++) {
      for (let x = 0; x < W; x++) pr[x] = g[y * W + x] === F ? 0.999 : g[y * W + x] === E ? 0.001 : qc[y * W + x];
      const m = lineMarg(pr.subarray(0, W), rows[y]);
      for (let x = 0; x < W; x++) {
        const i = y * W + x;
        const nv = g[i] !== U ? (g[i] === F ? 1 : 0) : m[x];
        sum += Math.abs(nv - qr[i]); n++;
        qr[i] = 0.5 * qr[i] + 0.5 * nv;
      }
    }
    for (let x = 0; x < W; x++) {
      for (let y = 0; y < H; y++) pr[y] = g[y * W + x] === F ? 0.999 : g[y * W + x] === E ? 0.001 : qr[y * W + x];
      const m = lineMarg(pr.subarray(0, H), cols[x]);
      for (let y = 0; y < H; y++) {
        const i = y * W + x;
        const nv = g[i] !== U ? (g[i] === F ? 1 : 0) : m[y];
        sum += Math.abs(nv - qc[i]); n++;
        qc[i] = 0.5 * qc[i] + 0.5 * nv;
      }
    }
    if (sum / n < 1e-5) break;
  }
  return sweeps;
}
function beliefsOf(qr, qc, N) {
  const b = new Float64Array(N);
  for (let i = 0; i < N; i++) {
    const a = qr[i], c = qc[i];
    const f = a * c, e = (1 - a) * (1 - c);
    b[i] = f / (f + e);
  }
  return b;
}

// ---- DFS over the remaining core, static certainty order, incremental propagation ----
function dfs(p, g, order, beliefs, budget) {
  budget.nodes++;
  if (budget.nodes > budget.cap) return null;
  let cell = -1;
  for (let k = 0; k < order.length; k++) {
    if (g[order[k]] === U) { cell = order[k]; break; }
  }
  if (cell < 0) {
    const r = lineSolve(p, g, Infinity);
    return r.status === 'solved' ? g : null;
  }
  const pv = beliefs[cell] >= 0.5 ? [F, E] : [E, F];
  for (const v of pv) {
    const g2 = g.slice();
    g2[cell] = v;
    const dr = new Uint8Array(p.h), dc = new Uint8Array(p.w);
    dr[(cell / p.w) | 0] = 1;
    dc[cell % p.w] = 1;
    const r = lineSolve(p, g2, Infinity, dr, dc);
    if (r.status === 'contradiction') continue;
    if (r.status === 'solved') return g2;
    const sol = dfs(p, g2, order, beliefs, budget);
    if (sol) return sol;
    if (budget.nodes > budget.cap) return null;
  }
  return null;
}

// ---- solve one puzzle: BP -> fix the certain cells -> probe the core -> cold BP -> DFS ----
function solvePuzzle(p, pool) {
  const { w: W, h: H } = p;
  const N = W * H;
  const g = new Int8Array(N);
  let r = lineSolve(p, g, Infinity);
  if (r.status === 'solved') return g;
  const qr = new Float64Array(N).fill(0.5);
  const qc = new Float64Array(N).fill(0.5);
  const bpBudget = { n: 170 };
  runBP(p, g, qr, qc, 85, bpBudget);
  const b0 = beliefsOf(qr, qc, N);
  const cand = [];
  for (let i = 0; i < N; i++) if (g[i] === U) cand.push([Math.abs(b0[i] - 0.5), i, b0[i]]);
  cand.sort((a, b) => b[0] - a[0] || a[1] - b[1]);
  // Fix the certain cells (threshold 0.49, at most 1500). On contradiction, retry stricter once.
  let fixed = false;
  const preFix = g.slice();
  for (const [th, cap] of [[0.49, 1500], [0.499, 800]]) {
    const snap = g.slice();
    let take = 0;
    while (take < cand.length && take < cap && cand[take][0] > th) take++;
    for (let t = 0; t < take; t++) g[cand[t][1]] = cand[t][2] >= 0.5 ? F : E;
    r = lineSolve(p, g, Infinity);
    if (r.status === 'solved') return g;
    if (r.status !== 'contradiction') { fixed = true; break; }
    g.set(snap);
  }
  // Probe the remaining core (exact single-cell trials). A contradiction here means
  // the fixed batch was wrong; fall back to the pre-fix state for the DFS below.
  const pr = probe(p, g, Math.min(40000, pool.probeLeft));
  pool.probeLeft -= pr.work;
  if (pr.status === 'solved') return g;
  if (pr.status === 'contradiction' && fixed) g.set(preFix);
  // Cold BP on the probed state gives the DFS its branching order.
  qr.fill(0.5);
  qc.fill(0.5);
  runBP(p, g, qr, qc, 85, bpBudget);
  const b1 = beliefsOf(qr, qc, N);
  const order = [];
  for (let i = 0; i < N; i++) if (g[i] === U) order.push(i);
  order.sort((a, b) => Math.abs(b1[b] - 0.5) - Math.abs(b1[a] - 0.5) || a - b);
  const dfsCap = Math.min(3000, pool.dfsLeft);
  const budget = { nodes: 0, cap: dfsCap };
  const sol = dfs(p, g, order, b1, budget);
  pool.dfsLeft -= budget.nodes;
  return sol || g;
}

// ---- main: one run over the whole set ----
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const pool = { probeLeft: 200000, dfsLeft: 12000 };
for (const id of readdirSync(I).sort()) {
  const lines = readFileSync(join(I, id, 'puzzle.txt'), 'utf8').trim().split('\n');
  const [w, h] = lines[0].split(' ').map(Number);
  const nums = (s) => (s.trim() === '0' ? [] : s.trim().split(/\s+/).map(Number));
  const rows = lines.slice(1, 1 + h).map(nums);
  const cols = lines.slice(1 + h, 1 + h + w).map(nums);
  const p = { w, h, rows, cols };
  const sol = solvePuzzle(p, pool);
  const out = [];
  for (let y = 0; y < h; y++) {
    let row = '';
    for (let x = 0; x < w; x++) row += sol[y * w + x] === F ? '#' : '.';
    out.push(row);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), out.join('\n') + '\n');
}
