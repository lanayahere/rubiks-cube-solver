// Rubik's Cube solver: Herbert Kociemba's two-phase algorithm, written from
// scratch. One run solves a whole set (10 cubes) inside a fixed node budget
// per cube (never the clock, so two runs write identical bytes). Phase 1
// reaches the subgroup <U,D,R2,F2,L2,B2> (all corners/edges oriented, the
// four middle edges in the middle layer); phase 2 finishes inside it. The
// search keeps the shortest solution it finds within the budget, and every
// solution is replayed on the scrambled cube before it is written.
import { readFileSync, readdirSync, mkdirSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
const F = 'URFDLB';
// Six quarter turns, each cp(8)+co(8)+ep(12, base 36)+eo(12). Corners:
// 0 URF 1 UFL 2 ULB 3 UBR 4 DFR 5 DLF 6 DBL 7 DRB. Edges: 0 UR 1 UF 2 UL
// 3 UB 4 DR 5 DF 6 DL 7 DB 8 FR 9 FL 10 BL 11 BR.
const MS = ['30124567000000003012456789ab000000000000', '41207563200110028123b56749a0000000000000', '15230467120021000923486715ab010001001100', '01235674000000000123567489ab000000000000', '026341570120021001a34597826b000000000000', '0137452600120021012b456a8937000100010011'];
const M = MS.map((s) => ({ p: [...s.slice(0, 8)].map(Number), o: [...s.slice(8, 16)].map(Number), e: [...s.slice(16, 28)].map((c) => parseInt(c, 36)), d: [...s.slice(28, 40)].map(Number) }));
const C = () => ({ p: [0, 1, 2, 3, 4, 5, 6, 7], o: [0, 0, 0, 0, 0, 0, 0, 0], e: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], d: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] });
function A(c, f) {
  const m = M[f], p = new Array(8), o = new Array(8), e = new Array(12), d = new Array(12);
  for (let i = 0; i < 8; i++) { p[i] = c.p[m.p[i]]; o[i] = (c.o[m.p[i]] + m.o[i]) % 3; }
  for (let i = 0; i < 12; i++) { e[i] = c.e[m.e[i]]; d[i] = (c.d[m.e[i]] + m.d[i]) % 2; }
  c.p = p; c.o = o; c.e = e; c.d = d; return c;
}
function Tn(c, m) { const f = (m / 3) | 0; for (let k = 0; k <= m % 3; k++) A(c, f); return c; }
function Pm(c, ms) { for (const m of ms) Tn(c, m); return c; }
function Sv(c) { for (let i = 0; i < 8; i++) if (c.p[i] !== i || c.o[i]) return false; for (let i = 0; i < 12; i++) if (c.e[i] !== i || c.d[i]) return false; return true; }
// Facelet tables: corner/edge facelet indices (Kociemba order), 2 digits each.
const CF = '080920061838003647024511292615274424335342351751';
const EF = '051007190337014632162825304334522312214150394814';
const CC = 'URFUFLULBUBRDFRDLFDBLDRB', EC = 'URUFULUBDRDFDLDBFRFLBLBR';
const CFa = [], EFa = [];
for (let i = 0; i < 8; i++) CFa.push([+CF.slice(6 * i, 6 * i + 2), +CF.slice(6 * i + 2, 6 * i + 4), +CF.slice(6 * i + 4, 6 * i + 6)]);
for (let i = 0; i < 12; i++) EFa.push([+EF.slice(4 * i, 4 * i + 2), +EF.slice(4 * i + 2, 4 * i + 4)]);
function Fs(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== F[i]) return null;
  const c = C(), sc = new Set();
  for (let i = 0; i < 8; i++) {
    let o = 0;
    while (o < 3 && s[CFa[i][o]] !== 'U' && s[CFa[i][o]] !== 'D') o++;
    if (o === 3) return null;
    const a = s[CFa[i][o]], b = s[CFa[i][(o + 1) % 3]], d = s[CFa[i][(o + 2) % 3]];
    let j = -1;
    for (let k = 0; k < 8; k++) if (CC[3 * k] === a && CC[3 * k + 1] === b && CC[3 * k + 2] === d) { j = k; break; }
    if (j < 0 || sc.has(j)) return null;
    sc.add(j); c.p[i] = j; c.o[i] = o;
  }
  const se = new Set();
  for (let i = 0; i < 12; i++) {
    const a = s[EFa[i][0]], b = s[EFa[i][1]];
    let j = -1, o = 0;
    for (let k = 0; k < 12; k++) if (EC[2 * k] === a && EC[2 * k + 1] === b) { j = k; break; }
    if (j < 0) for (let k = 0; k < 12; k++) if (EC[2 * k] === b && EC[2 * k + 1] === a) { j = k; o = 1; break; }
    if (j < 0 || se.has(j)) return null;
    se.add(j); c.e[i] = j; c.d[i] = o;
  }
  if (Gs(c) !== s) return null;
  return c;
}
function Gs(c) {
  const o = new Array(54);
  for (let i = 0; i < 6; i++) o[9 * i + 4] = F[i];
  for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++) o[CFa[i][(n + c.o[i]) % 3]] = CC[3 * c.p[i] + n];
  for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++) o[EFa[i][(n + c.d[i]) % 2]] = EC[2 * c.e[i] + n];
  return o.join('');
}
const Nm = (m) => F[(m / 3) | 0] + ['', '2', "'"][m % 3];
// Combinatorics: factorials, binomials, and a partial-permutation coordinate
// (colex position index * k! + Lehmer order rank). reverse=true counts the
// combination from the top, so the solved middle layer has position index 0.
const FT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320, 362880, 3628800, 39916800, 479001600];
const CK = [];
for (let n = 0; n <= 12; n++) { CK[n] = []; for (let k = 0; k <= 12; k++) CK[n][k] = (k < 0 || k > n) ? 0 : (k === 0 || k === n) ? 1 : CK[n - 1][k - 1] + CK[n - 1][k]; }
function K(S, n, rv) {
  const k = S.length, fk = FT[k], inS = new Uint8Array(n);
  for (const s of S) inS[s] = 1;
  return {
    get(p) {
      let a = 0, x = 0;
      const o = [];
      if (!rv) { for (let j = 0; j < n; j++) if (inS[p[j]]) { a += CK[j][x + 1]; o.push(p[j]); x++; } }
      else { for (let j = n - 1; j >= 0; j--) if (inS[p[j]]) { a += CK[n - 1 - j][x + 1]; o.unshift(p[j]); x++; } }
      let b = 0;
      for (let i = 0; i < k; i++) { let c = 0; for (let j = i + 1; j < k; j++) if (o[j] < o[i]) c++; b += c * FT[k - 1 - i]; }
      return a * fk + b;
    },
    set(p, idx) {
      let b = idx % fk, a = (idx / fk) | 0;
      const rem = S.slice(), o = [];
      for (let i = 0; i < k; i++) { const f = FT[k - 1 - i], d = (b / f) | 0; b %= f; o.push(rem.splice(d, 1)[0]); }
      const sl = [];
      for (let i = k; i >= 1; i--) { let c = i - 1; while (c + 1 <= n - 1 && CK[c + 1][i] <= a) c++; sl.push(rv ? n - 1 - c : c); a -= CK[c][i]; }
      sl.sort((x, y) => x - y);
      for (let j = 0; j < n; j++) p[j] = -1;
      for (let i = 0; i < k; i++) p[sl[i]] = o[i];
      return p;
    },
  };
}
const twG = (o) => { let v = 0; for (let i = 0; i < 7; i++) v = 3 * v + o[i]; return v; };
const twS = (o, t) => { let p = 0; for (let i = 6; i >= 0; i--) { o[i] = t % 3; t = (t / 3) | 0; p += o[i]; } o[7] = (3 - (p % 3)) % 3; };
const flG = (o) => { let v = 0; for (let i = 0; i < 11; i++) v = 2 * v + o[i]; return v; };
const flS = (o, f) => { let p = 0; for (let i = 10; i >= 0; i--) { o[i] = f % 2; f = (f / 2) | 0; p += o[i]; } o[11] = (2 - (p % 2)) % 2; };
const frB = K([8, 9, 10, 11], 12, true); // 11880 = 495 slice-pos x 24 perm
const urD = K([0, 1, 2, 3, 4, 5], 8, false); // 20160 URFtoDLF
const urF = K([0, 1, 2, 3, 4, 5], 12, false); // URtoDF (edges); <20160 in phase 2
const urL = K([0, 1, 2], 12, false); // URtoUL 1320; <336 in phase 2
const ubF = K([3, 4, 5], 12, false); // UBtoDF 1320; <336 in phase 2
const slOf = (fr) => (fr / 24) | 0;
const NT = 2187, NF = 2048, NR = 11880, NS = 495, NU = 20160;
const M2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
const IN2 = new Uint8Array(18);
for (const m of M2) IN2[m] = 1;
const N1 = Array.from({ length: 7 }, (_, l) => { const o = []; for (let f = 0; f < 6; f++) if (l === 6 || (f !== l && f !== l - 3)) for (let p = 0; p < 3; p++) o.push(f * 3 + p); return o; });
const N2 = Array.from({ length: 7 }, (_, l) => M2.filter((m) => l === 6 || (((m / 3) | 0) !== l && ((m / 3) | 0) !== l - 3)));
const T = {};
function B() {
  if (T.r) return;
  const mk = (size, co, cn) => {
    const t = new Int32Array(size * 18), c = C();
    for (let i = 0; i < size; i++) {
      if (cn) co.set(c.p, i); else co.set(c.e, i);
      for (let f = 0; f < 6; f++) for (let k = 0; k < 4; k++) { A(c, f); if (k < 3) t[i * 18 + f * 3 + k] = cn ? co.get(c.p) : co.get(c.e); }
    }
    return t;
  };
  T.tw = new Int32Array(NT * 18); T.fl = new Int32Array(NF * 18);
  {
    const c = C();
    for (let i = 0; i < NT; i++) { twS(c.o, i); for (let f = 0; f < 6; f++) for (let k = 0; k < 4; k++) { A(c, f); if (k < 3) T.tw[i * 18 + f * 3 + k] = twG(c.o); } }
    for (let i = 0; i < NF; i++) { flS(c.d, i); for (let f = 0; f < 6; f++) for (let k = 0; k < 4; k++) { A(c, f); if (k < 3) T.fl[i * 18 + f * 3 + k] = flG(c.d); } }
  }
  T.fr = mk(NR, frB, false); T.uf = mk(NU, urD, true); T.ud = mk(NU, urF, false); T.ul = mk(1320, urL, false); T.ub = mk(1320, ubF, false);
  T.mg = new Int32Array(336 * 336);
  {
    const a = C(), b = C();
    for (let x = 0; x < 336; x++) for (let y = 0; y < 336; y++) {
      urL.set(a.e, x); ubF.set(b.e, y);
      let bad = false;
      for (let i = 0; i < 8; i++) if (a.e[i] !== -1) { if (b.e[i] !== -1) { bad = true; break; } b.e[i] = a.e[i]; }
      T.mg[x * 336 + y] = bad ? -1 : urF.get(b.e);
    }
  }
  const pr = (size, ms, nx) => {
    const t = new Uint8Array(size).fill(255);
    t[0] = 0; let dn = 1;
    for (let d = 0; dn < size; d++) for (let i = 0; i < size; i++) {
      if (t[i] !== d) continue;
      for (const m of ms) { const j = nx(i, m); if (t[j] === 255) { t[j] = d + 1; dn++; } }
    }
    return t;
  };
  const AL = Array.from({ length: 18 }, (_, m) => m);
  T.sF = pr(NS * NF, AL, (i, m) => { const s = i % NS, f = (i / NS) | 0; return T.fl[f * 18 + m] * NS + slOf(T.fr[(s * 24) * 18 + m]); });
  T.sT = pr(NS * NT, AL, (i, m) => { const s = i % NS, f = (i / NS) | 0; return T.tw[f * 18 + m] * NS + slOf(T.fr[(s * 24) * 18 + m]); });
  T.pU = pr(24 * NU * 2, M2, (i, m) => { const p = i % 2, s = ((i / 2) | 0) % 24, c = ((i / 2 / 24) | 0); return (T.uf[c * 18 + m] * 24 + T.fr[s * 18 + m]) * 2 + (p ^ (m % 3 === 1 ? 0 : 1)); });
  T.pD = pr(24 * NU * 2, M2, (i, m) => { const p = i % 2, s = ((i / 2) | 0) % 24, c = ((i / 2 / 24) | 0); return (T.ud[c * 18 + m] * 24 + T.fr[s * 18 + m]) * 2 + (p ^ (m % 3 === 1 ? 0 : 1)); });
  T.r = true;
}
const NODES = 35000000, MAXL = 22;
function V(cb) {
  B();
  const fl0 = flG(cb.d), tw0 = twG(cb.o), fr0 = frB.get(cb.e), sl0 = slOf(fr0);
  const uf0 = urD.get(cb.p), ul0 = urL.get(cb.e), ub0 = ubF.get(cb.e);
  let pa0 = 0;
  for (let i = 7; i >= 1; i--) for (let j = i - 1; j >= 0; j--) if (cb.p[j] > cb.p[i]) pa0 ^= 1;
  const path = new Int8Array(64);
  let best = null, bestLen = MAXL + 1, spent = 0, stop = false, first = false;
  const d1 = (fl, tw, sl) => Math.max(T.sF[NS * fl + sl], T.sT[NS * tw + sl]);
  const d2 = (ud, uf, fr, pa) => Math.max(T.pD[(24 * ud + fr) * 2 + pa], T.pU[(24 * uf + fr) * 2 + pa]);
  function p2(depth, togo, ud, uf, fr, pa, last) {
    if (++spent > NODES) { stop = true; return false; }
    if (togo === 0) return d2(ud, uf, fr, pa) === 0;
    if (d2(ud, uf, fr, pa) > togo) return false;
    for (const m of N2[last]) {
      path[depth] = m;
      if (p2(depth + 1, togo - 1, T.ud[ud * 18 + m], T.uf[uf * 18 + m], T.fr[fr * 18 + m], pa ^ (m % 3 === 1 ? 0 : 1), (m / 3) | 0)) return true;
      if (stop) return false;
    }
    return false;
  }
  function s2(d1n) {
    let uf = uf0, fr = fr0, pa = pa0, ul = ul0, ub = ub0;
    for (let i = 0; i < d1n; i++) { const m = path[i]; uf = T.uf[uf * 18 + m]; fr = T.fr[fr * 18 + m]; pa ^= (m % 3 === 1 ? 0 : 1); ul = T.ul[ul * 18 + m]; ub = T.ub[ub * 18 + m]; }
    const ud = T.mg[ul * 336 + ub];
    if (ud < 0) return;
    const fp = fr % 24, last = d1n === 0 ? 6 : (path[d1n - 1] / 3) | 0;
    for (let d2n = d2(ud, uf, fp, pa); d1n + d2n < bestLen; d2n++) {
      if (p2(d1n, d2n, ud, uf, fp, pa, last)) { best = Array.from(path.subarray(0, d1n + d2n)); bestLen = d1n + d2n; if (first) stop = true; return; }
      if (stop) return;
    }
  }
  function p1(depth, togo, fl, tw, sl, last) {
    if (++spent > NODES) { stop = true; return; }
    if (togo === 0) { if (d1(fl, tw, sl) === 0 && (depth === 0 || !IN2[path[depth - 1]])) s2(depth); return; }
    if (d1(fl, tw, sl) > togo) return;
    for (const m of N1[last]) {
      path[depth] = m;
      p1(depth + 1, togo - 1, T.fl[fl * 18 + m], T.tw[tw * 18 + m], slOf(T.fr[(sl * 24) * 18 + m]), (m / 3) | 0);
      if (stop) return;
    }
  }
  for (let d = 0; d < bestLen && !stop; d++) p1(0, d, fl0, tw0, sl0, 6);
  if (best === null) {
    spent = 0; stop = false; first = true;
    for (let d = 0; d < bestLen && !stop; d++) p1(0, d, fl0, tw0, sl0, 6);
  }
  return best;
}
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const txt = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
  const cube = Fs(txt);
  let mv = null;
  if (cube) {
    mv = V(cube);
    const chk = Fs(txt);
    Pm(chk, mv ?? []);
    if (!Sv(chk)) mv = null;
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), (mv ?? []).map(Nm).join(' ') + '\n');
}
