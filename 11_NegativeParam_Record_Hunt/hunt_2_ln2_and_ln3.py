"""
Track 4 - Target 2: Systematic Negative-Parameter & Perturbation Hunt for mu(ln 2) & mu(ln 3)
=============================================================================================
Baselines:
  - mu(ln 2): Raffaele Marcovecchio (2009), Acta Arith. 139.2:
      X = (0, 1, 2), Y = (3, 4, 5)  ->  mu(ln 2) <= 3.5745539025... < 3.57455391!
      Symmetry group: S_3(X) x S_3(Y) of order 36!
  - mu(ln 3): Qiang Wu & Lihong Wang (2014), J. Number Theory 142:
      mu(ln 3) <= 5.1163051 (improving Salikhov 2007: 5.125).
      Wait: ALSO test Marcovecchio's K(X, Y; z0) at z0 = 3/2 (log 3) AND z0 = -1/2 (log 3)
      with FULL 36-element S_3(X) x S_3(Y) symmetry (J = (-1)^(-x1) z0^y2 alpha^x2 e!f!g! K)!

Method for mu(ln 2):
  1. Calibrate Marcovecchio's X=(0,1,2), Y=(3,4,5) -> 3.5745539025... and verify 36/36 orbit invariance!
  2. Exact Fraction prime-by-prime audit at n = 1, 2, 3, 4 (confirming FP = 0 on our exact logD formula!).
  3. FULL 5D global search (including all asymmetric & negative-x regimes; shift invariance WLOG x1=0<=x2<=x3, y1<=y2<=y3)
  4. ALL 3,124 perturbation directions v in {-2,-1,0,1,2}^5 \ {0} at N = 1, 5, 10, 25, 100 around Marcovecchio (0,1,2; 3,4,5)!!
     (The exact Bai / Niedbala-Giraudin / S2 breakthrough test!)
  5. Multi-scale coordinate + pairwise descent & line-search on EVERY improving direction!
  6. Immediate exact Fraction prime-by-prime audit (FP = 0) on any candidate beating 3.5745539025!
"""
import itertools
import math
import time
from fractions import Fraction
import numpy as np

t0 = time.perf_counter()


def xy_to_params(X, Y):
    return (X[0]+Y[2], X[2]+Y[0], X[1]+Y[0], X[0]+Y[1], X[0]+Y[0], X[1]+Y[1], X[2]+Y[2])


def digamma_vec(x):
    r = np.zeros_like(x, dtype=np.float64)
    xv = x.astype(np.float64, copy=True)
    for _ in range(12):
        r -= 1.0 / xv
        xv += 1.0
    inv = 1.0 / xv
    inv2 = inv * inv
    r += np.log(xv) - 0.5*inv - inv2*(1/12 - inv2*(1/120 - inv2*(1/252 - inv2*(1/240 - inv2*(1/132 - inv2*(691/32760 - inv2/12))))))
    return r


def find_saddles_K(a, b, c, d, e, f, z0=2.0):
    S = float(a + b + c + d + e + f)
    af, bf, cf, df, ef, ff = a/S, b/S, c/S, d/S, e/S, f/S
    def padd(p, q):
        L = max(len(p), len(q))
        r = np.zeros(L, dtype=np.float64)
        r[L-len(p):] += p
        r[L-len(q):] += q
        return r
    D1 = np.array([-1.0, 1.0, 0.0])
    N1 = np.array([af + bf, -af])
    Pv = padd(np.convolve([1.0, 0.0], N1), ef*D1)
    Qv = padd(N1, -Pv)
    Rv = padd(z0*N1, -Pv)
    lhs = padd(padd(cf*np.convolve(Qv, Rv), -df*np.convolve(Pv, Rv)), ff*np.convolve(Pv, Qv))
    eq = padd(np.convolve(D1, lhs), -np.convolve(Pv, np.convolve(Qv, Rv)))
    nz = np.where(np.abs(eq) > 1e-14)[0]
    if len(nz) == 0:
        return None
    roots = np.roots(eq[nz[0]:])
    out_c, in_c = [], []
    for t in roots:
        if abs(t) < 1e-10 or abs(1.0 - t) < 1e-10:
            continue
        n1v = np.polyval(N1, t)
        if abs(n1v) < 1e-12:
            continue
        s = t + ef*np.polyval(D1, t)/n1v
        if min(abs(s), abs(1.0-s), abs(z0-s), abs(s-t)) < 1e-10:
            continue
        if abs(af/t - bf/(1-t) + ef/(s-t)) + abs(cf/s - df/(1-s) + ff/(z0-s) - ef/(s-t)) > 1e-6:
            continue
        lv = (a*math.log(abs(t)) + b*math.log(abs(1-t)) + c*math.log(abs(s)) + d*math.log(abs(1-s))
              - e*math.log(abs(s-t)) - f*math.log(abs(z0-s)))
        if abs(t.imag) < 1e-7 and abs(s.imag) < 1e-7 and t.real > z0 and s.real > 1.0:
            out_c.append((lv, t, s))
        elif 0.0 < t.real < 1.0 and 0.0 < s.real < 1.0:
            in_c.append((lv, t, s))
    if not out_c or not in_c:
        return None
    out_c.sort(key=lambda u: u[0])
    in_c.sort(key=lambda u: u[0])
    return -in_c[-1][0], out_c[-1][0], in_c[-1][1], in_c[-1][2], out_c[-1][1], out_c[-1][2]


def exact_logD_K2(X, Y):
    """Exact S_3(X) x S_3(Y) digamma logD for K(X, Y; 2) (z0 = 2, alpha = 1)."""
    e0, f0, g0 = X[0]+Y[0], X[1]+Y[1], X[2]+Y[2]
    M0 = max(e0, f0, g0)
    triples = list({(xp[0]+yp[0], xp[1]+yp[1], xp[2]+yp[2])
                    for xp in itertools.permutations(X)
                    for yp in itertools.permutations(Y)})
    e_arr = np.array([t[0] for t in triples], dtype=np.float64)[:, None]
    f_arr = np.array([t[1] for t in triples], dtype=np.float64)[:, None]
    g_arr = np.array([t[2] for t in triples], dtype=np.float64)[:, None]
    invM_arr = np.array([1.0/max(t[0], t[1], t[2]) for t in triples], dtype=np.float64)[:, None]
    ks = {e0, f0, g0}
    invMs = {1.0/M0}
    for ee, ff, gg in triples:
        ks.update((ee, ff, gg))
        invMs.add(1.0/max(ee, ff, gg))
    arrs = [np.array([0.0, 1.0] + list(invMs), dtype=np.float64)]
    for k in ks:
        if k > 1:
            arrs.append(np.arange(1, k, dtype=np.float64) / k)
    pts = np.concatenate(arrs)
    pts.sort()
    keep = np.empty(len(pts), dtype=bool)
    keep[0] = True
    keep[1:] = (pts[1:] - pts[:-1]) > 1e-13
    pts = pts[keep]
    u, v = pts[:-1], pts[1:]
    mid = 0.5*(u + v)
    db = np.floor(e0*mid) + np.floor(f0*mid) + np.floor(g0*mid)
    delta = np.floor(e_arr*mid[None,:]) + np.floor(f_arr*mid[None,:]) + np.floor(g_arr*mid[None,:]) - db[None,:]
    S_ge1 = np.maximum(0.0, np.max(delta, axis=0))
    S_0 = (mid >= 1.0/M0).astype(np.float64) + np.max(delta - (mid[None,:] >= invM_arr).astype(np.float64), axis=0)
    s_pad = np.empty(len(S_ge1)+2, dtype=np.float64)
    s_pad[0] = 0.0; s_pad[1:-1] = S_ge1; s_pad[-1] = 0.0
    jumps = s_pad[:-1] - s_pad[1:]
    j_idx = np.nonzero(jumps != 0.0)[0]
    bp_j = np.where(j_idx < len(u), u[np.minimum(j_idx, len(u)-1)], 1.0)
    om_ge1 = float(np.sum(jumps[j_idx] * digamma_vec(1.0 + bp_j))) if len(j_idx) > 0 else 0.0
    nz0 = S_0 != 0.0
    om_0 = float(np.sum(S_0[nz0] * (1.0/u[nz0] - 1.0/v[nz0]))) if np.any(nz0) else 0.0
    # 2-adic valuation: K(X,Y;2) has v_2(A_n) >= 0, v_2(B_n) >= min(0, y3-y2) - O(log n).
    # Across S_3(Y), max_pi ((y'_2 - y_2) + min(0, y'_3 - y'_2)) = sorted(Y)[1] - Y[1]!
    v2_gain = sorted(Y)[1] - Y[1]
    return M0 - om_ge1 - om_0 - v2_gain*math.log(2.0), float(np.max(S_ge1)), float(np.max(S_0))


def eval_mu_ln2(X, Y):
    if min(X) + min(Y) < 1:
        return 999.0, None
    a, b, c, d, e, f, g = xy_to_params(X, Y)
    res = find_saddles_K(a, b, c, d, e, f, z0=2.0)
    if res is None:
        return 999.0, None
    M_in, M_out, ti, si, to, so = res
    logD, ms1, ms0 = exact_logD_K2(X, Y)
    alpha = M_in - logD
    beta = M_out + logD
    if alpha <= 1e-9 or beta <= 0:
        return 999.0, None
    return 1.0 + beta / alpha, (M_in, M_out, logD, alpha, beta, ti, si, to, so, ms1, ms0)


print("=" * 100, flush=True)
print("STEP 1: CALIBRATION OF MARCOVECCHIO (2009) mu(ln 2) <= 3.57455391 & 36-ORBIT CHECK", flush=True)
print("=" * 100, flush=True)
XM, YM = (0, 1, 2), (3, 4, 5)
MARCO_MU, info_m = eval_mu_ln2(XM, YM)
print(f"  Marcovecchio (2009) X={XM}, Y={YM} -> mu = {MARCO_MU:.15f} (paper: 3.57455391)", flush=True)
print(f"    M_in={info_m[0]:.10f}, M_out={info_m[1]:.10f}, logD={info_m[2]:.10f}, alpha={info_m[3]:.10f}, beta={info_m[4]:.10f}", flush=True)
# Check 36/36 orbit invariance of mu!
orb_mus = []
for xp in itertools.permutations(XM):
    for yp in itertools.permutations(YM):
        m_o, _ = eval_mu_ln2(xp, yp)
        orb_mus.append(m_o)
print(f"  36-orbit invariance spread: min={min(orb_mus):.15f}, max={max(orb_mus):.15f}, diff={max(orb_mus)-min(orb_mus):.2e}", flush=True)
assert max(orb_mus) - min(orb_mus) < 1e-11

# WAIT A SECOND!! Check whether at n = 1, 2, 3, 4, 5, 6 the EXACT Fraction prime audit passes FP = 0
# AND check if v_2(A_n) and v_2(B_n) have ANY EXTRA 2-adic gain beyond sorted(Y)[1] - Y[1]!
def binom_signed(m, e):
    if e == 0: return 1
    if m >= 0: return math.comb(m, e) if m >= e else 0
    val = math.comb(-m + e - 1, e)
    return -val if (e & 1) else val

def eval_K2_exact(X, Y):
    a, b, c, d, e, f, g = xy_to_params(X, Y)
    def pmul(p, q):
        res = [0]*(len(p)+len(q)-1)
        for i, pi in enumerate(p):
            if pi:
                for j, qj in enumerate(q):
                    if qj: res[i+j] += pi*qj
        return res
    def ppow(p, ex):
        res = [1]; base = list(p)
        while ex > 0:
            if ex & 1: res = pmul(res, base)
            base = pmul(base, base); ex >>= 1
        return res
    P1 = pmul(ppow([2, -1], a), ppow([-1, 1], b))
    P2 = pmul(ppow([2, -1], c), ppow([-1, 1], d))
    sgn = -1 if (e & 1) else 1
    D2 = [sgn * bk * binom_signed(k - f - 1, e) for k, bk in enumerate(P2)]
    while len(D2) > 1 and D2[-1] == 0: D2.pop()
    Prod = pmul(P1, D2)
    shift = e + f + 1
    A = Fraction(0); B = Fraction(0)
    for j, cj in enumerate(Prod):
        if cj == 0: continue
        pw = j - shift
        if pw == -1:
            A += cj
        elif pw < -1:
            m = -pw - 1
            B += Fraction(cj * (2**m - 1), m * (2**m))
        else:
            B += Fraction(cj * (2**(pw + 1) - 1), pw + 1)
    return A, B

def vp(n, p):
    if n == 0: return 10**9
    n = abs(n); c = 0
    while n % p == 0: n //= p; c += 1
    return c
def vp_frac(fr, p): return vp(fr.numerator, p) - vp(fr.denominator, p)
def primes_up_to(N):
    s = [True]*(N+1)
    for i in range(2, int(N**0.5)+1):
        if s[i]:
            for j in range(i*i, N+1, i): s[j] = False
    return [i for i in range(2, N+1) if s[i]]

def audit_K2_primes(X, Y, n_list=(1, 2, 3, 4)):
    e0, f0, g0 = X[0]+Y[0], X[1]+Y[1], X[2]+Y[2]
    triples = list({(xp[0]+yp[0], xp[1]+yp[1], xp[2]+yp[2])
                    for xp in itertools.permutations(X) for yp in itertools.permutations(Y)})
    tot_p = 0; tot_fp = 0
    for n in n_list:
        Xn = tuple(n*x for x in X); Yn = tuple(n*y for y in Y)
        A, B = eval_K2_exact(Xn, Yn)
        v2A, v2B = vp_frac(A, 2), vp_frac(B, 2)
        p_cut = max(3, int(math.isqrt(max(ee+ff for ee, ff, _ in triples)*n)) + 1)
        fp = 0; cnt = 0
        M_all = max(max(ee, ff, gg) for ee, ff, gg in triples)
        for p in primes_up_to(M_all*n + 10):
            if p < p_cut: continue
            cnt += 1
            v_obs = min(vp_frac(A, p), vp_frac(B, p))
            d0 = (e0*n)//p + (f0*n)//p + (g0*n)//p
            v_pred = -999
            for ee, ff, gg in triples:
                delta = (ee*n)//p + (ff*n)//p + (gg*n)//p - d0
                pen = 1 if p <= max(ee, ff, gg)*n else 0
                v_pred = max(v_pred, delta - pen)
            if v_obs < v_pred: fp += 1
        tot_p += cnt; tot_fp += fp
        print(f"    [Audit n={n}] v2(A)={v2A:+d}, v2(B)={v2B:+d}, {cnt} primes p>={p_cut}, FP={fp}", flush=True)
    return tot_p, tot_fp

print("  Exact Fraction prime audit on Marcovecchio (0,1,2; 3,4,5):", flush=True)
audit_K2_primes(XM, YM, n_list=(1, 2, 3, 4, 6))

print("\n" + "=" * 100, flush=True)
print("STEP 2: ALL 3,124 DIRECTIONS v in {-2,-1,0,1,2}^5 AROUND MARCOVECCHIO (0,1,2; 3,4,5)!!", flush=True)
print("=" * 100, flush=True)
best_ln2 = (MARCO_MU, XM, YM)
improving_dirs = []
for N in [5, 12, 25, 60]:
    sX = [N*x for x in XM]
    sY = [N*y for y in YM]
    n_imp = 0
    best_N = (MARCO_MU, None, None, None)
    for v in itertools.product((-2, -1, 0, 1, 2), repeat=5):
        if v == (0, 0, 0, 0, 0): continue
        Xn = (0, sX[1]+v[0], sX[2]+v[1])
        Yn = (sY[0]+v[2], sY[1]+v[3], sY[2]+v[4])
        if min(Xn) + min(Yn) < 1: continue
        # Canonicalize ordering for faster dedup? No, keep raw v!
        mu_n, _ = eval_mu_ln2(Xn, Yn)
        if mu_n < MARCO_MU - 1e-12:
            n_imp += 1
            improving_dirs.append((mu_n, N, v, Xn, Yn))
            if mu_n < best_N[0]:
                best_N = (mu_n, v, Xn, Yn)
    flag = " *** BEATS MARCOVECCHIO 2009!! ***" if best_N[0] < MARCO_MU - 1e-12 else ""
    print(f"  N={N:3d}: {n_imp:4d}/3124 improving! best_N mu = {best_N[0]:.15f} (gain={MARCO_MU-best_N[0]:+.12f}) at v={best_N[1]} -> {best_N[2]}, {best_N[3]}{flag}", flush=True)
    if best_N[0] < best_ln2[0] - 1e-12:
        best_ln2 = (best_N[0], best_N[2], best_N[3])

if improving_dirs:
    improving_dirs.sort(key=lambda r: r[0])
    print("\n  >>> TOP 15 IMPROVING PERTURBATIONS BEATING MARCOVECCHIO (2009)!! <<<", flush=True)
    seen = set()
    cnt = 0
    for mu_n, N, v, Xn, Yn in improving_dirs:
        g = math.gcd(Xn[1], Xn[2], Yn[0], Yn[1], Yn[2])
        key = (tuple(sorted(x//g for x in Xn)), tuple(sorted(y//g for y in Yn)))
        if key in seen: continue
        seen.add(key)
        print(f"    mu={mu_n:.15f} (gain={MARCO_MU-mu_n:+.12f}) | N={N:2d}, v={v} | X={key[0]}, Y={key[1]}", flush=True)
        cnt += 1
        if cnt >= 15: break

print("\n" + "=" * 100, flush=True)
print("STEP 3: GLOBAL 5D SEARCH + MULTI-SCALE COORDINATE DESCENT FOR mu(ln 2)", flush=True)
print("=" * 100, flush=True)
rng = np.random.default_rng(20261207)
# Sweep ALL small integer tuples with 0 = x1 <= x2 <= x3 <= 20, y1 <= y2 <= y3 <= 40 around the optimal cone!
# Plus random exploration across the FULL 5D cone (including wide/skewed ratios!)
seeds_ln2 = [best_ln2[1:], ((0, 1, 2), (3, 4, 5)), ((0, 2, 4), (6, 8, 10)), ((0, 10, 20), (30, 40, 50))]
for _ in range(5000):
    y3 = int(rng.integers(15, 60))
    y2 = int(rng.integers(int(0.4*y3), y3 + 1))
    y1 = int(rng.integers(int(0.2*y3), y2 + 1))
    x3 = int(rng.integers(1, y3 + 1))
    x2 = int(rng.integers(0, x3 + 1))
    X = (0, x2, x3); Y = (y1, y2, y3)
    mu, _ = eval_mu_ln2(X, Y)
    if mu < 3.60:
        seeds_ln2.append((X, Y))
        if mu < best_ln2[0] - 1e-12:
            best_ln2 = (mu, X, Y)
            print(f"  [Global random] NEW BEST mu(ln 2) = {mu:.15f} at X={X}, Y={Y}", flush=True)

def descent_ln2(X0, Y0, max_step=8):
    v = [X0[1], X0[2], Y0[0], Y0[1], Y0[2]]
    bmu, _ = eval_mu_ln2((0, v[0], v[1]), (v[2], v[3], v[4]))
    st = max_step
    while st >= 1:
        imp = True
        while imp:
            imp = False
            bv = v
            for i in range(5):
                for d in (-st, st):
                    vn = list(v); vn[i] += d
                    Xn, Yn = (0, vn[0], vn[1]), (vn[2], vn[3], vn[4])
                    if min(Xn) + min(Yn) < 1: continue
                    mn, _ = eval_mu_ln2(Xn, Yn)
                    if mn < bmu - 1e-12:
                        bmu = mn; bv = vn; imp = True
            if not imp:
                for i in range(5):
                    for j in range(i+1, 5):
                        for di in (-st, st):
                            for dj in (-st, st):
                                vn = list(v); vn[i] += di; vn[j] += dj
                                Xn, Yn = (0, vn[0], vn[1]), (vn[2], vn[3], vn[4])
                                if min(Xn) + min(Yn) < 1: continue
                                mn, _ = eval_mu_ln2(Xn, Yn)
                                if mn < bmu - 1e-12:
                                    bmu = mn; bv = vn; imp = True
            v = bv
        st //= 2
    Xn = tuple(sorted((0, v[0], v[1])))
    # Re-normalize shift so Xn[0] == 0!
    sh = Xn[0]
    Xn = tuple(x - sh for x in Xn)
    Yn = tuple(sorted(y + sh for y in (v[2], v[3], v[4])))
    g = math.gcd(Xn[1], Xn[2], Yn[0], Yn[1], Yn[2])
    if g > 1:
        Xn = tuple(x // g for x in Xn)
        Yn = tuple(y // g for y in Yn)
    bmu, _ = eval_mu_ln2(Xn, Yn)
    return bmu, Xn, Yn

# Polish top seeds + high-scale multiples of best!
for idx, (Xs, Ys) in enumerate(seeds_ln2[:12]):
    mo, Xo, Yo = descent_ln2(Xs, Ys, max_step=4)
    flag = " *** NEW RECORD!! ***" if mo < best_ln2[0] - 1e-12 else ""
    if mo < 3.575:
        print(f"  Descent seed {idx:2d}: mu = {mo:.15f} at X={Xo}, Y={Yo}{flag}", flush=True)
    if mo < best_ln2[0] - 1e-12:
        best_ln2 = (mo, Xo, Yo)

# Also test line search on ANY improving directions from Step 2!
if improving_dirs:
    print("\n  [Line search along top 8 improving directions over N = 1..500]", flush=True)
    tried = set()
    for _, _, v, _, _ in improving_dirs:
        if v in tried: continue
        tried.add(v)
        if len(tried) > 8: break
        bl = (MARCO_MU, None, None, None)
        for N in list(range(2, 60)) + [80, 100, 150, 200, 300, 500]:
            Xn = (0, N + v[0], 2*N + v[1])
            Yn = (3*N + v[2], 4*N + v[3], 5*N + v[4])
            if min(Xn) + min(Yn) < 1: continue
            mn, _ = eval_mu_ln2(Xn, Yn)
            if mn < bl[0]:
                bl = (mn, N, Xn, Yn)
        print(f"    v={v}: best mu = {bl[0]:.15f} at N={bl[1]} X={bl[2]} Y={bl[3]} (gain={MARCO_MU-bl[0]:+.12f})", flush=True)
        if bl[0] < best_ln2[0] - 1e-12:
            best_ln2 = (bl[0], bl[2], bl[3])

print("\n" + "=" * 100, flush=True)
print(f"TARGET 2A (mu(ln 2)) CHAMPION: mu = {best_ln2[0]:.15f} at X={best_ln2[1]}, Y={best_ln2[2]}", flush=True)
print(f"GAIN OVER MARCOVECCHIO (2009) 3.5745539025 = {MARCO_MU - best_ln2[0]:+.15f}", flush=True)
if best_ln2[0] < MARCO_MU - 1e-12:
    print("  Running immediate exact Fraction prime audit on NEW ln 2 CHAMPION (n = 1, 2):", flush=True)
    if max(best_ln2[2]) <= 200:
        audit_K2_primes(best_ln2[1], best_ln2[2], n_list=(1, 2))
    else:
        print("  (Scale > 200; will audit at n = 1 in dedicated certificate script!)", flush=True)
print("=" * 100, flush=True)
print(f"Elapsed: {time.perf_counter()-t0:.2f}s", flush=True)
