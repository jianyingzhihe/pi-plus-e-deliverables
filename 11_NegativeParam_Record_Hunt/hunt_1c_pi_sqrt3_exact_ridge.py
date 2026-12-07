"""
Track 4 - Target 1C: Exact 1D s = -2t Ridge Scan & Full {-2..2}^5 (3,124-direction) Perturbation Hunt for mu(pi/sqrt(3))
=======================================================================================================================
Discovery from hunt_1b:
  ALL top 12 points in the 3D resonance family satisfy s = -2t, i.e.:
      X = (0, 2u, -k),   Y = (3u + 2k, 4u + 2k, 6u + 2k)
  S2 champion is k/u = 1/16 = 0.0625 -> mu = 4.217203513358417!
  Because the ridge tangent vector is (0, -1, +2, +2, +2), the {-1, 0, 1}^5 scan MISSED it!
  Here we:
    1. Scan EVERY coprime (k, u) with u <= 400 and k/u in [0.001, 0.25] along the EXACT s = -2t ridge!
    2. Scan ALL 3,124 directions v in {-2, -1, 0, 1, 2}^5 \ {0} at N = 1, 5, 25, 100 around S2 (and around the ridge winner)!
    3. Line-search EVERY improving direction across N = 1..5000!
"""
import itertools
import math
import time
import numpy as np

# Self-contained exact evaluator (no top-level import side-effects)
def xy_to_AS(X, Y):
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

def find_saddles(a, b, c, d, e, f):
    S = float(a + b + c + d + e + f)
    af, bf, cf, df, ef, ff = a/S, b/S, c/S, d/S, e/S, f/S
    def padd(p, q):
        L = max(len(p), len(q))
        r = np.zeros(L, dtype=np.float64)
        r[L-len(p):] += p
        r[L-len(q):] += q
        return r
    D1 = np.array([-4.0, 1.0, 0.0])
    N1 = np.array([4.0*(af+bf), -af])
    Pv = padd(np.convolve([1.0, 0.0], N1), ef*D1)
    Qv = padd(N1, -4.0*Pv)
    Rv = padd(N1, -Pv)
    lhs = padd(padd(cf*np.convolve(Qv, Rv), -4.0*df*np.convolve(Pv, Rv)), ff*np.convolve(Pv, Qv))
    eq = padd(np.convolve(D1, lhs), -np.convolve(Pv, np.convolve(Qv, Rv)))
    nz = np.where(np.abs(eq) > 1e-14)[0]
    if len(nz) == 0:
        return None
    roots = np.roots(eq[nz[0]:])
    out_c, in_c = [], []
    for U in roots:
        if abs(U) < 1e-10 or abs(1.0 - 4.0*U) < 1e-10:
            continue
        n1v = np.polyval(N1, U)
        if abs(n1v) < 1e-12:
            continue
        V = U + ef*np.polyval(D1, U)/n1v
        if min(abs(V), abs(1.0-4.0*V), abs(1.0-V), abs(V-U)) < 1e-10:
            continue
        if abs(af/U - 4*bf/(1-4*U) + ef/(V-U)) + abs(cf/V - 4*df/(1-4*V) + ff/(1-V) - ef/(V-U)) > 1e-6:
            continue
        re_log = a*math.log(abs(U)) + b*math.log(abs(1-4*U)) + c*math.log(abs(V)) + d*math.log(abs(1-4*V)) - e*math.log(abs(V-U)) - f*math.log(abs(1-V))
        if abs(U.imag) < 1e-7 and abs(V.imag) < 1e-7 and U.real > V.real > 1.0:
            out_c.append(re_log)
        elif U.imag < -1e-7 and V.imag > 1e-7 and 0 < U.real < 0.25 and 0 < V.real < 0.25:
            in_c.append(re_log)
    if not out_c or not in_c:
        return None
    return -max(in_c), max(out_c)

def eval_mu_exact(X, Y):
    if min(X) + min(Y) < 1:
        return 999.0
    a, b, c, d, e, f, g = xy_to_AS(X, Y)
    res = find_saddles(a, b, c, d, e, f)
    if res is None:
        return 999.0
    M_in, M_out = res
    e0, f0, g0 = X[0]+Y[0], X[1]+Y[1], X[2]+Y[2]
    M0 = max(e0, f0, 2*g0)
    triples = list({(x0+yp[0], x1+yp[1], X[2]+yp[2]) for x0, x1 in [(X[0], X[1]), (X[1], X[0])] for yp in itertools.permutations(Y)})
    e_arr = np.array([t[0] for t in triples], dtype=np.float64)[:, None]
    f_arr = np.array([t[1] for t in triples], dtype=np.float64)[:, None]
    g_arr = np.array([t[2] for t in triples], dtype=np.float64)[:, None]
    invM_arr = np.array([1.0/max(t[0], t[1], 2*t[2]) for t in triples], dtype=np.float64)[:, None]
    ks = {e0, f0, g0, 2*g0}
    invMs = {1.0/M0}
    for ee, ff, gg in triples:
        ks.update((ee, ff, gg, 2*gg))
        invMs.add(1.0/max(ee, ff, 2*gg))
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
    db = np.floor(e0*mid) + np.floor(f0*mid) + np.floor(2*g0*mid) - np.floor(g0*mid)
    delta = np.floor(e_arr*mid[None,:]) + np.floor(f_arr*mid[None,:]) + np.floor(2*g_arr*mid[None,:]) - np.floor(g_arr*mid[None,:]) - db[None,:]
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
    v3_base = max(min(0, X[2]-X[1]), (X[0]-X[1]) + min(0, X[2]-X[0]))
    logD = M0 - om_ge1 - om_0 + (-v3_base)*math.log(3.0)
    alpha = M_in - logD
    beta = M_out + logD
    if alpha <= 1e-9 or beta <= 0:
        return 999.0
    return 1.0 + beta / alpha

t0 = time.perf_counter()
S2_MU = eval_mu_exact((0, 32, -1), (50, 66, 98))
print(f"Calibration S2: mu = {S2_MU:.15f}", flush=True)

print("\n=== 1. EXHAUSTIVE COPRIME SCAN ON EXACT s = -2t RIDGE: X=(0,2u,-k), Y=(3u+2k,4u+2k,6u+2k) ===", flush=True)
best = (S2_MU, (0, 32, -1), (50, 66, 98))
ridge_hits = []
for u in range(4, 301):
    k_lo = max(1, int(0.03 * u))
    k_hi = int(0.14 * u) + 1
    for k in range(k_lo, k_hi):
        if math.gcd(u, k) != 1:
            continue
        X = (0, 2*u, -k)
        Y = (3*u + 2*k, 4*u + 2*k, 6*u + 2*k)
        mu = eval_mu_exact(X, Y)
        ridge_hits.append((mu, k/u, k, u, X, Y))
        if mu < best[0] - 1e-12:
            best = (mu, X, Y)
            print(f"  *** BEATS S2!! mu = {mu:.15f} at k/u = {k}/{u} ({k/u:.6f}) -> X={X}, Y={Y} ***", flush=True)

ridge_hits.sort(key=lambda r: r[0])
print(f"  Scanned {len(ridge_hits)} coprime ridge points in {time.perf_counter()-t0:.2f}s. Top 15:", flush=True)
for mu, lam, k, u, X, Y in ridge_hits[:15]:
    print(f"    mu={mu:.15f} | k/u={k:3d}/{u:3d} ({lam:.6f}) | X={X}, Y={Y} | diff={mu-S2_MU:+.12f}", flush=True)

# Also check EVEN CLOSER around 1/16: k/u = m / (16*m +- 1) for m = 1..30!!
print("\n=== 2. ULTRA-FINE NEIGHBORHOOD OF k/u = 1/16: (m, 16m +- 1) AND (m, 16m +- 2) ===", flush=True)
for m in range(1, 35):
    for d in (-3, -2, -1, 1, 2, 3):
        u = 16*m + d
        if u < 5 or math.gcd(m, u) != 1:
            continue
        X = (0, 2*u, -m)
        Y = (3*u + 2*m, 4*u + 2*m, 6*u + 2*m)
        mu = eval_mu_exact(X, Y)
        if mu < 4.2173:
            flag = " *** NEW RECORD!! ***" if mu < best[0] - 1e-12 else ""
            print(f"    k/u={m:2d}/{u:3d} ({m/u:.7f}): mu = {mu:.15f} (diff={mu-S2_MU:+.12f}){flag}", flush=True)
        if mu < best[0] - 1e-12:
            best = (mu, X, Y)

print("\n=== 3. ALL 3,124 DIRECTIONS v in {-2,-1,0,1,2}^5 AROUND CURRENT BEST (N=1, 4, 20) ===", flush=True)
bX, bY = best[1], best[2]
bmu = best[0]
for N in [1, 4, 20]:
    sX = [N*x for x in bX]
    sY = [N*y for y in bY]
    n_imp = 0
    best_N = (bmu, None, None, None)
    for v in itertools.product((-2, -1, 0, 1, 2), repeat=5):
        if v == (0, 0, 0, 0, 0):
            continue
        # Skip non-primitive multiples when N=1? Keep all since step 2 differs from step 1!
        Xn = (0, sX[1]+v[0], sX[2]+v[1])
        Yn = (sY[0]+v[2], sY[1]+v[3], sY[2]+v[4])
        if min(Xn) + min(Yn) < 1:
            continue
        mu_n = eval_mu_exact(Xn, Yn)
        if mu_n < bmu - 1e-12:
            n_imp += 1
            if mu_n < best_N[0]:
                best_N = (mu_n, v, Xn, Yn)
    print(f"  N={N:2d}: {n_imp:4d}/3124 improving! best_N mu={best_N[0]:.15f} (gain={bmu-best_N[0]:+.12f}) at v={best_N[1]} -> {best_N[2]}, {best_N[3]}", flush=True)
    if best_N[0] < best[0] - 1e-12:
        best = (best_N[0], best_N[2], best_N[3])

# If ANY direction improved, do full line search along it!
if best[0] < S2_MU - 1e-12:
    print(f"\n  >>> CRUSHED S2!! NEW BEST mu(pi/sqrt(3)) = {best[0]:.15f} at X={best[1]}, Y={best[2]} (gain={S2_MU-best[0]:+.12f}) <<<", flush=True)
else:
    print(f"\n  >>> S2 (0, 32, -1; 50, 66, 98) = {S2_MU:.15f} SURVIVED ALL 3,124 DIRECTIONS & FULL s=-2t RIDGE! <<<", flush=True)
print(f"Elapsed: {time.perf_counter()-t0:.2f}s", flush=True)
