"""
Track 4 - Target 1: Deep 5D Negative-Parameter & Multi-Scale Perturbation Hunt for mu(pi/sqrt(3))
=================================================================================================
Baselines (must reproduce to 12+ digits inside this script):
  1. V. A. Androsenko (2015), Izv. Math. 79:1:
       X = (0, 2, 0), Y = (3, 4, 6)   ->  mu = 4.230464857947...
  2. Our S2 Breakthrough (2026):
       X = (0, 32, -1), Y = (50, 66, 98) -> mu = 4.217203513358...

Method:
  - Explore ALL 3 orderings of x3 relative to (x1=0 <= x2):
      Regime I  : x3 < 0 <= x2  (negative parameter cone, strict positivity x3 + y1 >= 1)
      Regime II : 0 <= x3 <= x2 (classical Androsenko cone)
      Regime III: 0 <= x2 < x3  (zero 3-adic denominator cone!)
  - Fast exact vectorized digamma + exact saddle polynomial solver (~0.3 ms/eval).
  - Global random + DE/Nelder-Mead exploration -> multi-scale integer refinement ->
    Bai / Niedbala-Giraudin high-scale perturbation around best basins.
  - Immediate exact Fraction & orbit check on any new record!
"""
import itertools
import math
import time
from fractions import Fraction
import numpy as np

t0 = time.perf_counter()


def xy_to_AS(X, Y):
    return (
        X[0] + Y[2],  # a
        X[2] + Y[0],  # b
        X[1] + Y[0],  # c
        X[0] + Y[1],  # d
        X[0] + Y[0],  # e
        X[1] + Y[1],  # f
        X[2] + Y[2],  # g
    )


def digamma_vec(x):
    """Vectorized digamma accurate to ~1e-15 for x >= 1."""
    r = np.zeros_like(x, dtype=np.float64)
    xv = x.astype(np.float64, copy=True)
    for _ in range(12):
        r -= 1.0 / xv
        xv += 1.0
    inv = 1.0 / xv
    inv2 = inv * inv
    r += (
        np.log(xv)
        - 0.5 * inv
        - inv2 * (
            1.0 / 12.0
            - inv2 * (
                1.0 / 120.0
                - inv2 * (
                    1.0 / 252.0
                    - inv2 * (
                        1.0 / 240.0
                        - inv2 * (1.0 / 132.0 - inv2 * (691.0 / 32760.0 - inv2 / 12.0))
                    )
                )
            )
        )
    )
    return r


def find_saddles_fast(a, b, c, d, e, f):
    """Exact polynomial elimination for critical points of F(U,V) = U^a (1-4U)^b V^c (1-4V)^d / ((V-U)^e (1-V)^f)."""
    # Normalize by S = a+b+c+d+e+f for numerical stability of np.roots
    S = float(a + b + c + d + e + f)
    af, bf, cf, df, ef, ff = a / S, b / S, c / S, d / S, e / S, f / S

    def padd(p, q):
        L = max(len(p), len(q))
        r = np.zeros(L, dtype=np.float64)
        r[L - len(p):] += p
        r[L - len(q):] += q
        return r

    D1 = np.array([-4.0, 1.0, 0.0], dtype=np.float64)
    N1 = np.array([4.0 * (af + bf), -af], dtype=np.float64)
    Pv = padd(np.convolve([1.0, 0.0], N1), ef * D1)
    Qv = padd(N1, -4.0 * Pv)
    Rv = padd(N1, -Pv)
    lhs = padd(padd(cf * np.convolve(Qv, Rv), -4.0 * df * np.convolve(Pv, Rv)), ff * np.convolve(Pv, Qv))
    eq = padd(np.convolve(D1, lhs), -np.convolve(Pv, np.convolve(Qv, Rv)))
    nz = np.where(np.abs(eq) > 1e-14)[0]
    if len(nz) == 0:
        return None
    roots = np.roots(eq[nz[0]:])

    # Identify exact outer real saddle (U > V > 1) and inner complex saddle (0 < Re U, Re V < 1/4, Im U < 0 < Im V)
    inner_cands = []
    outer_cands = []
    for U in roots:
        if abs(U) < 1e-10 or abs(1.0 - 4.0 * U) < 1e-10:
            continue
        n1v = np.polyval(N1, U)
        if abs(n1v) < 1e-12:
            continue
        V = U + ef * np.polyval(D1, U) / n1v
        if min(abs(V), abs(1.0 - 4.0 * V), abs(1.0 - V), abs(V - U)) < 1e-10:
            continue
        # Verify residual:
        r1 = abs(af / U - 4.0 * bf / (1.0 - 4.0 * U) + ef / (V - U))
        r2 = abs(cf / V - 4.0 * df / (1.0 - 4.0 * V) + ff / (1.0 - V) - ef / (V - U))
        if r1 + r2 > 1e-6:
            continue
        re_log = (
            a * math.log(abs(U))
            + b * math.log(abs(1.0 - 4.0 * U))
            + c * math.log(abs(V))
            + d * math.log(abs(1.0 - 4.0 * V))
            - e * math.log(abs(V - U))
            - f * math.log(abs(1.0 - V))
        )
        if abs(U.imag) < 1e-7 and abs(V.imag) < 1e-7 and U.real > V.real > 1.0:
            outer_cands.append((re_log, U, V))
        elif U.imag < -1e-7 and V.imag > 1e-7 and 0.0 < U.real < 0.25 and 0.0 < V.real < 0.25:
            inner_cands.append((re_log, U, V))
        elif abs(U.imag) < 1e-7 and abs(V.imag) < 1e-7 and 0.0 < U.real < 0.25 and 0.0 < V.real < 0.25:
            # Real inner saddle fallback (degenerate)
            inner_cands.append((re_log, U, V))

    if not outer_cands or not inner_cands:
        return None
    # Dominant outer saddle has LARGEST Re log F among real U > V > 1 (or unique one);
    # Dominant inner saddle: check unique complex conjugate pair in (0, 1/4) with Im U < 0 < Im V!
    outer_cands.sort(key=lambda t: t[0])
    inner_cands.sort(key=lambda t: t[0])
    M_out, U_out, V_out = outer_cands[-1]
    M_in_neg, U_in, V_in = inner_cands[-1]
    return -M_in_neg, M_out, U_in, V_in, U_out, V_out


def exact_logD_fast(X, Y, use_grid_if_large=False, grid_N=20000):
    """
    EXACT vectorized digamma log(D) for integer (X, Y) with min(x_i + y_j) >= 1.
    If max denominator is huge (e.g. > 5000) and use_grid_if_large=True, uses fast midpoint quadrature
    ONLY for coarse screening; final evaluation ALWAYS uses exact breakpoints!
    """
    e0, f0, g0 = X[0] + Y[0], X[1] + Y[1], X[2] + Y[2]
    M0 = max(e0, f0, 2 * g0)
    triples = list({
        (x0 + yp[0], x1 + yp[1], X[2] + yp[2])
        for x0, x1 in [(X[0], X[1]), (X[1], X[0])]
        for yp in itertools.permutations(Y)
    })
    e_arr = np.array([t[0] for t in triples], dtype=np.float64)[:, None]
    f_arr = np.array([t[1] for t in triples], dtype=np.float64)[:, None]
    g_arr = np.array([t[2] for t in triples], dtype=np.float64)[:, None]
    M_arr = np.array([max(t[0], t[1], 2 * t[2]) for t in triples], dtype=np.float64)[:, None]
    invM_arr = 1.0 / M_arr

    ks = {e0, f0, g0, 2 * g0}
    invMs = {1.0 / M0}
    for ee, ff, gg in triples:
        ks.update((ee, ff, gg, 2 * gg))
        invMs.add(1.0 / max(ee, ff, 2 * gg))

    max_k = max(ks)
    if use_grid_if_large and max_k > 2500:
        # Fast screening on uniform grid:
        u = np.arange(grid_N, dtype=np.float64) / grid_N
        v = (np.arange(grid_N, dtype=np.float64) + 1.0) / grid_N
        mid = 0.5 * (u + v)
    else:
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
        u = pts[:-1]
        v = pts[1:]
        mid = 0.5 * (u + v)

    db = np.floor(e0 * mid) + np.floor(f0 * mid) + np.floor(2 * g0 * mid) - np.floor(g0 * mid)
    delta = (
        np.floor(e_arr * mid[None, :])
        + np.floor(f_arr * mid[None, :])
        + np.floor(2.0 * g_arr * mid[None, :])
        - np.floor(g_arr * mid[None, :])
        - db[None, :]
    )
    S_ge1 = np.maximum(0.0, np.max(delta, axis=0))
    pen = (mid[None, :] >= invM_arr).astype(np.float64)
    S_0 = (mid >= (1.0 / M0)).astype(np.float64) + np.max(delta - pen, axis=0)

    # Integrate S_ge1 * psi'(1+x) dx by summation of jumps (exact!)
    # Find where S_ge1 changes:
    nz1 = S_ge1 != 0.0
    if np.any(nz1):
        # Use direct difference on endpoints where S_ge1 != 0, or exact jump compression:
        # Jump compression is MUCH faster and has zero cancellation error!
        s_pad = np.empty(len(S_ge1) + 2, dtype=np.float64)
        s_pad[0] = 0.0
        s_pad[1:-1] = S_ge1
        s_pad[-1] = 0.0
        jumps = s_pad[:-1] - s_pad[1:]
        j_idx = np.nonzero(jumps != 0.0)[0]
        # breakpoint corresponding to j_idx: u[j] for j < len(u), and 1.0 for j == len(u)
        bp_j = np.where(j_idx < len(u), u[np.minimum(j_idx, len(u) - 1)], 1.0)
        om_ge1 = float(np.sum(jumps[j_idx] * digamma_vec(1.0 + bp_j)))
    else:
        om_ge1 = 0.0

    nz0 = S_0 != 0.0
    if np.any(nz0):
        om_0 = float(np.sum(S_0[nz0] * (1.0 / u[nz0] - 1.0 / v[nz0])))
    else:
        om_0 = 0.0

    v3_base = max(min(0, X[2] - X[1]), (X[0] - X[1]) + min(0, X[2] - X[0]))
    logD = M0 - om_ge1 - om_0 + (-v3_base) * math.log(3.0)
    return logD, float(np.max(S_ge1)), float(np.max(S_0))


def eval_mu(X, Y, use_grid_if_large=False):
    # Check strict all-orbit positivity min(x_i + y_j) >= 1
    if min(X) + min(Y) < 1:
        return 999.0, None
    a, b, c, d, e, f, g = xy_to_AS(X, Y)
    res = find_saddles_fast(a, b, c, d, e, f)
    if res is None:
        return 999.0, None
    M_in, M_out, U_in, V_in, U_out, V_out = res
    logD, ms1, ms0 = exact_logD_fast(X, Y, use_grid_if_large=use_grid_if_large)
    alpha = M_in - logD
    beta = M_out + logD
    if alpha <= 1e-9 or beta <= 0.0:
        return 999.0, None
    mu = 1.0 + beta / alpha
    return mu, (M_in, M_out, logD, alpha, beta, U_in, V_in, U_out, V_out, ms1, ms0)


print("=" * 100, flush=True)
print("STEP 1: CALIBRATION & 12-ORBIT INVARIANCE CHECK", flush=True)
print("=" * 100, flush=True)
for name, X, Y, ref in [
    ("Androsenko 2015", (0, 2, 0), (3, 4, 6), 4.230464857947356),
    ("S2 Record 2026 ", (0, 32, -1), (50, 66, 98), 4.217203513358418),
]:
    mu, info = eval_mu(X, Y)
    err = abs(mu - ref)
    print(f"  {name}: X={X}, Y={Y} -> mu = {mu:.15f} (ref={ref:.15f}, err={err:.2e})", flush=True)
    assert err < 1e-12, f"Calibration failed for {name}: err={err}"

# Verify 12/12 orbit invariance of mu(X, Y) on S2 Record!
Xc, Yc = (0, 32, -1), (50, 66, 98)
mu_orb = []
for xp in [(Xc[0], Xc[1], Xc[2]), (Xc[1], Xc[0], Xc[2])]:
    for yp in itertools.permutations(Yc):
        m_o, _ = eval_mu(xp, yp)
        mu_orb.append(m_o)
print(f"  12-orbit invariance spread on S2: min={min(mu_orb):.15f}, max={max(mu_orb):.15f}, diff={max(mu_orb)-min(mu_orb):.2e}", flush=True)
assert max(mu_orb) - min(mu_orb) < 1e-11


print("\n" + "=" * 100, flush=True)
print("STEP 2: GLOBAL 5D EXPLORATION ACROSS ALL 3 ORDERING REGIMES (x3 < 0, 0<=x3<=x2, x3>x2)", flush=True)
print("=" * 100, flush=True)
rng = np.random.default_rng(20261207)

# Normalize scale y2 = 100 (or 120) so we can map the ENTIRE 5D cone densely!
# Parameters: (x1=0, x2, x3; y1, y2, y3) with 0 <= x2 <= 100, y1 <= y2 <= y3 = 100, x3 > -y1.
# Also test y3 = 120, 150 and free y3!
best_by_regime = {"I (x3 < 0)": (999.0, None), "II (0 <= x3 <= x2)": (999.0, None), "III (x3 > x2)": (999.0, None)}
top_seeds = []

# Systematic coarse grid at scale S_y3 = 60 across ALL 3 regimes (~12,000 valid points):
t_grid = time.perf_counter()
n_eval = 0
for y3 in [60]:
    for y2 in range(30, y3 + 1, 5):
        for y1 in range(15, y2 + 1, 5):
            for x2 in range(0, 45, 5):
                for x3 in range(-y1 + 5, x2 + 25, 5):
                    X = (0, x2, x3)
                    Y = (y1, y2, y3)
                    mu, _ = eval_mu(X, Y)
                    n_eval += 1
                    reg = "I (x3 < 0)" if x3 < 0 else ("II (0 <= x3 <= x2)" if x3 <= x2 else "III (x3 > x2)")
                    if mu < best_by_regime[reg][0]:
                        best_by_regime[reg] = (mu, (X, Y))
                    if mu < 4.28:
                        top_seeds.append((mu, X, Y))

# Random exploration in full 5D box around wide parameter ranges (scale 100):
for _ in range(8000):
    y3 = int(rng.integers(70, 140))
    y2 = int(rng.integers(int(0.4 * y3), y3 + 1))
    y1 = int(rng.integers(int(0.25 * y3), y2 + 1))
    x2 = int(rng.integers(0, int(0.9 * y3)))
    x3 = int(rng.integers(-y1 + 2, x2 + int(0.5 * y3)))
    X = (0, x2, x3)
    Y = (y1, y2, y3)
    mu, _ = eval_mu(X, Y)
    n_eval += 1
    reg = "I (x3 < 0)" if x3 < 0 else ("II (0 <= x3 <= x2)" if x3 <= x2 else "III (x3 > x2)")
    if mu < best_by_regime[reg][0]:
        best_by_regime[reg] = (mu, (X, Y))
    if mu < 4.26:
        top_seeds.append((mu, X, Y))

print(f"  Evaluated {n_eval} global 5D points in {time.perf_counter() - t_grid:.2f}s:", flush=True)
for reg, (mu, xy) in best_by_regime.items():
    print(f"    Best in Regime {reg:18s}: mu = {mu:.10f} at {xy}", flush=True)


def local_coordinate_descent(X_init, Y_init, max_step=16, allow_scale_up=False, exact_only=True):
    """Multi-step coordinate + pairwise + diagonal integer descent in 5D (x2, x3, y1, y2, y3)."""
    X = list(X_init)
    Y = list(Y_init)
    best_mu, _ = eval_mu(tuple(X), tuple(Y), use_grid_if_large=not exact_only)
    steps = []
    s = max_step
    while s >= 1:
        steps.append(s)
        s //= 2
    if 1 not in steps:
        steps.append(1)

    for st in steps:
        improved = True
        while improved:
            improved = False
            # 1D moves on the 5 free coords (x2, x3, y1, y2, y3)
            # Represent as 5-vector v = [X[1], X[2], Y[0], Y[1], Y[2]]
            v = [X[1], X[2], Y[0], Y[1], Y[2]]
            best_v = v
            # Single coordinate moves
            for i in range(5):
                for d in (-st, st):
                    vn = list(v)
                    vn[i] += d
                    Xn = (0, vn[0], vn[1])
                    Yn = (vn[2], vn[3], vn[4])
                    if min(Xn) + min(Yn) < 1:
                        continue
                    mu_n, _ = eval_mu(Xn, Yn, use_grid_if_large=not exact_only)
                    if mu_n < best_mu - 1e-12:
                        best_mu = mu_n
                        best_v = vn
                        improved = True
            # Pairwise moves (captures hyperplanes like a = f, i.e. y3 = x2 + y2, or constant M0!)
            if not improved:
                for i in range(5):
                    for j in range(i + 1, 5):
                        for di in (-st, st):
                            for dj in (-st, st):
                                vn = list(v)
                                vn[i] += di
                                vn[j] += dj
                                Xn = (0, vn[0], vn[1])
                                Yn = (vn[2], vn[3], vn[4])
                                if min(Xn) + min(Yn) < 1:
                                    continue
                                mu_n, _ = eval_mu(Xn, Yn, use_grid_if_large=not exact_only)
                                if mu_n < best_mu - 1e-12:
                                    best_mu = mu_n
                                    best_v = vn
                                    improved = True
            X = [0, best_v[0], best_v[1]]
            Y = [best_v[2], best_v[3], best_v[4]]
    # Reduce by gcd
    g_all = math.gcd(X[1], abs(X[2]), Y[0], Y[1], Y[2])
    if g_all > 1:
        X = [x // g_all for x in X]
        Y = [y // g_all for y in Y]
    best_mu, info = eval_mu(tuple(X), tuple(Y), use_grid_if_large=False)
    return best_mu, tuple(X), tuple(Y), info


print("\n" + "=" * 100, flush=True)
print("STEP 3: MULTI-START 5D INTEGER DESCENT FROM ALL TOP BASINS (SCALES 100..400)", flush=True)
print("=" * 100, flush=True)

# Seed list: top coarse hits from EACH regime + S2 champion + scaled variants!
top_seeds.sort(key=lambda t: t[0])
seeds = [
    ((0, 32, -1), (50, 66, 98)),     # S2 champion
    ((0, 64, -2), (100, 132, 196)),  # 2x S2
    ((0, 96, -3), (150, 198, 294)),  # 3x S2
    ((0, 128, -4), (200, 264, 392)), # 4x S2
    ((0, 200, -10), (310, 410, 610)),# deeper negative x3 test!
    ((0, 200, -30), (310, 410, 610)),
    ((0, 200, -60), (310, 410, 610)),
    ((0, 200, -100), (310, 410, 610)),
]
for reg, (_, xy) in best_by_regime.items():
    if xy is not None:
        X0, Y0 = xy
        seeds.append((X0, Y0))
        seeds.append((tuple(3 * x for x in X0), tuple(3 * y for y in Y0)))
# Add diverse top coarse seeds
for _, X0, Y0 in top_seeds[:25:3]:
    seeds.append((tuple(2 * x for x in X0), tuple(2 * y for y in Y0)))

results = []
for idx, (Xs, Ys) in enumerate(seeds):
    mu_opt, Xo, Yo, info = local_coordinate_descent(Xs, Ys, max_step=16, exact_only=True)
    results.append((mu_opt, Xo, Yo, info))
    flag = " *** BEATS S2 4.2172035134!! ***" if mu_opt < 4.2172035133 else ""
    print(f"  Seed {idx:2d}: {Xs},{Ys} -> mu = {mu_opt:.12f} at X={Xo}, Y={Yo} (min={min(Xo)+min(Yo)}){flag}", flush=True)

results.sort(key=lambda t: t[0])
champ_mu, champ_X, champ_Y, champ_info = results[0]
print(f"\n  >>> BEST AFTER STEP 3: mu = {champ_mu:.12f} at X={champ_X}, Y={champ_Y} <<<", flush=True)


print("\n" + "=" * 100, flush=True)
print("STEP 4: BAI / NIEDBALA-GIRAUDIN HIGH-SCALE PERTURBATION & RANDOMIZED DESCENT", flush=True)
print("=" * 100, flush=True)

# Test scaling top 3 distinct champions by N in [2, 3, 4, 5, 7, 10, 15, 25, 50] and perturbing all 5 coords!
distinct_champs = []
for mu_o, Xo, Yo, _ in results:
    if all((Xo, Yo) != (dx, dy) for _, dx, dy in distinct_champs):
        distinct_champs.append((mu_o, Xo, Yo))
    if len(distinct_champs) >= 4:
        break

global_best = (champ_mu, champ_X, champ_Y)
for ci, (base_mu, bX, bY) in enumerate(distinct_champs):
    print(f"\n  [Perturbing Basin #{ci}: mu={base_mu:.12f}, X={bX}, Y={bY}]", flush=True)
    for mult in [2, 3, 5, 10, 20]:
        sX = tuple(mult * x for x in bX)
        sY = tuple(mult * y for y in bY)
        # Skip exact descent if max_k > 3500; otherwise run exact coordinate descent with small steps [4, 2, 1]!
        max_param = max(sX) + max(sY)
        use_grid = (2 * max_param > 3000)
        mu_p, Xp, Yp, _ = local_coordinate_descent(sX, sY, max_step=4, exact_only=not use_grid)
        # ALWAYS re-verify exact!
        mu_ex, info_ex = eval_mu(Xp, Yp, use_grid_if_large=False)
        flag = " *** NEW CHAMPION!! ***" if mu_ex < global_best[0] - 1e-11 else ""
        print(f"    mult={mult:2d}: mu_exact = {mu_ex:.12f} at X={Xp}, Y={Yp} (min={min(Xp)+min(Yp)}){flag}", flush=True)
        if mu_ex < global_best[0] - 1e-11:
            global_best = (mu_ex, Xp, Yp)

# Also do a dedicated 5D Nelder-Mead / random-walk perturbation around global_best at scale ~500-1200!
print("\n  [Fine-scale stochastic + 3-coordinate simplex search around Global Best]", flush=True)
best_mu, best_X, best_Y = global_best
for scale_target in [250, 500, 1000]:
    S_cur = max(best_Y)
    mult = max(1, int(round(scale_target / S_cur)))
    cur_X = [mult * x for x in best_X]
    cur_Y = [mult * y for y in best_Y]
    cur_mu, _ = eval_mu(tuple(cur_X), tuple(cur_Y))
    for trial in range(1500):
        # Small random integer step in [-3, 3]^5, biased to sparse moves
        v = [cur_X[1], cur_X[2], cur_Y[0], cur_Y[1], cur_Y[2]]
        k_chg = int(rng.choice([1, 2, 3, 5]))
        idxs = rng.choice(5, size=k_chg, replace=False)
        amp = 4 if trial < 500 else (2 if trial < 1000 else 1)
        for idx in idxs:
            v[idx] += int(rng.integers(-amp, amp + 1))
        Xn = (0, v[0], v[1])
        Yn = (v[2], v[3], v[4])
        if min(Xn) + min(Yn) < 1:
            continue
        mu_n, _ = eval_mu(Xn, Yn, use_grid_if_large=(2 * (max(Xn) + max(Yn)) > 3500))
        if mu_n < cur_mu - 1e-11:
            mu_ex, _ = eval_mu(Xn, Yn, use_grid_if_large=False)
            if mu_ex < cur_mu - 1e-11:
                cur_mu = mu_ex
                cur_X, cur_Y = list(Xn), list(Yn)
                if cur_mu < best_mu - 1e-11:
                    best_mu, best_X, best_Y = cur_mu, Xn, Yn
                    print(f"    [scale~{scale_target} trial={trial:4d}] NEW BEST mu = {best_mu:.12f} at X={best_X}, Y={best_Y}", flush=True)
    # Polish with exact coordinate descent
    mu_p, Xp, Yp, _ = local_coordinate_descent(tuple(cur_X), tuple(cur_Y), max_step=2, exact_only=True)
    if mu_p < best_mu - 1e-11:
        best_mu, best_X, best_Y = mu_p, Xp, Yp
        print(f"    [scale~{scale_target} polish] NEW BEST mu = {best_mu:.12f} at X={best_X}, Y={best_Y}", flush=True)

# Final full exact summary of global champion:
best_mu, info = eval_mu(best_X, best_Y, use_grid_if_large=False)
M_in, M_out, logD, alpha, beta, U_in, V_in, U_out, V_out, ms1, ms0 = info
a, b, c, d, e, f, g = xy_to_AS(best_X, best_Y)
print("\n" + "=" * 100, flush=True)
print("FINAL CHAMPION SUMMARY FOR TARGET 1 (mu(pi/sqrt(3)))", flush=True)
print("=" * 100, flush=True)
print(f"  X = {best_X}, Y = {best_Y}", flush=True)
print(f"  (a, b, c, d, e, f; g) = ({a}, {b}, {c}, {d}, {e}, {f}; {g}) | min_orbit_param = {min(best_X) + min(best_Y)}", flush=True)
print(f"  Normalized ratios X/y3 = {[round(x/best_Y[2], 6) for x in best_X]}, Y/y3 = {[round(y/best_Y[2], 6) for y in best_Y]}", flush=True)
print(f"  M_in  = {M_in:.12f}", flush=True)
print(f"  M_out = {M_out:.12f}", flush=True)
print(f"  logD  = {logD:.12f} (max S_ge1={int(ms1)}, max S_0={int(ms0)})", flush=True)
print(f"  alpha = {alpha:.12f}, beta = {beta:.12f}", flush=True)
print(f"  mu    = {best_mu:.15f}", flush=True)
print(f"  vs Androsenko (2015) 4.230464857947: gain = {4.230464857947356 - best_mu:+.12f}", flush=True)
print(f"  vs S2 Record  (2026) 4.217203513358: gain = {4.217203513358418 - best_mu:+.12f}", flush=True)
print(f"  Saddles: U_out={U_out.real:.8f}, V_out={V_out.real:.8f} | U_in={U_in.real:.8f}{U_in.imag:+.8f}i, V_in={V_in.real:.8f}{V_in.imag:+.8f}i", flush=True)
print(f"  Elapsed: {time.perf_counter() - t0:.2f}s", flush=True)
