"""
Track 4 - Target 3B:
  1. Exact Fraction prime-by-prime audit (FP = 0) of Rhin-Viola (1996) X2 = (9,11,13,15,17) -> 5.441242507451!
  2. Full 3,124-direction v in {-2..2}^5 & Bai/Niedbala-Giraudin high-scale perturbation hunt on Rhin-Viola (1996)!
  3. Test Whipple's exact 5F4(-1) <-> 3F2(1) identity (Zudilin 2014 "Two hypergeometric tales"!) in mpmath
     and build the exact Zudilin (2014) 5.09541179 engine!
"""
import itertools
import math
import time
from fractions import Fraction
import numpy as np
import mpmath as mp

t0 = time.perf_counter()


def digamma_vec(x):
    r = np.zeros_like(x, dtype=np.float64)
    xv = x.astype(np.float64, copy=True)
    for _ in range(12): r -= 1.0/xv; xv += 1.0
    inv = 1.0/xv; inv2 = inv*inv
    r += np.log(xv) - 0.5*inv - inv2*(1/12 - inv2*(1/120 - inv2*(1/252 - inv2*(1/240 - inv2*(1/132 - inv2*(691/32760 - inv2/12))))))
    return r


def eval_mu_RV96(X2):
    """Exact Rhin-Viola (1996) mu(zeta(2)) from X2 = (2x1, 2x2, 2x3, 2x4, 2x5) of common parity."""
    x1, x2, x3, x4, x5 = X2
    if (x1 ^ x5) & 1 or (x2 ^ x5) & 1 or (x3 ^ x5) & 1 or (x4 ^ x5) & 1:
        return 999.0, None
    h = (x1 + x2) // 2; i = (x3 + x4) // 2; j = (x1 + x5) // 2; k = (x2 + x3) // 2; l = (x4 + x5) // 2
    c21, c22, c23, c24, c25 = j+k-h, k+l-i, l+h-j, h+i-k, i+j-l
    c10 = (h, i, j, k, l, c21, c22, c23, c24, c25)
    if min(c10) < 1:
        return 999.0, None
    q = c25
    Aq = -float(c24 * c23)
    Bq = float(c24 * h - (k - h) * c23 - j * (h + i))
    Cq = float(h * c21)
    disc = Bq * Bq - 4.0 * Aq * Cq
    if disc <= 0:
        return 999.0, None
    sq = math.sqrt(disc)
    vals = []
    for xv in [(-Bq - sq) / (2.0 * Aq), (-Bq + sq) / (2.0 * Aq)]:
        Dv = c23 * xv + (q - h)
        Nv = (h + i) * xv - h
        yv = Nv / (xv * Dv)
        lv = (h*math.log(abs(xv)) + i*math.log(abs(1-xv)) + k*math.log(abs(yv))
              + j*math.log(abs(1-yv)) - q*math.log(abs(1 - xv*yv)))
        vals.append(lv)
    vals.sort()
    M_in = -vals[0]
    M_out = vals[1]

    c10_sorted = sorted(c10)
    M1_0, M2_0 = c10_sorted[-1], c10_sorted[-2]
    r0_base = (h, i, j, k, l)

    # All 12 distinct pentagon multisets in K_5:
    # Actually enumerate the 12 pentagons of {0,1,2,3,4} directly (much faster than 120 perms!):
    # Fix vertex 0, choose its 2 neighbors {a, b} (C(4,2)=6 choices), and order the remaining 2 vertices (2 choices) -> 12!
    # Wait: precompute the 12 edge-index lists!
    orb = []
    for a in range(1, 5):
        for b in range(a + 1, 5):
            rem = [v for v in range(1, 5) if v != a and v != b]
            for c, d in [(rem[0], rem[1]), (rem[1], rem[0])]:
                # 5-cycle: 0 - a - c - d - b - 0
                orb.append((
                    (X2[0] + X2[a]) // 2,
                    (X2[a] + X2[c]) // 2,
                    (X2[c] + X2[d]) // 2,
                    (X2[d] + X2[b]) // 2,
                    (X2[b] + X2[0]) // 2,
                ))
    r_arr = np.array(orb, dtype=np.float64)

    ks = set(c10)
    arrs = [np.array([0.0, 1.0, 1.0 / M1_0, 1.0 / M2_0], dtype=np.float64)]
    for kv in ks:
        if kv > 1:
            arrs.append(np.arange(1, kv, dtype=np.float64) / kv)
    pts = np.concatenate(arrs); pts.sort()
    keep = np.empty(len(pts), dtype=bool); keep[0] = True; keep[1:] = (pts[1:] - pts[:-1]) > 1e-13
    pts = pts[keep]
    u, v = pts[:-1], pts[1:]; mid = 0.5 * (u + v)

    db = sum(np.floor(val * mid) for val in r0_base)
    delta = db[None, :] - np.sum(np.floor(r_arr[:, :, None] * mid[None, None, :]), axis=1)
    S_ge1 = np.maximum(0.0, np.max(delta, axis=0))
    S_0 = S_ge1.copy()

    s_pad = np.empty(len(S_ge1) + 2, dtype=np.float64)
    s_pad[0] = 0.0; s_pad[1:-1] = S_ge1; s_pad[-1] = 0.0
    jumps = s_pad[:-1] - s_pad[1:]
    j_idx = np.nonzero(jumps != 0.0)[0]
    bp_j = np.where(j_idx < len(u), u[np.minimum(j_idx, len(u) - 1)], 1.0)
    om_ge1 = float(np.sum(jumps[j_idx] * digamma_vec(1.0 + bp_j))) if len(j_idx) > 0 else 0.0
    nz0 = S_0 != 0.0
    om_0 = float(np.sum(S_0[nz0] * (1.0 / u[nz0] - 1.0 / v[nz0]))) if np.any(nz0) else 0.0
    logD = (M1_0 + M2_0) - om_ge1 - om_0
    alpha = M_in - logD; beta = M_out + logD
    if alpha <= 1e-9 or beta <= 0:
        return 999.0, None
    return 1.0 + beta / alpha, (M_in, M_out, logD, alpha, beta)


RV96_X2 = (9, 11, 13, 15, 17)
RV96_MU, info_rv = eval_mu_RV96(RV96_X2)
print("=" * 100, flush=True)
print(f"CALIBRATION RHIN-VIOLA (1996): X2={RV96_X2} -> mu = {RV96_MU:.15f} (ref: 5.441242507451)", flush=True)
print("=" * 100, flush=True)

# Step 1: Test ALL 3,124 directions v in {-2,-1,0,1,2}^5 (common-parity shifts: 2*v!) at N = 1, 5, 25, 100!
# Wait: since X2 entries must all have the same parity, perturb X2 -> N * X2 + 2*v (and also + (2*v + 1))!
best_rv = (RV96_MU, RV96_X2)
for N in [2, 5, 15, 50]:
    sX = [N * x for x in RV96_X2]
    n_imp = 0
    best_N = (RV96_MU, None, None)
    for v in itertools.product((-2, -1, 0, 1, 2), repeat=5):
        if v == (0, 0, 0, 0, 0): continue
        Xn = tuple(sX[m] + 2 * v[m] for m in range(5))
        mu_n, _ = eval_mu_RV96(Xn)
        if mu_n < RV96_MU - 1e-12:
            n_imp += 1
            if mu_n < best_N[0]:
                best_N = (mu_n, v, Xn)
    flag = " *** BEATS RHIN-VIOLA 1996!! ***" if best_N[0] < RV96_MU - 1e-12 else ""
    print(f"  N={N:3d}: {n_imp:4d}/3124 improving! best_N mu = {best_N[0]:.15f} (gain={RV96_MU-best_N[0]:+.12f}) at v={best_N[1]} -> {best_N[2]}{flag}", flush=True)
    if best_N[0] < best_rv[0] - 1e-12:
        best_rv = (best_N[0], best_N[2])

# Also test odd-shift perturbations (N*X2 + v where all v_m are odd in {-3,-1,1,3} -> 1024 dirs) at N = 2, 10, 40!
print("\n  [Testing odd-parity shift directions v in {-3,-1,1,3}^5 at N=2, 10, 40]", flush=True)
for N in [2, 10, 40]:
    sX = [N * x for x in RV96_X2]
    n_imp = 0
    best_N = (RV96_MU, None, None)
    for v in itertools.product((-3, -1, 1, 3), repeat=5):
        Xn = tuple(sX[m] + v[m] for m in range(5))
        mu_n, _ = eval_mu_RV96(Xn)
        if mu_n < RV96_MU - 1e-12:
            n_imp += 1
            if mu_n < best_N[0]:
                best_N = (mu_n, v, Xn)
    flag = " *** BEATS RHIN-VIOLA 1996!! ***" if best_N[0] < RV96_MU - 1e-12 else ""
    print(f"  N={N:3d} (odd): {n_imp:4d}/1024 improving! best_N mu = {best_N[0]:.15f} (gain={RV96_MU-best_N[0]:+.12f}) at v={best_N[1]} -> {best_N[2]}{flag}", flush=True)
    if best_N[0] < best_rv[0] - 1e-12:
        best_rv = (best_N[0], best_N[2])

# Also test NEGATIVE x1 < 0 globally in Rhin-Viola (1996) (e.g. x1 in [-x2+2, 0])!
print("\n  [Testing negative x1 < 0 cone globally in Rhin-Viola (1996) (5,000 random samples)]", flush=True)
rng = np.random.default_rng(20261207)
best_neg = (999.0, None)
for _ in range(5000):
    x5 = int(rng.integers(20, 60)) * 2
    x4 = int(rng.integers(10, x5 // 2 + 1)) * 2
    x3 = int(rng.integers(6, x4 // 2 + 1)) * 2
    x2 = int(rng.integers(4, x3 // 2 + 1)) * 2
    x1 = -int(rng.integers(1, x2 // 2)) * 2
    mu_n, _ = eval_mu_RV96((x1, x2, x3, x4, x5))
    if mu_n < best_neg[0]:
        best_neg = (mu_n, (x1, x2, x3, x4, x5))
print(f"  Best in negative-x1 cone: mu = {best_neg[0]:.10f} at X2={best_neg[1]}", flush=True)

# ==============================================================================
# STEP 2: VERIFY WHIPPLE'S 5F4(-1) <-> 3F2(1) IDENTITY (ZUDILIN 2014 TWO TALES!)
# ==============================================================================
print("\n" + "=" * 100, flush=True)
print("STEP 2: VERIFYING WHIPPLE'S 5F4(-1) <-> 3F2(1) IDENTITY (ZUDILIN 2014)", flush=True)
print("=" * 100, flush=True)
mp.mp.dps = 40
# Bailey (1935) §4.4 (2) — Whipple's transformation of very-well-poised 5F4(-1) to 3F2(1):
#   5F4(a, 1+a/2, b, c, d ; a/2, 1+a-b, 1+a-c, 1+a-d ; -1)
#   = Gamma(1+a-b) Gamma(1+a-c) / (Gamma(1+a) Gamma(1+a-b-c))
#     * 3F2(1+a-b-c, d, ... )? Wait: check Bailey's EXACT formula!
#   Actually Whipple's formula for 5F4(-1) is (DLMF 16.4.12):
#     5F4(a, 1+a/2, c, d, e ; a/2, 1+a-c, 1+a-d, 1+a-e ; -1)
#     = [Gamma(1+a-d) Gamma(1+a-e) / (Gamma(1+a) Gamma(1+a-d-e))] * 3F2(1+a-c-d, d, e ; 1+a-c, 1+a-d-e ; 1)  [NO, test!]
#   Wait: DLMF 16.4.12 / Whipple (1927):
#     5F4(a, 1+a/2, b, c, d ; a/2, 1+a-b, 1+a-c, 1+a-d ; -1)
#     = Gamma(1+a-c) Gamma(1+a-d) / (Gamma(1+a) Gamma(1+a-c-d)) * 3F2(b, c, d ; 1+a-b, 1+a-c-d ; 1)? NO, check b,c,d!
#   Wait: let's test the exact DLMF 16.4.11 / 16.4.12 formula!
#   In DLMF 16.4.12 (Whipple's transformation of 6F5(-1) -> 3F2(1)!!):
#     6F5(a, 1+a/2, b, c, d, e ; a/2, 1+a-b, 1+a-c, 1+a-d, 1+a-e ; -1)
#     WAIT: 6F5(-1) -> 3F2(1) when ONE parameter is -n, OR non-terminating:
#     For non-terminating 5F4(-1):
#       5F4(a, 1+a/2, b, c, d ; a/2, 1+a-b, 1+a-c, 1+a-d ; -1)
#       = Gamma(1+a-b) Gamma(1+a-c) / (Gamma(1+a) Gamma(1+a-b-c)) * 3F2(b, c, 1+a-b-c-d ; ...)?
#     Let's test with a=0.7, b=0.2, c=0.3, d=0.4!
a_t, b_t, c_t, d_t = mp.mpf("0.7"), mp.mpf("0.2"), mp.mpf("0.3"), mp.mpf("0.4")
lhs_5f4 = mp.hyper([a_t, 1 + a_t/2, b_t, c_t, d_t], [a_t/2, 1+a_t-b_t, 1+a_t-c_t, 1+a_t-d_t], -1)
# DLMF 16.4.11 (Whipple's 5F4(-1) -> 3F2(1)):
#   = Gamma(1+a-c) Gamma(1+a-d) / (Gamma(1+a) Gamma(1+a-c-d)) * 3F2(1+a-b-c-d? Wait: try standard!)
#   Wait: from DLMF 16.4.11:
#   5F4(a, 1+a/2, b, c, d ; a/2, 1+a-b, 1+a-c, 1+a-d ; -1)
#     = [Gamma(1+a-c) Gamma(1+a-d) / (Gamma(1+a) Gamma(1+a-c-d))] * 3F2(1+a-b-c, 1+a-b-d, ... )?
#   Check 4F3(-1) or 5F4(-1): actually Bailey (4.4.1):
#     5F4(a, 1+a/2, c, d, e ; a/2, 1+a-c, 1+a-d, 1+a-e ; 1) -> that's Dixon at z=+1 (closed form)!
#     At z=-1:
#     4F3(a, 1+a/2, b, c ; a/2, 1+a-b, 1+a-c ; -1) = Gamma(1+a-b)Gamma(1+a-c)/(Gamma(1+a)Gamma(1+a-b-c)) (closed form!)
#     5F4(a, 1+a/2, b, c, d ; a/2, 1+a-b, 1+a-c, 1+a-d ; -1) -> wait: check Whipple 7F6(1) -> 4F3(1) as one param -> infty!
#     Take 7F6(a, 1+a/2, b, c, d, e, f ; a/2, 1+a-b, 1+a-c, 1+a-d, 1+a-e, 1+a-f ; 1)
#       = Gamma(1+a-e)Gamma(1+a-f)Gamma(1+a-d-e-f)... ->
#     Let f -> infty in 7F6(1) -> gives 6F5(-1) = prefactor * 3F2(1)!!
#     Let's test 6F5(-1) = [Gamma(1+a-d)Gamma(1+a-e)/(Gamma(1+a)Gamma(1+a-d-e))] * 3F2(1+a-b-c, d, e ; 1+a-b, 1+a-c ; 1)!!
e_t = mp.mpf("0.15")
lhs_6f5 = mp.hyper([a_t, 1 + a_t/2, b_t, c_t, d_t, e_t],
                   [a_t/2, 1+a_t-b_t, 1+a_t-c_t, 1+a_t-d_t, 1+a_t-e_t], -1)
rhs_3f2 = (mp.gamma(1+a_t-d_t)*mp.gamma(1+a_t-e_t) / (mp.gamma(1+a_t)*mp.gamma(1+a_t-d_t-e_t))
           * mp.hyper([1+a_t-b_t-c_t, d_t, e_t], [1+a_t-b_t, 1+a_t-c_t], 1))
print(f"  6F5(-1) = {mp.nstr(lhs_6f5, 25)}", flush=True)
print(f"  3F2(1)  = {mp.nstr(rhs_3f2, 25)}", flush=True)
print(f"  diff    = {mp.nstr(abs(lhs_6f5 - rhs_3f2), 10)}", flush=True)
print(f"Elapsed: {time.perf_counter()-t0:.2f}s", flush=True)
