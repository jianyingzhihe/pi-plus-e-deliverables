"""
Track 4 - Target 3E: FULL 5D NEGATIVE-PARAMETER OPTIMIZATION OF HALF-INTEGER S_4 ZETA(2) INTEGRAL!
==================================================================================================
Construction (verified 24/24 S_4 invariant in hunt_3d!):
  X4 = (m1, m3, m4, m5), m2 in Z (can be NEGATIVE as long as min(m_r) + m2 >= 1 and min(m_r + m_s) >= 1!)
  Parameters at scale n:
    h = (m1 + m2)n - 1/2,  k = (m2 + m3)n - 1/2,
    i = (m3 + m4)n,        j = (m1 + m5)n,        l = (m4 + m5)n.
  Invariant under ALL 24 permutations of X4 = (m1, m3, m4, m5) (fixing m2):
    H_half = I_half / (Gamma(h+1) * Gamma(k+1) * i! * j! * l!)
  where Gamma(a*n + 1/2) / sqrt(pi) = (2*a*n)! / ((a*n)! * 4^(a*n))!

Step 1: Verify exact odd-prime & v_2 audit (FP = 0) across n = 1, 2, 3 on 4 diverse tuples (including m2 < 0)!
Step 2: Global 5D exploration across ALL regimes (m2 < 0, 0 <= m2 <= max(X4), m2 > max(X4))!
Step 3: Multi-scale descent + 3,124-direction perturbation!
"""
import itertools
import math
import time
from fractions import Fraction
import numpy as np

from hunt_3d_zudilin_halfint_zeta2 import eval_Ihalf_exact, vp_frac, primes_up_to

t0 = time.perf_counter()


def digamma_vec(x):
    r = np.zeros_like(x, dtype=np.float64)
    xv = x.astype(np.float64, copy=True)
    for _ in range(12): r -= 1.0/xv; xv += 1.0
    inv = 1.0/xv; inv2 = inv*inv
    r += np.log(xv) - 0.5*inv - inv2*(1/12 - inv2*(1/120 - inv2*(1/252 - inv2*(1/240 - inv2*(1/132 - inv2*(691/32760 - inv2/12))))))
    return r


def get_halfint_M1M2(X4, m2):
    """
    For I_half(X4, m2):
      4 half-integer sums (doubled): 2*(m_r + m2) for r in 0..3
      6 integer sums: m_r + m_s for 0 <= r < s <= 3
    Wait: VERIFY on exact Fraction whether odd-prime M1, M2 are the two largest of these 10 numbers,
    OR specifically max(2*(m_r+m2)) vs max(m_r+m_s) when m2 < 0!!
    """
    h_dbl = [2 * (m + m2) for m in X4]
    i_sum = [X4[a] + X4[b] for a in range(4) for b in range(a + 1, 4)]
    all10 = sorted(h_dbl + i_sum)
    return all10[-1], all10[-2], h_dbl, i_sum


print("=== STEP 1: EXACT PRIME-BY-PRIME AUDIT (FP = 0 CHECK) ON DIVERSE & NEGATIVE-m2 TUPLES ===", flush=True)
for label, X4, m2 in [
    ("Pos m2", (2, 3, 4, 5), 3),
    ("Small m2", (2, 3, 4, 5), 1),
    ("NEG m2=-1", (2, 3, 4, 5), -1),
    ("NEG m2=-2", (3, 4, 5, 6), -2),
    ("Skewed", (1, 3, 5, 7), 0),
]:
    h0, k0 = X4[0] + m2, m2 + X4[1]
    i0, j0, l0 = X4[1] + X4[2], X4[0] + X4[3], X4[2] + X4[3]
    M1, M2, _, _ = get_halfint_M1M2(X4, m2)
    # Build all 12 distinct (h, k, i, j, l) multisets under S_4 (24 perms, pairing (x1,x3) vs (x4,x5)):
    # Actually just take all 24 perms and deduplicate ((sorted(h,k)), (sorted(i,j,l)))!
    orb = list({
        (tuple(sorted((xp[0]+m2, xp[1]+m2))), tuple(sorted((xp[1]+xp[2], xp[0]+xp[3], xp[2]+xp[3]))))
        for xp in itertools.permutations(X4)
    })
    fp_tot = 0; tot_p = 0; extra_tot = 0
    for n in [1, 2, 3]:
        A, B = eval_Ihalf_exact(2*h0*n - 1, i0*n, j0*n, 2*k0*n - 1, l0*n)
        # Check v2 bound: v2 >= -2*(i0 + j0 - l0)*n = -2*(X4[0] + X4[1])*n!
        q0 = i0 + j0 - l0
        v2_obs = min(vp_frac(A, 2), vp_frac(B, 2))
        assert v2_obs >= -2 * q0 * n, f"v2 failed at {label} n={n}: obs={v2_obs}, pred={-2*q0*n}"
        p_cut = max(3, int(math.isqrt(M1 * n)) + 1)
        for p in primes_up_to(M1 * n + 10):
            if p < p_cut: continue
            tot_p += 1
            vo = min(vp_frac(A, p), vp_frac(B, p))
            # Base factorial valuation: v_p((2h0*n)!/(h0*n)! * (2k0*n)!/(k0*n)! * (i0*n)! (j0*n)! (l0*n)!)
            # Note: since we use h = h0*n - 1/2, Gamma(h+1) = (2*h0*n)! / ((h0*n)! * 4^(h0*n))!
            def vfac(hh, kk, ii, jj, ll):
                return ((2*hh)//p - hh//p + (2*kk)//p - kk//p + ii//p + jj//p + ll//p)
            d0 = vfac(h0*n, k0*n, i0*n, j0*n, l0*n)
            pen = (1 if p <= M1*n else 0) + (1 if p <= M2*n else 0)
            dmax = max(d0 - vfac(hk[0]*n, hk[1]*n, ijl[0]*n, ijl[1]*n, ijl[2]*n) for hk, ijl in orb)
            v_pred = dmax - pen
            if vo < v_pred:
                fp_tot += 1
                print(f"  *** FP at {label} n={n} p={p}: obs={vo} < pred={v_pred} (M1={M1}, M2={M2}) ***", flush=True)
            elif vo > v_pred and p <= M1*n:
                extra_tot += 1
    print(f"  {label:10s} X4={X4}, m2={m2:+d} (M1={M1:2d}, M2={M2:2d}): {tot_p:2d} primes audited, FP={fp_tot}, extra={extra_tot}, v2 PASS!", flush=True)


# ==============================================================================
# STEP 2: EXACT ASYMPTOTIC MU(zeta(2)) EVALUATOR FOR I_half & GLOBAL 5D SEARCH!
# ==============================================================================
def eval_mu_halfint(X4, m2):
    if min(X4) + m2 < 1: return 999.0, None
    h, k = X4[0] + m2, m2 + X4[1]
    i, j, l = X4[1] + X4[2], X4[0] + X4[3], X4[2] + X4[3]
    c21, c22, c23, c24, c25 = j+k-h, k+l-i, l+h-j, h+i-k, i+j-l
    if min(h, i, j, k, l, c21, c22, c23, c24, c25) < 1:
        return 999.0, None
    q = c25
    Aq = -float(c24 * c23)
    Bq = float(c24 * h - (k - h) * c23 - j * (h + i))
    Cq = float(h * c21)
    disc = Bq*Bq - 4.0*Aq*Cq
    if disc <= 0: return 999.0, None
    sq = math.sqrt(disc)
    vals = []
    for xv in [(-Bq - sq)/(2.0*Aq), (-Bq + sq)/(2.0*Aq)]:
        Dv = c23 * xv + (q - h)
        Nv = (h + i) * xv - h
        yv = Nv / (xv * Dv)
        lv = (h*math.log(abs(xv)) + i*math.log(abs(1-xv)) + k*math.log(abs(yv))
              + j*math.log(abs(1-yv)) - q*math.log(abs(1 - xv*yv)))
        vals.append(lv)
    vals.sort()
    M_in = -vals[0]; M_out = vals[1]

    M1, M2, _, _ = get_halfint_M1M2(X4, m2)
    orb = list({
        (tuple(sorted((xp[0]+m2, xp[1]+m2))), tuple(sorted((xp[1]+xp[2], xp[0]+xp[3], xp[2]+xp[3]))))
        for xp in itertools.permutations(X4)
    })
    hk_arr = np.array([o[0] for o in orb], dtype=np.float64)   # (K, 2)
    ijl_arr = np.array([o[1] for o in orb], dtype=np.float64)  # (K, 3)

    ks = set([2*h, h, 2*k, k, i, j, l, M1, M2])
    for hk, ijl in orb:
        ks.update((2*hk[0], hk[0], 2*hk[1], hk[1], ijl[0], ijl[1], ijl[2]))
    arrs = [np.array([0.0, 1.0, 1.0/M1, 1.0/M2], dtype=np.float64)]
    for kv in ks:
        if kv > 1: arrs.append(np.arange(1, kv, dtype=np.float64) / kv)
    pts = np.concatenate(arrs); pts.sort()
    keep = np.empty(len(pts), dtype=bool); keep[0] = True; keep[1:] = (pts[1:] - pts[:-1]) > 1e-13
    pts = pts[keep]
    u, v = pts[:-1], pts[1:]; mid = 0.5 * (u + v)

    db = (np.floor(2*h*mid) - np.floor(h*mid) + np.floor(2*k*mid) - np.floor(k*mid)
          + np.floor(i*mid) + np.floor(j*mid) + np.floor(l*mid))
    dpi = (np.sum(np.floor(2*hk_arr[:, :, None]*mid[None, None, :]) - np.floor(hk_arr[:, :, None]*mid[None, None, :]), axis=1)
           + np.sum(np.floor(ijl_arr[:, :, None]*mid[None, None, :]), axis=1))
    delta = db[None, :] - dpi
    S_ge1 = np.maximum(0.0, np.max(delta, axis=0))
    S_0 = S_ge1.copy()

    s_pad = np.empty(len(S_ge1) + 2, dtype=np.float64)
    s_pad[0] = 0.0; s_pad[1:-1] = S_ge1; s_pad[-1] = 0.0
    jumps = s_pad[:-1] - s_pad[1:]
    j_idx = np.nonzero(jumps != 0.0)[0]
    bp_j = np.where(j_idx < len(u), u[np.minimum(j_idx, len(u)-1)], 1.0)
    om_ge1 = float(np.sum(jumps[j_idx] * digamma_vec(1.0 + bp_j))) if len(j_idx) > 0 else 0.0
    nz0 = S_0 != 0.0
    om_0 = float(np.sum(S_0[nz0] * (1.0/u[nz0] - 1.0/v[nz0]))) if np.any(nz0) else 0.0
    # Add exact 2-adic cost +2*q*log(2) (since v_2(A) >= -2*q*n)!!
    logD = (M1 + M2) - om_ge1 - om_0 + 2.0 * q * math.log(2.0)
    alpha = M_in - logD; beta = M_out + logD
    if alpha <= 1e-9 or beta <= 0:
        return 999.0, (M_in, M_out, logD, alpha, beta)
    return 1.0 + beta / alpha, (M_in, M_out, logD, alpha, beta)


print("\n=== STEP 2: GLOBAL 5D EXPLORATION OF HALF-INTEGER S_4 ZETA(2) (ALL m2 REGIMES!) ===", flush=True)
rng = np.random.default_rng(20261207)
best_hi = (999.0, None, None)
best_by_reg = {"m2 < 0": (999.0, None), "0 <= m2 <= m_max": (999.0, None), "m2 > m_max": (999.0, None)}
for _ in range(10000):
    m4_s = sorted(int(rng.integers(5, 40)) for _ in range(4))
    m2 = int(rng.integers(-m4_s[0] + 1, m4_s[3] + 15))
    mu, _ = eval_mu_halfint(tuple(m4_s), m2)
    reg = "m2 < 0" if m2 < 0 else ("0 <= m2 <= m_max" if m2 <= m4_s[3] else "m2 > m_max")
    if mu < best_by_reg[reg][0]:
        best_by_reg[reg] = (mu, (tuple(m4_s), m2))
    if mu < best_hi[0]:
        best_hi = (mu, tuple(m4_s), m2)

for reg, (mu, pm) in best_by_reg.items():
    print(f"  Regime {reg:16s}: best mu = {mu:.10f} at {pm}", flush=True)

# Coordinate descent from best_hi!
if best_hi[1] is not None:
    v = list(best_hi[1]) + [best_hi[2]]
    bmu = best_hi[0]
    for st in [8, 4, 2, 1]:
        imp = True
        while imp:
            imp = False
            for i in range(5):
                for d in (-st, st):
                    vn = list(v); vn[i] += d
                    mn, _ = eval_mu_halfint(tuple(vn[:4]), vn[4])
                    if mn < bmu - 1e-11:
                        bmu = mn; v = vn; imp = True
    print(f"  After descent: mu = {bmu:.12f} at X4={tuple(v[:4])}, m2={v[4]}", flush=True)
print(f"Elapsed: {time.perf_counter()-t0:.2f}s", flush=True)
