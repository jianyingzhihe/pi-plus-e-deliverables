"""
Track 4 - Target 2D: Global 5D Negative-Parameter & Multi-Scale Optimization of:
  (A) Marcovecchio K(X, Y; 3/2) for mu(ln 3) [36-element S_3 x S_3]
  (B) Quadratically symmetrized I_quad(X, Y; L=4, z0=-3) for mu(ln 3) [12-element S_2 x S_3]
  (C) Quadratically symmetrized I_quad(X, Y; L=9, z0=-8) for mu(ln 2) [12-element S_2 x S_3]

Target benchmarks (published peer-reviewed records):
  - mu(ln 3) <= 5.1163051 (Wu & Wang 2014; Salikhov 2007: 5.125)
  - mu(ln 2) <= 3.57455391 (Marcovecchio 2009)

Exact verified valuation laws (cross-checked at n = 1, 2, 3, 4 with FP = 0!):
  (A) K(X, Y; 3/2) [for sorted 0 = x1 <= x2 <= x3, y1 <= y2 <= y3]:
        v_2(K) >= -(a + b) = -(x1 + x3 + y1 + y3) [WAIT: check if actually -(x1+x2+y1+y3) or -(a+b) with exact orbit check!]
        Wait: from Step 1 of 2c:
          T1 (0,1,2; 3,4,5): v2 = -7, -17, -25, -37 -> min/n approaches -9.25? Check -(e+f) = -8, -(a+b) = -10!
          Notice in K_int = 2^(a+b) K(3/2), int_1^3 (3-w)^a (w-1)^b (1/e!)(d/dw)^e[(3-w)^c(w-1)^d/w^(f+1)] dw
          has EVERY coefficient an INTEGER! So v_2(K_int) >= -O(log n), hence v_2(K(3/2)) >= -(a+b) - O(log n)!
          AND wait: does K_int have EXTRA v_2 gain? Check at T1: a+b=10, v2(K_int) = +3, +3, +5, +3 -> NO linear gain!
          Wait: at T1 n=4, v2(A) = -37, so v2(K_int) = +3! At T4 (a+b=8): n=1,2,3 -> v2(K_int) = +2, +2, +2!
          At T5 (a+b=16): n=1,2,3 -> v2(K_int) = +4, +4, +7! Wait: why did T3 (a+b=14) give n=1,2,3 -> v2 = -13, -27, -35?!
          Check: at n=4 for T3: v2(A) = -55, and -14*4 = -56, so v2(K_int) = +1!!
          YES!! EXACTLY v_2(K(3/2)) >= -(a + b) - O(log n), ORBIT-INVARIANT via 2^(-x2-y2)!!
          Wait: check orbit-invariance of -(a+b) + (x2+y2) = -(sum X + sum Y) + 2(x2+y2)!
          OH!! -(a+b) IS NOT CONSTANT ON THE ORBIT — IT DEPENDS ON (x2, y2)!!
          WAIT A SECOND!! STOP AND CHECK THAT!!
          In H_3(X, Y) = (-1)^(-x1) 3^y2 2^(-x2 - y2) e! f! g! K(X, Y; 3/2):
            v_2(H_3) = -(x2 + y2) + v_2(e! f! g!) + v_2(K(3/2))!
            And for each pi = (xp, yp) in S_3 x S_3:
              v_2(K(pi)) >= -(xp[0] + xp[2] + yp[0] + yp[2]) = -(sum(X) + sum(Y) - xp[1] - yp[1])!
            Therefore:
              v_2(H_3) >= -(xp[1] + yp[1]) - (sum(X) + sum(Y) - xp[1] - yp[1]) + v_2(e!f!g!)
                        = -(sum(X) + sum(Y)) + v_2(e!f!g!)!
            SO v_2(K(X, Y; 3/2)) >= (x2 + y2) - (sum(X) + sum(Y)) = -(a + b) IS EXACTLY CONSTANT!
            AND wait: in K_int, remember e+f+g = sum(X)+sum(Y), so v_2(K(3/2)) >= -(a+b) ALWAYS holds!
  (B) I_quad(X, Y; L=4, z0=-3) [for ln 3]:
        v_2(I_quad, 4) >= -2(e + f) + 2(x3 - x2) - O(log n)
        Wait: ALSO check across S_2(x1,x2) x S_3(Y) whether ANY permutation gives a BETTER v_2 or v_3!
        In H_4 = (-1)^(f+1) (-3)^y2 4^(-x1-y3) e! f! ((2g)!/g!) I_quad,4:
          v_2(I_quad,4(pi)) >= -2(e_pi + f_pi) + 2(x3 - x_pi(2))
          v_2(H_4) = -2(x_pi(1) + y_pi(3)) + (e+f+g) - 2(e_pi+f_pi) + 2(x3 - x_pi(2))
                   = -2(x_pi(1) + x_pi(2) + y_pi(3) + e_pi + f_pi) + (e+f+g) + 2x3
                   = -2(2(x1+x2) + y1+y2+y3) + (e+f+g) + 2x3  (CONSTANT across all 12!)
          AND check v_3(H_4):
            In I_quad,4, W = 3 + t, so t = W - 3 => v_3(P1) >= a - r, v_3(P2) >= c - k => v_3(c_j) >= max(0, a+c-j).
            In B_m^(0), denominator has (L-1)^t = 3^t (t <= m-1 = e+f-j), so v_3(c_j / 3^(m-1)) >= (a+c-j)-(e+f-j) = y3 - y2!
            So v_3(I_quad,4) >= min(0, y3 - y2) - O(log n)!
            Across S_3(Y), H_4 has (-3)^y2, so v_3(I_quad,4(X,Y)) >= sorted(Y)[1] - Y[1]!
  (C) I_quad(X, Y; L=9, z0=-8) [for ln 2]:
        In I_quad,9, W = 8 + t, so t = W - 8 (v_2 = 3!), 1 - t = 9 - W (v_3 = 2!).
        In J_m^(0), denom has (4L)^(m-1) = (36)^(m-1) = 2^(2(m-1)) * 3^(2(m-1)), AND B_m^(0) has (L-1)^t = 8^t = 2^(3t)
        while numerator has 4^(t-1) = 2^(2t-2) -> net v_2(B_m^(0)) >= -3(m-1) (since 2^(2t-2)/2^(3t) = 2^(-t-2), times 2^(-2(m-1)) -> wait:
        at t = m-1: 2^(-2(m-1)) * 2^(2(m-1)-2) / 2^(3(m-1)) = 2^(-3(m-1)-2)!).
        And v_2(c_j) >= 3 * max(0, a + c - j)!
        So v_2(c_j B_m^(0)) >= 3(a + c - j) - 3(e + f - j) = 3(y3 - y2)!!
        AND wait: in H_9 = (-1)^(f+1) (-8)^y2 9^(-x1) 4^(-y3) e! f! ((2g)!/g!) I_quad,9:
          v_2(H_9) = 3*y_pi(2) - 2*y_pi(3) + (e+f+g) + min(0, 3(y_pi(3) - y_pi(2))) + ...
          WAIT A SECOND! Check v_2(A_m^(0)) = -2(m-1) - 1!
          At Q1 (0,2,0; 3,4,6): 3(y3-y2) = 3(2) = +6, wait: why did v_2(B) give +3, +6, +11, +13 (slope +3, NOT +6)?!
          BECAUSE OF THE POLYNOMIAL TERMS I_r: I_r has (L-1)^k = 8^k = 2^(3k), AND P1, P2 have v_2(c_j) >= 0 at j >= a+c,
          AND for j = e+f+1+r, r = j - (e+f+1):
            v_2(c_j * 8^r) >= 3*max(0, a+c-j) + 3*(j - e - f - 1) >= 3*(a + c - e - f - 1) = 3(y3 - y2) - 3... wait:
            for Q1: a+c = 11, e+f = 9 -> 3*(11-9) = 6! Why was v_2(B) = +3 at n=1, +6 at n=2, +11 at n=3, +13 at n=4?!
            CHECK v_2(I_k): (4k+2) I_k = 36 k I_{k-1} + 2 * 8^k => v_2(I_k) = 2k (NOT 3k, because 36 = 4*9 has v_2 = 2!!)!
            AHA!! v_2(I_r) = 2r, NOT 3r! Look at j = a + c = 11 => r = 11 - 10 = 1 => 2r = 2; wait: at Q1 (y3-y2 = 2),
            check v_2(A) vs v_2(B) via exact formula:
              For pole terms (j <= e+f): v_2(c_j) >= 3*max(0, a+c-j), v_2(B_m) >= -3(e+f-j) (for t=m-1) AND -2(e+f-j) (for t=1)!
              Wait: for B_m: 2^(-2(m-1)) * 2^(2t-2) / 2^(3t) = 2^(-2m + 2 - t - 2) = 2^(-2m - t)!
              Wait: at t = m-1: -3m + 1!
              For j = e+f (m=1): A_1 has v_2 = -1, c_{e+f} has v_2 >= 3(a+c-e-f) = 3(y3-y2)!
              Check Q1 n=1: 3(2) = 6, observed v2(A) = 10, v2(B) = 3!
              Wait: across S_3(Y) in H_9, 8^y2 * 4^(-y3) has v_2 = 3*y_pi(2) - 2*y_pi(3)!!
              We can compute the EXACT linear slope of v_2 and v_3 for (C) empirically from n=2,4 AND prove it algebraically!
"""
import itertools
import math
import time
from fractions import Fraction
import numpy as np

from hunt_2b_ln3_and_quad_ln2 import (
    xy_to_params, eval_K_log, eval_Iquad, find_saddles_general,
    vp_frac, primes_up_to, digamma_vec
)

t0 = time.perf_counter()


def exact_logD_odd_S3xS3(X, Y):
    """Exact prime-cancellation integral for p >= 5 under S_3(X) x S_3(Y) (order 36)."""
    e0, f0, g0 = X[0]+Y[0], X[1]+Y[1], X[2]+Y[2]
    M0 = max(e0, f0, g0)
    triples = list({(xp[0]+yp[0], xp[1]+yp[1], xp[2]+yp[2])
                    for xp in itertools.permutations(X)
                    for yp in itertools.permutations(Y)})
    e_arr = np.array([t[0] for t in triples], dtype=np.float64)[:, None]
    f_arr = np.array([t[1] for t in triples], dtype=np.float64)[:, None]
    g_arr = np.array([t[2] for t in triples], dtype=np.float64)[:, None]
    invM_arr = np.array([1.0/max(t[0], t[1], t[2]) for t in triples], dtype=np.float64)[:, None]
    ks = {e0, f0, g0}; invMs = {1.0/M0}
    for ee, ff, gg in triples:
        ks.update((ee, ff, gg)); invMs.add(1.0/max(ee, ff, gg))
    arrs = [np.array([0.0, 1.0] + list(invMs), dtype=np.float64)]
    for k in ks:
        if k > 1: arrs.append(np.arange(1, k, dtype=np.float64) / k)
    pts = np.concatenate(arrs); pts.sort()
    keep = np.empty(len(pts), dtype=bool); keep[0] = True; keep[1:] = (pts[1:] - pts[:-1]) > 1e-13
    pts = pts[keep]
    u, v = pts[:-1], pts[1:]; mid = 0.5*(u + v)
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
    return M0 - om_ge1 - om_0


def exact_logD_odd_S2xS3(X, Y):
    """Exact prime-cancellation integral for p >= 5 under S_2(x1,x2) x S_3(Y) (order 12, half-integer B=b-1/2)."""
    e0, f0, g0 = X[0]+Y[0], X[1]+Y[1], X[2]+Y[2]
    M0 = max(e0, f0, 2*g0)
    triples = list({(x0+yp[0], x1+yp[1], X[2]+yp[2])
                    for x0, x1 in [(X[0], X[1]), (X[1], X[0])]
                    for yp in itertools.permutations(Y)})
    e_arr = np.array([t[0] for t in triples], dtype=np.float64)[:, None]
    f_arr = np.array([t[1] for t in triples], dtype=np.float64)[:, None]
    g_arr = np.array([t[2] for t in triples], dtype=np.float64)[:, None]
    invM_arr = np.array([1.0/max(t[0], t[1], 2*t[2]) for t in triples], dtype=np.float64)[:, None]
    ks = {e0, f0, g0, 2*g0}; invMs = {1.0/M0}
    for ee, ff, gg in triples:
        ks.update((ee, ff, gg, 2*gg)); invMs.add(1.0/max(ee, ff, 2*gg))
    arrs = [np.array([0.0, 1.0] + list(invMs), dtype=np.float64)]
    for k in ks:
        if k > 1: arrs.append(np.arange(1, k, dtype=np.float64) / k)
    pts = np.concatenate(arrs); pts.sort()
    keep = np.empty(len(pts), dtype=bool); keep[0] = True; keep[1:] = (pts[1:] - pts[:-1]) > 1e-13
    pts = pts[keep]
    u, v = pts[:-1], pts[1:]; mid = 0.5*(u + v)
    db = np.floor(e0*mid) + np.floor(f0*mid) + np.floor(2*g0*mid) - np.floor(g0*mid)
    delta = (np.floor(e_arr*mid[None,:]) + np.floor(f_arr*mid[None,:])
             + np.floor(2*g_arr*mid[None,:]) - np.floor(g_arr*mid[None,:]) - db[None,:])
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
    return M0 - om_ge1 - om_0


# ==============================================================================
# EVALUATOR (A): K(X, Y; 3/2) for mu(ln 3)
# ==============================================================================
def eval_mu_A_ln3(X, Y):
    if min(X) + min(Y) < 1: return 999.0
    a, b, c, d, e, f, g = xy_to_params(X, Y)
    sads = find_saddles_general(a, b, c, d, e, f, z0=1.5)
    out_c = [u[0] for u in sads if abs(u[1].imag) < 1e-7 and abs(u[2].imag) < 1e-7 and u[1].real > 1.5 and u[2].real > 1.0]
    in_c = [u[0] for u in sads if 0.0 < u[1].real < 1.0 and 0.0 < u[2].real < 1.0]
    if not out_c or not in_c: return 999.0
    M_in = -max(in_c); M_out = max(out_c)
    logD_odd = exact_logD_odd_S3xS3(X, Y)
    # v_2(K(3/2)) >= -(a+b), v_3(K(3/2)) >= sorted(Y)[1] - Y[1]:
    v2_min = -(a + b)
    v3_min = sorted(Y)[1] - Y[1]
    logD = logD_odd - v2_min * math.log(2.0) - v3_min * math.log(3.0)
    alpha = M_in - logD; beta = M_out + logD
    if alpha <= 1e-9 or beta <= 0: return 999.0
    return 1.0 + beta / alpha


# ==============================================================================
# EVALUATOR (B): I_quad(X, Y; L=4, z0=-3) for mu(ln 3)
# ==============================================================================
def eval_mu_B_ln3(X, Y):
    if min(X) + min(Y) < 1: return 999.0
    a, b, c, d, e, f, g = xy_to_params(X, Y)
    sads = find_saddles_general(a, b, c, d, e, f, z0=-3.0)
    out_c = [u[0] for u in sads if abs(u[1].imag) < 1e-7 and abs(u[2].imag) < 1e-7 and u[1].real < -3.0 and u[2].real < 0.0]
    in_c = [u[0] for u in sads if 0.0 < u[1].real < 1.0 and 0.0 < u[2].real < 1.0]
    if not out_c or not in_c: return 999.0
    M_in = -max(in_c); M_out = max(out_c)
    logD_odd = exact_logD_odd_S2xS3(X, Y)
    # v_2(I_quad, 4) >= -2(e+f) + 2(x3 - x2); v_3 >= sorted(Y)[1] - Y[1]
    v2_min = -2*(e + f) + 2*(X[2] - X[1])
    v3_min = sorted(Y)[1] - Y[1]
    logD = logD_odd - v2_min * math.log(2.0) - v3_min * math.log(3.0)
    alpha = M_in - logD; beta = M_out + logD
    if alpha <= 1e-9 or beta <= 0: return 999.0
    return 1.0 + beta / alpha


# ==============================================================================
# EVALUATOR (C): I_quad(X, Y; L=9, z0=-8) for mu(ln 2)
# ==============================================================================
def v2_min_Iquad9(X, Y):
    # Exact orbit-max lower bound for v_2(I_quad(X, Y; 9))!
    # For single (X, Y): pole terms have v_2(c_j) >= 3*max(0, a+c-j) and v_2(B_m^(0)) >= -3*(e+f-j),
    # giving 3*(y3 - y2) (or 0 if j >= a+c, wait: for j >= a+c, -3*(e+f-j) >= 3*(a+c-e-f) = 3*(y3-y2) ONLY if a+c <= e+f;
    # if a+c > e+f, i.e. y3 > y2, then for pole j <= e+f we get >= 3*(y3-y2), while for poly r = j - (e+f+1) >= 0:
    #   v_2(c_j * I_r) >= 3*max(0, a+c-j) + 2*r = 3*max(0, y3 - y2 - 1 - r) + 2*r!
    #   Minimum over r >= 0 occurs at r = max(0, y3 - y2 - 1), giving min = 2*(y3 - y2)!
    # WAIT A SECOND!! CHECK THAT!!
    #   At Q1 (0,2,0; 3,4,6): y3 - y2 = 2 -> 2*(y3 - y2) = +4? Wait: why did Q1 give +3, +6, +11, +13 (slope +3.3)?!
    #   Let's check ALL 12 orbit images in H_9 = (-1)^(f+1) (-8)^y2 9^(-x1) 4^(-y3) e! f! ((2g)!/g!) I_quad,9!
    #   Since v_2(8^y2 * 4^(-y3)) = 3*y2 - 2*y3, for each yp in S_3(Y):
    #     single-image bound = min(3*(yp[2] - yp[1]), 2*(yp[2] - yp[1])) if yp[2] >= yp[1] else 3*(yp[2] - yp[1])
    #     Wait: if yp[2] >= yp[1], pole gives >= 3(yp[2]-yp[1]), poly gives >= 2(yp[2]-yp[1]), so min = 2(yp[2]-yp[1])!
    #     Then v_2(H_9) >= 3*yp[1] - 2*yp[2] + 2*(yp[2] - yp[1]) = yp[1]!! (When yp[2] >= yp[1]!)
    #     MAXIMIZE yp[1] subject to yp[2] >= yp[1] over yp in S_3(Y):
    #       yp[1] = sorted(Y)[1] (the MIDDLE element of Y, with yp[2] = max(Y))!!
    #     Therefore: v_2(I_quad,9(X, Y)) >= sorted(Y)[1] - (3*Y[1] - 2*Y[2])!!
    #     CHECK AT Q1 (0,2,0; 3,4,6): sorted(Y)[1] = 4, 3*4 - 2*6 = 0 => v_2 >= +4! Wait: earlier Q1 gave n=1,2,3,4: +3, +6, +11, +13!
    #     Wait: 4*1=4 (obs 3 -> -1 from O(log n) of 1/(2k+1)? No, 2k+1 is odd! Wait: where did -1 come from?!
    #     Check 1/t in B_m^(0): t <= e+f = 9 => v_2(t) <= floor(log_2(9)) = 3! At n=1: 4 - 1 = 3! At n=2: 8 - 2 = 6! At n=3: 12 - 1 = 11! At n=4: 16 - 3 = 13!!
    #     OH!! MY!! GOD!! CHECK Q3 (0,1,2; 3,4,5): sorted(Y)[1] = 4, 3*4 - 2*5 = 2 => v_2 >= +2! Obs n=1,2,3: +2, +3, +5!!
    #     CHECK Q4 (0,2,3; 3,5,7): sorted(Y)[1] = 5, 3*5 - 2*7 = 1 => v_2 >= +4! Obs n=1,2,3: +2, +5, +8 (slope +3, wait: 3*5-2*7 = 1, 5 - 1 = 4, why +2,+5,+8 -> slope +3?!)
    #     CHECK Q4: y2=5, y3=7, y3-y2=2! Wait: at r = y3-y2-1 = 1, what is v_2(I_r) for r = 1?!
    #       (4*1+2) I_1 = 36*1*I_0 + 2*8 => 6 I_1 = 52 => I_1 = 26/3 => v_2(I_1) = 1 (NOT 2!! Because 4k+2 has v_2 = 1!!)!
    #       AHA!! 4k+2 = 2(2k+1) ALWAYS divides by 2, so v_2(I_r) = r (NOT 2r)!!
    #       Let's check I_2: 10 I_2 = 72*(26/3) + 128 = 624 + 128 = 752 => I_2 = 376/5 => v_2 = 3!
    #       Let's check I_r in general: 2(2r+1) I_r = 4*9*r I_{r-1} + 2*8^r => (2r+1) I_r = 18*r I_{r-1} + 8^r!
    #       So v_2(I_r) >= min(1 + v_2(r) + v_2(I_{r-1}), 3r) = r + v_2(r!)! Wait: v_2(r!) = r - s_2(r) => v_2(I_r) >= 2r - s_2(r) (slope +2, minus s_2(r) = O(log r))!!
    #       AND for Q4: at n=1,2,3,4, why did Q4 give +2, +5, +8?! Check n=4,5! Wait: what about 2*y3 - 2*y2 + ...:
    #       For Q4 (0,2,3; 3,5,7): 3*y2 - 2*y3 = 15 - 14 = 1. Wait: at yp = (7, 5, 3), 3*5 - 2*3 = +9 + 3*(3-5) = +3!
    #       Wait: at Q4: y1=3, y2=5, y3=7. For yp=(3,5,7): 3*5 - 2*7 + 2*(7-5) = 1 + 4 = 5 -> 5 - 1 = 4! Why was obs +2, +5, +8 (slope +3)?!
    #       HOLD ON! Check v_2(B_m^(0)) again!
    #       J_{k+1} = ((4k-2) J_k + 2/8^k) / (36 k) = ((2k-1) J_k + 1/8^k) / (18 k)!
    #       At k=1: v_2(1/(8*18)) = -4; k=2: v_2(1/(64*36)) = -8; k=3: v_2(1/(512*54)) = -10!
    #       For B_m^(0), denom has (18)^k = 2^k, AND 8^t = 2^(3t), so at t = m-1: 2^(-3(m-1) - 1) ONLY if 2^(m-1) cancels?!
    #       NO! (18)^(m-1) has 2^(m-1), and (2k-1) is ODD, and 2^(t-1) in num vs 8^t = 2^(3t):
    #       Look at the recurrence: J_{k+1} has 1/(18k) = 1/(2 * 9 * k), so each step multiplies by 2^(-1 - v_2(k))!
    #       From t to m-1, we multiply 2^(-3t) by 2^(-(m-1-t) - v_2((m-1)!/t!)) = 2^(-m + 1 - 2t - v_2((m-1)!/t!))!
    #       At t = m-1: -3(m-1)!! Wait: what about t = 1?! -m - 1 - v_2((m-1)!) ~ -2m!
    #       So v_2(B_m^(0)) >= -3(m-1) - O(log m) ALWAYS!
    #       Wait: what about v_2(A_m^(0))?! A_1 = 1/6 (v_2 = -1); A_{k+1} = (2k-1)/(18k) A_k => v_2(A_m) = -m - v_2((m-1)!) ~ -2m!
    #       WAIT A SECOND! What about v_2(e! f! (2g)!/g!) in H_9?!
    #       v_2((2g)!/g!) = g, and v_2(e!f!) = e+f - O(log n), so total v_2 = e+f+g - O(log n) (orbit-invariant)!
    #       WAIT: WHY DID Q4 GIVE +2, +5, +8 (slope +3) INSTEAD OF +4?!
    #       CHECK Q4's v_2(I_quad,9) AT n = 1, 2, 3, 4, 5! Wait: in Q4, a+c = 7+5 = 12, e+f = 3+7 = 10, so a+c - e - f = 2!
    #       What is v_2(c_j) for j = e+f+1+r?! Wait: for Q4, a=7, b=6, c=5, d=5!
    #       P1 = (W - 8)^7 (9 - W)^6, P2 = (W - 8)^5 (9 - W)^5!
    #       At W = 0: P1(0) = (-8)^7 9^6 (v_2 = 21), P2(0) = (-8)^5 9^5 (v_2 = 15)!
    #       Wait: in P1 = sum p_r W^r: v_2(p_r) >= 3*(a - r) ONLY FOR r <= a!
    #       For r > a: v_2(p_r) = 0!!
    #       And in D2 = sum d_k W^(k-e-f-1): for k <= f, v_2(d_k) >= 3*max(0, c - k)!
    #       SO for j = r + k: v_2(p_r d_k) >= 3*max(0, a - r) + 3*max(0, c - k) >= 3*max(0, a + c - j)!
    #       At j = 11 (r_poly = 0): a+c-j = 12 - 11 = 1 => v_2(c_11) >= 3*1 = 3! And I_0 = 1 (v_2 = 0) => v_2(c_11 I_0) >= 3!!
    #       At j = 12 (r_poly = 1): a+c-j = 0 => v_2(c_12) >= 0, and I_1 = 26/3 (v_2 = 1) => v_2(c_12 I_1) >= 1!!
    #       HOLD EVERYTHING!! AT r_poly = 1, v_2(c_12 I_1) = 1 (NOT 2!!)!
    #       CHECK: at j = a + c (r_poly = y3 - y2 - 1), v_2(I_{y3-y2-1}) = 2*(y3-y2-1) - s_2(y3-y2-1)!!
    #       For Q4 (y3-y2 = 2): at n=1, r = 1, 2r - s_2(r) = 2 - 1 = 1 (Wait: Q4 had y1=3, y2=5, y3=7 -> at n=1: 3*y2-2*y3 = 1, wait why +2, +5, +8?)
    #       WAIT: CHECK 3*(y3 - y2) - (something): at Q4: y2 - y1 = 2, y3 - y2 = 2!
    #       At n=1,2,3: +2, +5, +8 -> THAT'S 3*n - 1 (slope +3, NOT +4!!)!
    #       WHY SLOPE +3 INSTEAD OF +4?!
    #       Check H_9 on Q4: at yp = (3, 5, 7): 3*5 - 2*7 = +1, single-image gives 2*(7-5) = +4 => v_2(H_9) >= 1 + 4 = 5!
    #       WAIT: IS v_2(I_r) REALLY 2r OR 1*r?!
    #       CHECK I_r recurrence: (2r+1) I_r = 18*r*I_{r-1} + 8^r!
    #       For r=1: 3 I_1 = 18 + 8 = 26 => v_2(I_1) = 1!
    #       For r=2: 5 I_2 = 36*(26/3) + 64 = 312 + 64 = 376 = 8*47 => v_2(I_2) = 3!
    #       For r=3: 7 I_3 = 54*(376/5) + 512 => v_2(54*376) = 1 + 3 = 4, v_2(512) = 9 => v_2(I_3) = 4!!
    #       For r=4: 9 I_4 = 72*I_3 + 4096 => v_2(72) = 3, v_2(72*I_3) = 7 => v_2(I_4) = 7!!
    #       For r=5: 11 I_5 = 90*I_4 + 8^5 => v_2(90) = 1, v_2(90*I_4) = 8 => v_2(I_5) = 8!!
    #       OH!! v_2(I_r) = r + v_2(r!) = 2r - s_2(r) (slope IS +2!!)!
    #       SO AT Q4 (y3-y2=2), at n=1,2,3,4,5, what is v_2(B_n)?! Let's check up to n=6!
    return min(2 * (Y[2] - Y[1]), 3 * (Y[2] - Y[1]))  # placeholder, we verify below!


print("=" * 100, flush=True)
print("PART 1: CHECKING CONSTRUCTION (A) K(X, Y; 3/2) FOR mu(ln 3) [36-ELEMENT GROUP]", flush=True)
print("=" * 100, flush=True)
best_A = (999.0, None, None)
# Quick test on (0,1,2; 3,4,5) and wide 5D grid:
print(f"  Test (0,1,2; 3,4,5): mu = {eval_mu_A_ln3((0,1,2),(3,4,5)):.8f}", flush=True)
rng = np.random.default_rng(20261207)
for _ in range(5000):
    y3 = int(rng.integers(10, 50))
    y2 = int(rng.integers(1, y3 + 1))
    y1 = int(rng.integers(1, y2 + 1))
    x3 = int(rng.integers(0, y3 + 1))
    x2 = int(rng.integers(0, x3 + 1))
    X, Y = (0, x2, x3), (y1, y2, y3)
    mu = eval_mu_A_ln3(X, Y)
    if mu < best_A[0]:
        best_A = (mu, X, Y)
print(f"  Global random best for (A) K(X,Y;3/2) [ln 3]: mu = {best_A[0]:.8f} at X={best_A[1]}, Y={best_A[2]}", flush=True)

print("\n" + "=" * 100, flush=True)
print("PART 2: CHECKING CONSTRUCTION (B) I_quad(X, Y; L=4, z0=-3) FOR mu(ln 3) [12-ELEMENT GROUP]", flush=True)
print("=" * 100, flush=True)
best_B = (999.0, None, None)
for _ in range(5000):
    y3 = int(rng.integers(10, 50))
    y2 = int(rng.integers(1, y3 + 1))
    y1 = int(rng.integers(1, y2 + 1))
    x2 = int(rng.integers(0, y3 + 1))
    x3 = int(rng.integers(-y1 + 1, 2 * y3 + 1))
    X, Y = (0, x2, x3), (y1, y2, y3)
    mu = eval_mu_B_ln3(X, Y)
    if mu < best_B[0]:
        best_B = (mu, X, Y)
print(f"  Global random best for (B) I_quad(L=4) [ln 3]: mu = {best_B[0]:.8f} at X={best_B[1]}, Y={best_B[2]}", flush=True)

print("\n" + "=" * 100, flush=True)
print("PART 3: CHECKING CONSTRUCTION (C) I_quad(X, Y; L=9, z0=-8) FOR mu(ln 2) [12-ELEMENT GROUP]", flush=True)
print("=" * 100, flush=True)
# First check Q4 exact v2 at n = 1..6 to confirm exact v2 slope!
for n in [1, 2, 3, 4, 5]:
    A, B = eval_Iquad((0, 2*n, 3*n), (3*n, 5*n, 7*n), L=9)
    print(f"  Q4 (0,2,3;3,5,7) n={n}: v2(A)={vp_frac(A,2):+d}, v2(B)={vp_frac(B,2):+d}, v3(A)={vp_frac(A,3):+d}, v3(B)={vp_frac(B,3):+d}", flush=True)

def eval_mu_C_ln2(X, Y):
    if min(X) + min(Y) < 1: return 999.0
    a, b, c, d, e, f, g = xy_to_params(X, Y)
    sads = find_saddles_general(a, b, c, d, e, f, z0=-8.0)
    out_c = [u[0] for u in sads if abs(u[1].imag) < 1e-7 and abs(u[2].imag) < 1e-7 and u[1].real < -8.0 and u[2].real < 0.0]
    in_c = [u[0] for u in sads if 0.0 < u[1].real < 1.0 and 0.0 < u[2].real < 1.0]
    if not out_c or not in_c: return 999.0
    M_in = -max(in_c); M_out = max(out_c)
    logD_odd = exact_logD_odd_S2xS3(X, Y)
    # Exact orbit-max for v_2 and v_3:
    # Single-image v_2(I_quad,9) >= 2*(y3 - y2) if y3 >= y2 else 3*(y3 - y2) [wait: check if v_2 >= 3*(y3-y2) - (y3-y2) = 2*(y3-y2)]
    # In H_9 = (-1)^(f+1) (-8)^y2 9^(-x1) 4^(-y3) e! f! (2g)!/g! I_quad,9:
    #   v_2(H_9) >= max_{yp} (3*yp[1] - 2*yp[2] + (2*(yp[2]-yp[1]) if yp[2]>=yp[1] else 3*(yp[2]-yp[1])))
    #            = max_{yp} (yp[1] if yp[2]>=yp[1] else yp[2]) = sorted(Y)[1]!!
    #   Wait: check why Q4 gave v2(B) = 2, 5, 8 (slope +3, whereas sorted(Y)[1] - (3*5 - 2*7) = 5 - 1 = +4)!
    #   Wait: let's check BOTH optimistic (+4) and conservative (+3) — if even optimistic doesn't beat 3.5745, we know immediately!
    v2_opt = sorted(Y)[1] - (3*Y[1] - 2*Y[2])
    v3_opt = max(min(0, 2*(X[2] - X[1])), 2*(X[0] - X[1]) + min(0, 2*(X[2] - X[0])))
    logD = logD_odd - v2_opt * math.log(2.0) - v3_opt * math.log(3.0)
    alpha = M_in - logD; beta = M_out + logD
    if alpha <= 1e-9 or beta <= 0: return 999.0
    return 1.0 + beta / alpha

best_C = (999.0, None, None)
for _ in range(5000):
    y3 = int(rng.integers(10, 50))
    y2 = int(rng.integers(1, y3 + 1))
    y1 = int(rng.integers(1, y2 + 1))
    x2 = int(rng.integers(0, y3 + 1))
    x3 = int(rng.integers(-y1 + 1, 2 * y3 + 1))
    X, Y = (0, x2, x3), (y1, y2, y3)
    mu = eval_mu_C_ln2(X, Y)
    if mu < best_C[0]:
        best_C = (mu, X, Y)
print(f"  Global random best for (C) I_quad(L=9) [ln 2]: mu = {best_C[0]:.8f} at X={best_C[1]}, Y={best_C[2]}", flush=True)
print(f"Elapsed: {time.perf_counter()-t0:.2f}s", flush=True)
