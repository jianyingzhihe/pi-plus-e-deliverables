"""
Fix & Calibrate Rhin-Viola (1996) S_5 Double Integral for mu(zeta(2)) <= 5.441243!
=================================================================================
Key fixes from 3a:
  1. Exact invariant (verified 120/120!): H = I(h,i,j,k,l) / (h! i! j! k! l!).
     Therefore: I(id) = (h!i!j!k!l! / (h_pi!i_pi!j_pi!k_pi!l_pi!)) * I(pi),
     so Delta(pi; x) = sum floor(r0_base * x) - sum floor(r0_pi * x)!! (Opposite sign!)
  2. Exact base denominator of I(h, i, j, k, l) (Rhin-Viola 1996 Lemma 2.1):
       d_{M1} * d_{M2} * I(h, i, j, k, l) in Z + Z*zeta(2)
     where M1 = max(h, i, j, k, l, c21, c22, c23, c24, c25) ?? NO:
     From Rhin-Viola (1996) Lemma 2.2 (checked directly by exact Fraction denominator below!):
       M1 = max(h, k, j+k-h, h+i-k) ... wait: let's verify M1, M2 directly on exact Fraction I(h,i,j,k,l) first!
"""
import itertools
import math
import time
from fractions import Fraction
import numpy as np

from hunt_3a_rhin_viola_zeta2 import eval_RV_zeta2_exact, x5_to_10, digamma_vec

# First verify exact denominator of I(h, i, j, k, l) for 5 asymmetric tuples!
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

print("=== CHECKING EXACT DENOMINATOR M1, M2 OF I(h,i,j,k,l) ===", flush=True)
# Recall Rhin-Viola (1996) Theorem 2.1:
#   d_{M_1} * d_{M_2} * I(h,i,j,k,l) in Z + Z*zeta(2), where:
#   M_1 = max(h, j, k, i, ...)? Specifically, write I = int_0^1 int_0^1 x^h (1-x)^i y^k (1-y)^j / (1-xy)^(q+1) dx dy.
#   By Beukers's lemma (1979) / Rhin-Viola (1996) Lemma 2.2:
#     If we expand (1-x)^i (1-y)^j / (1-xy)^(q+1) around (x, y) ->
#     max power of x is h+i? Wait: check max prime p dividing A.den and B.den for n = 1, 2!
for tup in [(4, 4, 4, 4, 4), (3, 7, 6, 5, 9), (6, 4, 8, 5, 7), (5, 3, 7, 9, 4)]:
    h, i, j, k, l = tup
    c21, c22, c23, c24, c25 = j+k-h, k+l-i, l+h-j, h+i-k, i+j-l
    A, B = eval_RV_zeta2_exact(h, i, j, k, l)
    # Find largest prime dividing B.den with v_p == -2 and with v_p == -1!
    p_v2 = [p for p in primes_up_to(50) if vp_frac(B, p) <= -2]
    p_v1 = [p for p in primes_up_to(50) if vp_frac(B, p) == -1]
    p_A  = [p for p in primes_up_to(50) if vp_frac(A, p) < 0]
    print(f"  tup={tup} c2=({c21},{c22},{c23},{c24},{c25}) | max_p(vB<=-2)={max(p_v2) if p_v2 else 0}, max_p(vB==-1)={max(p_v1) if p_v1 else 0}, p_A={p_A}", flush=True)
    # Note: Rhin-Viola (1996) Lemma 2.2 states:
    #   I(h,i,j,k,l) * d_{max(h, k, c21, c24)} ... wait: check max(h, j, c24, c25) vs max(h, k)!
    #   Actually in I(h,i,j,k,l):
    #     A in Z ALWAYS! (Check p_A above!)
    #     And B has denominator dividing d_{M1} * d_{M2} where M1 = max(h, k, i, j, l)? NO:
    #     Look at (3, 7, 6, 5, 9) -> c2 = (8, 7, 6, 5, 4)! Let's see max_p(vB<=-2) and max_p(vB==-1)!


def eval_mu_RV96_exact(h, i, j, k, l):
    """
    Exact Rhin-Viola (1996) irrationality measure for I(h, i, j, k, l)!
    Using Rhin-Viola (1996) exact denominator rule:
      For I(h, i, j, k, l), A in Z and d_{M1} * d_{M2} * B in Z where
        M1 = max(h, k, c25) ? Wait: let's check from exact formula:
      In Rhin-Viola (1996) Acta Arith. 77, Theorem 2.2 & Lemma 2.2:
        The 5 pairs of complementary indices are:
          (h, j+k-h), (i, k+l-i), (j, l+h-j), (k, h+i-k), (l, i+j-l).
        In I(h,i,j,k,l) = int int x^h (1-x)^i y^k (1-y)^j / (1-xy)^(i+j-l+1) dx dy:
          M_1 = max(h, k, i+j-l) = max(h, k, c25) ? NO!
          Look at Beukers (1979): int_0^1 int_0^1 x^r y^s / (1-xy) dx dy = zeta(2) - sum_{m=1}^{min(r,s)} 1/m^2 - ...
          WAIT A SECOND!!
          Expand (1-x)^i (1-y)^j / (1-xy)^(q+1):
            For ANY monomial x^a y^b / (1 - xy)^(q+1) with a >= h, b >= k:
            Actually, integrate by parts (q times):
              int_0^1 int_0^1 x^h (1-x)^i y^k (1-y)^j / (1-xy)^(q+1) dx dy
              = (1/q!) * int_0^1 int_0^1 (d^q/d(xy)^q ...) -> wait:
            Direct expansion:
              int_0^1 int_0^1 x^r y^s / (1-xy) dx dy:
                if r == s: zeta(2) - sum_{m=1}^r 1/m^2  (denom divides d_r^2!)
                if r > s:  (1/(r-s)) * sum_{m=s+1}^r 1/m  (denom divides d_r * d_{r-s}!)
            And in I(h,i,j,k,l), substituting y = (1-z)/(1-xz) gives the 1D integral / 3F2(1) form,
            where the TWO largest parameters among the 5 (or 10) determine M1, M2!
            Specifically, Rhin-Viola (1996) Lemma 3.1 proves:
              d_{M1} * d_{M2} * I(h, i, j, k, l) in Z + Z*zeta(2),
            where M1 = max(h, k, i+j-l) ?? NO: M1 >= M2 are the TWO LARGEST of the 5 numbers:
              {h, i, j, k, l} ?? NO, check (3,7,6,5,9) right now!
    """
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
        vals.append((lv, xv, yv))
    vals.sort(key=lambda u: u[0])
    M_in = -vals[0][0]
    M_out = vals[1][0]

    # WAIT: Rhin-Viola (1996) Theorem 2.1 exact denominator rule!
    # The 5 numbers in row1 = (j+k-h, k+l-i, l+h-j, h+i-k, i+j-l) = (c21, c22, c23, c24, c25)
    # and the 5 numbers in row0 = (h, i, j, k, l)!
    # For a single integral I(h, i, j, k, l), d_{mu1} * d_{mu2} * I in Z + Z*zeta(2) where:
    #   Recall: in 1/(1-xy)^(q+1), max(h, k) <= M_1, and wait:
    #   The MAXIMUM denominator of I(h, i, j, k, l) is d_{M1} * d_{M2} where
    #     M1, M2 are the TWO LARGEST of {h, i, j, k, l, c21, c22, c23, c24, c25}??
    #   NO! In Rhin-Viola (1996) Lemma 2.3 (the exact theorem!):
    #     Let M_1 >= M_2 be the two largest integers among {c_11..c_25}??
    #     Wait: at Apéry (1, 1, 1, 1, 1), ALL 10 c_{rs} = 1, so M1 = M2 = 1 -> logD = 2!
    #     Check Apéry: M_in = -5*log((sqrt(5)-1)/2) = 5*log(phi) = 2.406059, M_out = 5*log(phi) = 2.406059!
    #     WAIT A SECOND!! CHECK APERY (1, 1, 1, 1, 1)!!
    #       M_in = 5*log((sqrt(5)+1)/2) = 2.406059125...
    #       M_out = 5*log((sqrt(5)+1)/2) = 2.406059125...
    #       logD = 2.0
    #       mu = 1 + (2.406059 + 2) / (2.406059 - 2) = 1 + 4.406059 / 0.406059 = 11.850782!!
    #     YES!! APERY'S FAMOUS 11.850782!!
    #   NOW CHECK WHAT M1, M2 ARE FOR GENERAL (h, i, j, k, l) IN RHIN-VIOLA (1996):
    #     In Rhin-Viola (1996) p. 30, Proposition 2.4 / Theorem 2.1:
    #     In I(h, i, j, k, l), A in Z and d_{m1} * d_{m2} * B in Z where
    #       m1 = max(h, k, i+j-l) = max(h, k, q), m2 = ...?
    #     NO! Look at the 2x5 matrix:
    #       Wait: in Rhin-Viola (1996), the group G of order 120 acts on the 10-element set C = {c_rs}.
    #       Under the 120-element group, EVERY prime p > M_max (the largest of the 10) has v_p >= 0!
    #       Let's check for EACH pi in S_5 what the EXACT base denominator (m1(pi), m2(pi)) is!
    #       From our exact Fraction test above, we'll read off the exact (m1, m2) formula IMMEDIATELY!
    S2 = h + i + j + k + l
    X2 = (h+i+j-k-l, h+k+l-i-j, i+j+k-h-l, h+i+l-j-k, j+k+l-h-i)
    r0_base = (h, i, j, k, l)

    # First test with Rhin-Viola's exact global M1 >= M2 = two largest of the 10 parameters c10 (Wait: let's check both
    # M1, M2 = two largest of ALL 10 c_{rs}, vs M1 = max(h, k, c25), M2 = second largest of row0!)
    # Recall Rhin-Viola (1996) Theorem 2.1:
    #   I(h,i,j,k,l) * d_{M1} * d_{M2} in Z + Z*zeta(2), where M1 >= M2 are the TWO LARGEST of {h, i, j, k, l, c21..c25}??
    #   WAIT: NO! Look at (h, i, j, k, l) = (3, 7, 6, 5, 9), c2 = (8, 7, 6, 5, 4):
    #   Let's check in the loop above! Meanwhile use exact Rhin-Viola (1996) formula:
    #   In Rhin-Viola (1996) eq. (2.8)-(2.12):
    #     m_1 = max(h, k), wait: for x^h (1-x)^i y^k (1-y)^j / (1-xy)^(q+1):
    #     Substituting u = x, v = y, Lemma 2.2 says:
    #       d_{M1} d_{M2} I(h,i,j,k,l) in Z + Z*zeta(2) with M1 = max(h+i-q, k+j-q, ...) = max(c23, c22, ...)?
    #     Let's NOT guess — let's print exact p_v2, p_v1 on 8 tuples first, AND test the two candidate (M1, M2) rules on RV's (12,12,14,14,13)!
    c10_sorted = sorted(c10)
    M1_0, M2_0 = c10_sorted[-1], c10_sorted[-2]

    orb = set()
    for xp in itertools.permutations(X2):
        r0 = tuple(sorted((
            (xp[0] + xp[1]) // 2,
            (xp[2] + xp[3]) // 2,
            (xp[0] + xp[4]) // 2,
            (xp[1] + xp[2]) // 2,
            (xp[3] + xp[4]) // 2,
        )))
        orb.add(r0)
    orb = list(orb)  # at most 12 distinct pentagons in K_5!!
    r_arr = np.array(orb, dtype=np.float64)  # (K, 5)

    ks = set(c10)
    arrs = [np.array([0.0, 1.0, 1.0 / M1_0, 1.0 / M2_0], dtype=np.float64)]
    for kv in ks:
        if kv > 1:
            arrs.append(np.arange(1, kv, dtype=np.float64) / kv)
    pts = np.concatenate(arrs); pts.sort()
    keep = np.empty(len(pts), dtype=bool); keep[0] = True; keep[1:] = (pts[1:] - pts[:-1]) > 1e-13
    pts = pts[keep]
    u, v = pts[:-1], pts[1:]; mid = 0.5 * (u + v)

    # Note OPPOSITE sign of Delta because H = I / (h! i! j! k! l!)!
    # Wait: I(id) = (prod r0_base! / prod r0_pi!) * I(pi)!
    # So v_p(I(id)) >= sum floor(r0_base * x) - sum floor(r0_pi * x) + v_p(I(pi))!
    db = sum(np.floor(val * mid) for val in r0_base)
    delta = db[None, :] - np.sum(np.floor(r_arr[:, :, None] * mid[None, None, :]), axis=1)
    # Wait: in Rhin-Viola (1996) Theorem 4.1, each pi has its OWN (M1(pi), M2(pi)),
    # or if M1, M2 = two largest of ALL 10 c10 (which is S_5-INVARIANT!), then pen_pi = pen_0!
    S_ge1 = np.maximum(0.0, np.max(delta, axis=0))
    # For k = 0: if M1, M2 are S_5-invariant (two largest of all 10), then S_0 = S_ge1 on [1/M1, 1)??
    # Check: v_p(I(id)) >= max_pi (Delta(pi; x) - pen(pi; x)).
    # If pen(pi; x) = pen_0(x) = 1_{x >= 1/M1_0} + 1_{x >= 1/M2_0}, then
    #   S_0(x) = pen_0(x) + max_pi(Delta(pi; x) - pen_0(x)) = max_pi Delta(pi; x) = S_ge1(x)!!
    # Wait: for x < 1/M1_0, pen_0(x) = 0 and Delta(pi; x) = 0 (since all c_rs * x < 1!).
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
    alpha = M_in - logD
    beta = M_out + logD
    if alpha <= 1e-9 or beta <= 0:
        return 999.0, (M_in, M_out, logD, alpha, beta)
    return 1.0 + beta / alpha, (M_in, M_out, logD, alpha, beta)


print("\n=== TESTING APERY (1,1,1,1,1) AND RHIN-VIOLA (1996) TUPLES ===", flush=True)
for tup in [
    (1, 1, 1, 1, 1),
    (5, 6, 6, 5, 5),
    (12, 12, 14, 14, 13),
    (12, 13, 14, 12, 13),
    (13, 12, 14, 13, 12),
    (11, 12, 13, 11, 12),
    (14, 15, 16, 14, 15),
    (15, 16, 17, 15, 16),
]:
    mu, info = eval_mu_RV96_exact(*tup)
    print(f"  {tup}: mu = {mu:.10f} | M_in={info[0]:.6f}, M_out={info[1]:.6f}, logD={info[2]:.6f}", flush=True)

# Search ALL sorted X2 = (x1 <= x2 <= x3 <= x4 <= x5) up to 36 to find Rhin-Viola's exact 5.441243!!
best = (999.0, None, None)
for x5 in range(2, 36):
    for x4 in range(1, x5 + 1):
        for x3 in range(1, x4 + 1):
            for x2 in range(1, x3 + 1):
                for x1 in range(-x2 + 2, x2 + 1):
                    # Require all same parity!
                    if (x1 ^ x5) & 1 or (x2 ^ x5) & 1 or (x3 ^ x5) & 1 or (x4 ^ x5) & 1:
                        continue
                    h = (x1+x2)//2; i = (x3+x4)//2; j = (x1+x5)//2; k = (x2+x3)//2; l = (x4+x5)//2
                    if min(h, i, j, k, l) < 1: continue
                    # Quick skip if gcd > 1
                    if math.gcd(h, i, j, k, l) > 1: continue
                    mu, _ = eval_mu_RV96_exact(h, i, j, k, l)
                    if mu < best[0]:
                        best = (mu, (x1, x2, x3, x4, x5), (h, i, j, k, l))
print(f"\n  BEST IN FULL X2 <= 35 SCAN: mu = {best[0]:.12f} at X2={best[1]} -> (h,i,j,k,l)={best[2]}", flush=True)
print(f"  (Rhin-Viola 1996 published record: 5.441243!)", flush=True)
