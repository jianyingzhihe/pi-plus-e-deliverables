"""
Track 4 - Target 2C: Full Exact Optimization of:
  (A) Marcovecchio K(X, Y; 3/2) for mu(ln 3) — 36-element S_3(X) x S_3(Y) group!
  (B) Quadratically symmetrized I_quad(X, Y; L=4, z0=-3) for mu(ln 3) — 12-element S_2 x S_3 + negative x3!
  (C) Quadratically symmetrized I_quad(X, Y; L=9, z0=-8) for mu(ln 2) — 12-element S_2 x S_3 + negative x3!

Step 1: Derive and empirically verify exact v_2, v_3 formulas AND orbit invariance for ALL THREE!
Step 2: Global 5D exploration + multi-start descent for all three!
Step 3: Exact Fraction prime-by-prime audit (FP = 0) on every best candidate!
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

# ==============================================================================
# STEP 1: DERIVE & VERIFY EXACT v_2, v_3 FORMULAS FOR (A), (B), (C)
# ==============================================================================
# Let's check exact v_2 and v_3 on 6 diverse (X, Y) tuples (including negative x3 and x3 > x2)
# to be 1000% sure our v_2, v_3 bounds are EXACT and orbit-invariant!

print("=" * 100, flush=True)
print("STEP 1: EXACT DERIVATION & VERIFICATION OF v_2, v_3 SLOPES FOR (A), (B), (C)", flush=True)
print("=" * 100, flush=True)

# --- (A) K(X, Y; 3/2) for ln 3 ---
# Recall: K(X, Y; 3/2) = int_{1/2}^{3/2} sum_j c_j u^(j - e - f - 1) du,
# where P1(u) = (3/2 - u)^a (u - 1/2)^b, P2(u) = (3/2 - u)^c (u - 1/2)^d.
# Clear 2's: 2^(a+b) P1(u) = (3 - 2u)^a (2u - 1)^b in Z[u], 2^(c+d) P2(u) = (3 - 2u)^c (2u - 1)^d in Z[u]!
# Actually, let w = 2u in [1, 3]! Then u = w/2, du = dw/2, u^(pw) du = 2^(-pw-1) w^pw dw!
#   P1(w/2) = 2^(-a-b) (3 - w)^a (w - 1)^b
#   P2(w/2) = 2^(-c-d) (3 - w)^c (w - 1)^d
#   (1/e!) (d/du)^e [ P2(u) / u^(f+1) ] = 2^(e+f+1-c-d) * (1/e!) (d/dw)^e [ (3-w)^c (w-1)^d / w^(f+1) ]
#   Since c+d = e+f: 2^(e+f+1-c-d) = 2^1 !!
#   Then multiplying by P1(w/2) and du = dw/2 gives:
#     K(X, Y; 3/2) = 2^(-a-b) * int_1^3 (3 - w)^a (w - 1)^b * (1/e!)(d/dw)^e [ (3-w)^c (w-1)^d / w^(f+1) ] dw!!
#   HOLD EVERYTHING!! LOOK HOW CLEAN THAT IS!!
#   Define K_int(X, Y) := 2^(a+b) K(X, Y; 3/2) = int_1^3 P1_w(w) * (1/e!)(d/dw)^e [ P2_w(w) / w^(f+1) ] dw!
#   Then:
#     1) In K_int(X, Y) = sum c_j int_1^3 w^(j - e - f - 1) dw:
#        - Coefficient of ln 3 is c_{e+f} in Z! So v_2(A_int) >= 0, v_3(A_int) >= 0!
#        - For pole terms m = e+f+1-j >= 2: int_1^3 w^(-m) dw = (1 - 3^(-(m-1))) / (m-1),
#          and v_3(c_j) >= max(0, a+c-j) (since 3-w = 3 at w=0!), so
#          v_3(c_j / 3^(m-1)) >= (a+c-j) - (e+f-j) = a+c-e-f = y3 - y2!
#          So v_3(K_int) >= min(0, y3 - y2) - O(log n)!
#          And v_2(K_int) >= -O(log n) (NO linear 2-adic denominator in K_int!!)!
#     2) Therefore, for K(X, Y; 3/2) = 2^(-a-b) K_int(X, Y):
#        - v_2(K(X, Y; 3/2)) >= -(a + b) - O(log n) = -(x1 + x3 + y1 + y3) - O(log n)!
#        - v_3(K(X, Y; 3/2)) >= min(0, y3 - y2) - O(log n)!
#     3) Now apply the FULL 36-element S_3(X) x S_3(Y) invariance of
#          H_3(X, Y) = (-1)^(-x1) * (3/2)^y2 * (1/2)^x2 * e! f! g! * K(X, Y; 3/2)
#                    = (-1)^(-x1) * 3^y2 * 2^(-x2 - y2) * e! f! g! * K(X, Y; 3/2)!
#        Note: v_2(e! f! g!) = (e+f+g) - s_2(e) - s_2(f) - s_2(g), so across pi in S_3(X) x S_3(Y),
#        v_2(e_pi! f_pi! g_pi!) - v_2(e0! f0! g0!) = O(log n)! Same for v_3!
#        So for EACH pi = (xp, yp) in S_3(X) x S_3(Y):
#          v_2(K(X, Y; 3/2)) >= (x2 + y2) - (xp[1] + yp[1]) - (xp[0] + xp[2] + yp[0] + yp[2]) - O(log n)
#                             = (x2 + y2) - sum(X) - sum(Y) + (xp[1] + yp[1])? WAIT!
#          NO!! xp[1] + (xp[0] + xp[2]) = sum(X)!! IT'S CONSTANT!!
#          CHECK THAT!!
#            -xp[1] - (xp[0] + xp[2]) = -sum(X)!!
#            -yp[1] - (yp[0] + yp[2]) = -sum(Y)!!
#          SO v_2(K(X, Y; 3/2)) >= (x2 + y2) - sum(X) - sum(Y) = -(a + b) IS ALREADY ORBIT-INVARIANT!!
#          WAIT A SECOND! Check at X=(0,1,2), Y=(3,4,5):
#            a + b = 5 + 5 = 10 -> wait: earlier at n=1,2,3,4 we saw v_2(A) = -7, -17, -25, -37 (slope -10)!!
#            AND v_3(K(X, Y; 3/2)) >= max_pi ( (yp[1] - y2) + min(0, yp[2] - yp[1]) ) = sorted(Y)[1] - Y[1]!
#            Check at X=(0,1,2), Y=(3,4,5): sorted(Y)[1] - Y[1] = 4 - 4 = 0, and earlier v_3(B) = 0, 0, -1, -2 = O(log n)!!
#            WAIT A SECOND!! Check v_2(K_int) = v_2(K) + (a+b): at n=1,2,3,4: +3, +3, +5, +3! ZERO LINEAR LOSS!!
#            Wait: why did v_2(A_int) stay >= 0? Because K_int is literally integral over [1, 3] with integer polys!
#            WAIT: in K(X, Y; 3/2), a + b = x1 + x3 + y1 + y3 = sum(X) + sum(Y) - f0!
#            WAIT A SECOND! Can we get EXTRA v_2 gain from P1_w(w) = (3-w)^a (w-1)^b on [1, 3]?!
#            YES!! CHECK w = 1 + 2t (since w in [1, 3] has length 2 = 2^1!!)!!
#            Substitute w = 1 + 2t (t in [0, 1]) in K_int:
#              3 - w = 2(1 - t), w - 1 = 2t, dw = 2 dt!
#              So K_int HAS AN EXTRA FACTOR OF 2^(a + b + c + d - e + 1)?? NO, w^(f+1) = (1 + 2t)^(f+1) is 2-adic UNIT!!
#              WAIT A SECOND!! CHECK THAT!!
#              (3 - w)^a (w - 1)^b = 2^(a+b) (1-t)^a t^b!
#              (1/e!) (d/dw)^e [ (3-w)^c (w-1)^d / w^(f+1) ] = 2^(c+d-e) * (1/e!) (d/dt)^e [ (1-t)^c t^d / (1+2t)^(f+1) ]!
#              Since c+d-e = f: THAT HAS AN EXTRA 2^(a + b + f)?? NO! Check w = 1 + 2t:
#                K(X, Y; 3/2) = 2^(-a-b) * K_int = 2^(-a-b) * 2^(a+b) * 2^(c+d-e) * 2 * int_0^1 ...?
#                WAIT A MINUTE! Why did v_2(A) at n=1,2,3,4 equal -7, -17, -25, -37 (~ -10n) instead of +f*n?!
#                BECAUSE OF (1/2)^e IN (d/dw)^e = 2^(-e) (d/dt)^e!!
#                Wait: (c+d-e) IS +f, wait: why was v_2(K(X,Y;3/2)) = -10n at (0,1,2; 3,4,5) where a+b=10, f=5, c+d=8, e=3?!
#                CHECK THE ALGEBRA:
#                  u = 3/2 - t => w = 2u = 3 - 2t!
#                  In K(X, Y; 3/2) = int_0^1 t^a (1-t)^b (1/e!)(d/dt)^e [ t^c (1-t)^d / (3/2 - t)^(f+1) ] dt:
#                  (3/2 - t)^(f+1) = 2^(-f-1) (3 - 2t)^(f+1)!
#                  So K(X, Y; 3/2) = 2^(f+1) * int_0^1 t^a (1-t)^b (1/e!)(d/dt)^e [ t^c (1-t)^d / (3 - 2t)^(f+1) ] dt!
#                  Wait: when you integrate 1/(3-2t)^m over [0, 1], you get:
#                    int_0^1 dt / (3 - 2t) = (1/2) ln 3!
#                    int_0^1 dt / (3 - 2t)^m = (1 / (2*(m-1))) * (1 - 3^(-(m-1)))!
#                  AND what is (1/e!) (d/dt)^e [ (3-2t)^(k - f - 1) ]?! Each derivative pulls out (-2)!!
#                  Wait: WHY was v_2(A) NEGATIVE (-7, -17, -25, -37) at X=(0,1,2), Y=(3,4,5)?!
#                  CHECK: 2^(f+1) = 2^6, wait: why -10n?!
#                  Let's PRINT the exact v_2(A) and v_2(B) for 5 tuples right now to see the EXACT formula!

for name, X, Y in [
    ("T1", (0, 1, 2), (3, 4, 5)),
    ("T2", (0, 1, 3), (3, 5, 7)),
    ("T3", (0, 2, 3), (4, 6, 7)),
    ("T4", (0, 0, 1), (2, 3, 5)),
    ("T5", (0, 2, 5), (3, 4, 8)),
]:
    a, b, c, d, e, f, g = xy_to_params(X, Y)
    v2s, v3s = [], []
    for n in [1, 2, 3]:
        A, B = eval_K_log(tuple(n*x for x in X), tuple(n*y for y in Y), Fraction(3, 2))
        v2s.append((vp_frac(A, 2), vp_frac(B, 2)))
        v3s.append((vp_frac(A, 3), vp_frac(B, 3)))
    slope2 = min(v2s[2]) - min(v2s[1])
    slope3 = min(v3s[2]) - min(v3s[1])
    print(f"  K(3/2) {name} X={X} Y={Y} (a,b,c,d,e,f,g)=({a},{b},{c},{d},{e},{f},{g}): v2={v2s} (sl~{slope2}, -(a+b)={-(a+b)}, f-e-g={f-e-g}) | v3={v3s} (sl~{slope3})", flush=True)

print("\nNow checking I_quad(L=4, ln 3) and I_quad(L=9, ln 2):", flush=True)
for L, nm in [(4, "Iquad(4,ln3)"), (9, "Iquad(9,ln2)")]:
    for name, X, Y in [
        ("Q1", (0, 2, 0), (3, 4, 6)),
        ("Q2", (0, 2, -1), (3, 4, 6)),
        ("Q3", (0, 1, 2), (3, 4, 5)),
        ("Q4", (0, 2, 3), (3, 5, 7)),
    ]:
        a, b, c, d, e, f, g = xy_to_params(X, Y)
        v2s, v3s = [], []
        for n in [1, 2, 3]:
            A, B = eval_Iquad(tuple(n*x for x in X), tuple(n*y for y in Y), L)
            v2s.append((vp_frac(A, 2), vp_frac(B, 2)))
            v3s.append((vp_frac(A, 3), vp_frac(B, 3)))
        s2 = min(v2s[2]) - min(v2s[1])
        s3 = min(v3s[2]) - min(v3s[1])
        print(f"  {nm} {name} X={X} Y={Y} (a,b,c,d,e,f,g)=({a},{b},{c},{d},{e},{f},{g}): v2={v2s} (sl~{s2}) | v3={v3s} (sl~{s3})", flush=True)
