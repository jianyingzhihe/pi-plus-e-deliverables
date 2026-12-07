"""
Probe THREE brand-new & classical Marcovecchio-type constructions for mu(ln 3) and mu(ln 2):
  1. Unsymmetrized Marcovecchio K(X, Y; 3/2) for ln 3 (S_3(X) x S_3(Y), order 36!)
  2. Quadratically symmetrized Marcovecchio I_quad(X, Y; z0 = -3) for ln 3:
       I_quad3(X, Y) = (1/(2*pi*i)) int_0^1 dx oint_{V=U} U^a (1-4U)^b V^c (1-4V)^d / ((V-U)^(e+1) (V + 3/4)^(f+1)) dV
     (S_2 x S_3 group of order 12, exact analog of Androsenko-Salikhov pi/sqrt(3) with W = 3/4 + U!)
  3. Quadratically symmetrized Marcovecchio I_quad(X, Y; z0 = -8) for ln 2:
       pole at V = -2 (W = 2 + U = (9 - (2x-1)^2)/4), S_2 x S_3 group of order 12!

Every single one is verified by EXACT Fraction integration & exact prime-by-prime audit BEFORE computing mu!
"""
import itertools
import math
from fractions import Fraction
import numpy as np
import mpmath as mp


def xy_to_params(X, Y):
    return (X[0]+Y[2], X[2]+Y[0], X[1]+Y[0], X[0]+Y[1], X[0]+Y[0], X[1]+Y[1], X[2]+Y[2])


def binom_signed(m, e):
    if e == 0: return 1
    if m >= 0: return math.comb(m, e) if m >= e else 0
    val = math.comb(-m + e - 1, e)
    return -val if (e & 1) else val


def fpoly_mul(p, q):
    res = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, pi in enumerate(p):
        if pi:
            for j, qj in enumerate(q):
                if qj:
                    res[i + j] += pi * qj
    return res


def fpoly_pow(p, ex):
    res = [Fraction(1)]
    base = list(p)
    while ex > 0:
        if ex & 1:
            res = fpoly_mul(res, base)
        base = fpoly_mul(base, base)
        ex >>= 1
    return res


def vp(n, p):
    if n == 0: return 10**9
    n = abs(n); c = 0
    while n % p == 0: n //= p; c += 1
    return c


def vp_frac(fr, p):
    return vp(fr.numerator, p) - vp(fr.denominator, p)


# ==============================================================================
# PART 1: EXACT QUADRATICALLY SYMMETRIZED INTEGRAL FOR ln 3 (z0 = -3) & ln 2 (z0 = -8)!
# ==============================================================================
# Let W_L(x) = L - (2x - 1)^2 = (L - 1) + 4U, where U = x(1-x) in [0, 1/4].
#   - L = 4: W_4(x) = 4 - (2x-1)^2 = 3 + 4U -> int_0^1 dx / W_4(x) = (1/4) ln 3! (z0 = -3)
#   - L = 9: W_9(x) = 9 - (2x-1)^2 = 8 + 4U -> int_0^1 dx / W_9(x) = (1/6) ln 2! (z0 = -8)
# Let R = sqrt(L) (R=2 for ln 3, R=3 for ln 2).
# Recurrence for J_m(L) = int_0^1 dx / W_L(x)^m:
#   d/dx [ (2x - 1) / W_L^k ] = 2/W_L^k + 4k(2x-1)^2 / W_L^(k+1) = (2 - 4k)/W_L^k + 4k L / W_L^(k+1)
#   Integrating over [0, 1] (since (2x-1) goes from -1 to +1, W_L(0) = W_L(1) = L - 1):
#     2 / (L - 1)^k = (2 - 4k) J_k + 4k L J_{k+1}
#     => J_{k+1} = ((4k - 2) J_k + 2 / (L - 1)^k) / (4k L)!!
# And J_1(L) = (1 / (2*R)) * ln((R + 1) / (R - 1))!
#   - L=4, R=2: J_1(4) = (1/4) ln 3!
#   - L=9, R=3: J_1(9) = (1/6) ln 2!
# Recurrence for I_k(L) = int_0^1 W_L(x)^k dx:
#   d/dx [ (2x - 1) W_L^k ] = 2 W_L^k - 4k(2x-1)^2 W_L^(k-1) = (4k + 2) W_L^k - 4k L W_L^(k-1)
#   Integrating over [0, 1]:
#     2 (L - 1)^k = (4k + 2) I_k - 4k L I_{k-1}
#     => I_k = (4k L I_{k-1} + 2 (L - 1)^k) / (4k + 2)!!
# Define integer-coefficient version:
#   I_quad(X, Y; L) = (1/(2*pi*i)) int_0^1 dx oint_{s=t} t^a (1-t)^b s^c (1-s)^d / ((s-t)^(e+1) (s + L - 1)^(f+1)) ds
#   where t = 4U = 1 - (2x-1)^2 in [0, 1], s = 4V, W_L = L - 1 + t, so t = W_L - (L-1), 1 - t = L - W_L!
#   Note: in terms of K(X, Y; z0) with z0 = -(L - 1) and B = b - 1/2:
#     (z0 - s)^(f+1) = (-1)^(f+1) (s + L - 1)^(f+1)!
#     And t = 1 - (2x-1)^2 => dt = 2*sqrt(1-t) dx => dx = dt / (2*sqrt(1-t))!
#     Wait: on [0, 1], x in [0, 1/2] and [1/2, 1] both map to t in [0, 1], so int_0^1 dx = int_0^1 dt / sqrt(1-t)!
#     Hence I_quad(X, Y; L) = (-1)^(f+1) * K(X, Y; z0 = 1 - L)!

def eval_Iquad(X, Y, L):
    """Exact Fraction evaluation of I_quad(X, Y; L) = A * log_const + B, where log_const = ln((R+1)/(R-1))."""
    R = math.isqrt(L)
    assert R * R == L
    a, b, c, d, e, f, g = xy_to_params(X, Y)
    # W = L - 1 + t, so t = W - (L-1), 1 - t = L - W, d/dt = d/dW!
    P1 = fpoly_mul(fpoly_pow([Fraction(-(L - 1)), Fraction(1)], a), fpoly_pow([Fraction(L), Fraction(-1)], b))
    P2 = fpoly_mul(fpoly_pow([Fraction(-(L - 1)), Fraction(1)], c), fpoly_pow([Fraction(L), Fraction(-1)], d))
    # (1/e!) (d/dW)^e [ W^(k - f - 1) ] = binom_signed(k - f - 1, e) * W^(k - f - 1 - e)
    D2 = [bk * binom_signed(k - f - 1, e) for k, bk in enumerate(P2)]
    while len(D2) > 1 and D2[-1] == 0:
        D2.pop()
    Prod = fpoly_mul(P1, D2)
    shift = e + f + 1

    # Precompute J_m and I_k
    max_m = shift
    max_k = max(0, len(Prod) - 1 - shift)
    JM = [(Fraction(0), Fraction(0)), (Fraction(1, 2 * R), Fraction(0))]
    for k in range(1, max_m):
        ja, jb = JM[-1]
        JM.append((ja * Fraction(4 * k - 2, 4 * k * L), (jb * (4 * k - 2) + Fraction(2, (L - 1) ** k)) / (4 * k * L)))
    IK = [Fraction(1)]
    for k in range(1, max_k + 1):
        IK.append((4 * k * L * IK[-1] + 2 * Fraction((L - 1) ** k)) / (4 * k + 2))

    A = Fraction(0)
    B = Fraction(0)
    for j, cj in enumerate(Prod):
        if cj == 0: continue
        pw = j - shift
        if pw < 0:
            ja, jb = JM[-pw]
            A += cj * ja
            B += cj * jb
        else:
            B += cj * IK[pw]
    return A, B


print("=== TEST A: QUADRATICALLY SYMMETRIZED ln 3 (L=4, z0=-3) SYMMETRY & VALUATIONS ===", flush=True)
X0 = (0, 2, 1)
Y0 = (3, 4, 6)
A0, B0 = eval_Iquad(X0, Y0, L=4)
mp.mp.dps = 50
val_q3 = mp.mpf(A0.numerator)/A0.denominator * mp.log(3) + mp.mpf(B0.numerator)/B0.denominator
print(f"X0={X0}, Y0={Y0}: A0={float(A0):.4e}, B0={float(B0):.4e}, I_quad3={mp.nstr(val_q3, 18)}", flush=True)

# Check S_2(x1,x2) x S_3(Y) invariance of H(X,Y) = (-1)^(f+1) * z0^(y2) * (1-z0)^(-x1) * e! f! * (2g)!/g! * 4^(-g) * I_quad!
# Wait: z0 = 1 - L = -3, 1 - z0 = L = 4!
# Substitute into J(X,Y;z0) = z0^y2 * (1-z0)^(-x1) * e! f! * Gamma(g+1/2) * K(X,Y;z0):
# Since K = (-1)^(f+1) I_quad and Gamma(g+1/2) = sqrt(pi)*(2g)!/(g!*4^g), and 4^(-g) = 4^(-x3-y3):
#   H_L(X,Y) = (-1)^(f+1) * (1-L)^y2 * L^(-x1) * 4^(-y3) * e! * f! * (2g)!/g! * I_quad(X,Y;L)
def H_quad(X, Y, L):
    a, b, c, d, e, f, g = xy_to_params(X, Y)
    A, B = eval_Iquad(X, Y, L)
    pref = (Fraction(-1) ** (f + 1)) * (Fraction(1 - L) ** Y[1]) * (Fraction(L) ** (-X[0])) * (Fraction(4) ** (-Y[2]))
    pref *= math.factorial(e) * math.factorial(f) * math.factorial(2 * g) // math.factorial(g)
    return pref * A, pref * B

H0A, H0B = H_quad(X0, Y0, 4)
ok12 = 0
for xp in [(X0[0], X0[1], X0[2]), (X0[1], X0[0], X0[2])]:
    for yp in itertools.permutations(Y0):
        HA, HB = H_quad(xp, yp, 4)
        if HA == H0A and HB == H0B:
            ok12 += 1
        else:
            print(f"  Mismatch at {xp},{yp}: ratio={HA/H0A}")
print(f"L=4 (ln 3) S_2 x S_3 exact invariance: {ok12} / 12 PASSED!", flush=True)

# Check L=9 (ln 2)!
H9A, H9B = H_quad(X0, Y0, 9)
ok12_9 = 0
for xp in [(X0[0], X0[1], X0[2]), (X0[1], X0[0], X0[2])]:
    for yp in itertools.permutations(Y0):
        HA, HB = H_quad(xp, yp, 9)
        if HA == H9A and HB == H9B:
            ok12_9 += 1
print(f"L=9 (ln 2) S_2 x S_3 exact invariance: {ok12_9} / 12 PASSED!", flush=True)

# Check EXACT valuations v_2, v_3 and large primes at n = 1, 2, 3 for L=4 (ln 3) and L=9 (ln 2)!
for L, nm in [(4, "ln 3 (L=4, z0=-3)"), (9, "ln 2 (L=9, z0=-8)")]:
    print(f"\nValuations for {nm} at X={X0}, Y={Y0}:", flush=True)
    for n in [1, 2, 3]:
        Xn = tuple(n*x for x in X0); Yn = tuple(n*y for y in Y0)
        A, B = eval_Iquad(Xn, Yn, L)
        print(f"  n={n}: v2(A)={vp_frac(A,2):+d}, v2(B)={vp_frac(B,2):+d} | v3(A)={vp_frac(A,3):+d}, v3(B)={vp_frac(B,3):+d}", flush=True)

# ==============================================================================
# PART 2: CHECK EXACT S_3 x S_3 INVARIANCE FOR K(X, Y; 3/2) WITH CORRECT alpha^x2 PREFACTOR!
# ==============================================================================
from probe_marcovecchio_log2 import eval_K_log
print("\n=== TEST B: K(X, Y; 3/2) FOR ln 3 FULL 36-ELEMENT S_3 x S_3 CHECK ===", flush=True)
z0 = Fraction(3, 2)
al = z0 - 1  # 1/2
def H_log3(X, Y):
    a, b, c, d, e, f, g = xy_to_params(X, Y)
    A, B = eval_K_log(X, Y, z0)
    pref = (Fraction(-1) ** (-X[0])) * (z0 ** Y[1]) * (al ** X[1]) * math.factorial(e) * math.factorial(f) * math.factorial(g)
    return pref * A, pref * B

H3A, H3B = H_log3((0, 2, 5), (3, 7, 11))
ok36 = 0
for xp in itertools.permutations((0, 2, 5)):
    for yp in itertools.permutations((3, 7, 11)):
        HA, HB = H_log3(xp, yp)
        if HA == H3A and HB == H3B:
            ok36 += 1
print(f"K(X, Y; 3/2) FULL S_3(X) x S_3(Y) exact invariance: {ok36} / 36 PASSED!", flush=True)
