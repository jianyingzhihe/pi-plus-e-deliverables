"""
Probe Salikhov (2007) [mu(ln 3) <= 5.125] & Wu-Wang (2014) [mu(ln 3) <= 5.1163051] integral for ln 3!
Test the x <-> 3/x self-symmetric integral:
    I(a, b) = int_1^3 ((x - 1)(3 - x))^a * (x^2 - 3)^(2b) / x^(a + 2b + 1) dx
(Wait: also test odd power of (x^2 - 3)? No, odd power integrates to 0 by x <-> 3/x antisymmetry!
Wait: what about int_1^3 ((x-1)(3-x))^a * (x^2 - 3)^(2b) * (x^2 - c*x + 3)^d / x^(a + 2b + d + 1) dx ?!)
Check:
  1. Exact rational evaluation I = A * ln(3) + B (verify non-zero, check v_2, v_3, Cartier primes!)
  2. Saddle points and exact digamma Cartier / prime saving!
  3. Check if optimizing (a, b) reproduces Salikhov's 5.125!!
"""
import cmath
import math
from fractions import Fraction
import numpy as np
import mpmath as mp


def poly_mul(p, q):
    res = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                if b: res[i + j] += a * b
    return res


def poly_pow(p, e):
    res = [1]; base = list(p)
    while e > 0:
        if e & 1: res = poly_mul(res, base)
        base = poly_mul(base, base); e >>= 1
    return res


def eval_salikhov_ln3(a, b, extra_factors=()):
    """
    Exact Fraction evaluation of:
      I = int_1^3 ((x-1)(3-x))^a * (x^2 - 3)^(2b) * prod_i (P_i(x))^e_i / x^(c + 1) dx
    where c = a + 2b + sum e_i * deg(P_i)/2 (for self-symmetry under x -> 3/x).
    Note: (x-1)(3-x) = -3 + 4x - x^2.
    """
    num = poly_mul(poly_pow([-3, 4, -1], a), poly_pow([-3, 0, 1], 2 * b))
    deg_tot = 2 * a + 4 * b
    for P, e in extra_factors:
        num = poly_mul(num, poly_pow(P, e))
        deg_tot += (len(P) - 1) * e
    assert deg_tot % 2 == 0
    c = deg_tot // 2
    A = Fraction(0)
    B = Fraction(0)
    for k, ck in enumerate(num):
        if ck == 0: continue
        pw = k - c - 1
        if pw == -1:
            A += ck
        else:
            # int_1^3 x^pw dx = (3^(pw+1) - 1) / (pw + 1)
            if pw + 1 > 0:
                B += Fraction(ck * (3 ** (pw + 1) - 1), pw + 1)
            else:
                m = -(pw + 1)
                B += Fraction(ck * (1 - 3**m), (pw + 1) * (3**m))
    return A, B


def vp(n, p):
    if n == 0: return 10**9
    n = abs(n); c = 0
    while n % p == 0: n //= p; c += 1
    return c


def vp_frac(fr, p):
    return vp(fr.numerator, p) - vp(fr.denominator, p)


def primes_up_to(N):
    s = [True] * (N + 1)
    for i in range(2, int(N**0.5) + 1):
        if s[i]:
            for j in range(i * i, N + 1, i): s[j] = False
    return [i for i in range(2, N + 1) if s[i]]


print("=== 1. EXACT AUDIT OF SALIKHOV'S x <-> 3/x INTEGRAL FOR ln 3 ===", flush=True)
mp.mp.dps = 120
# Test (a, b) = (2, 1), (3, 1), (4, 1), (5, 2) scaled by n = 1, 2, 3, 4!
for a0, b0 in [(2, 1), (3, 1), (4, 1), (5, 1), (3, 2)]:
    c0 = a0 + 2 * b0
    print(f"\n--- (a0, b0; c0) = ({a0}, {b0}; {c0}) ---", flush=True)
    # Saddle points of ((x-1)(3-x))^a0 * (x^2-3)^(2b0) / x^c0:
    # Derivative of log: a0/(x-1) - a0/(3-x) + 4*b0*x/(x^2-3) - c0/x = 0
    # Substitute u = x + 3/x (invariant under x -> 3/x!!):
    #   (x-1)(3-x)/x = 4 - u
    #   (x^2 - 3)^2 / x^2 = (x - 3/x)^2 = u^2 - 12!!
    #   OH!! MY!! GOD!! LOOK AT THAT SUBSTITUTION!!
    #   ((x-1)(3-x))^a * (x^2-3)^(2b) / x^(a+2b) = (4 - u)^a * (u^2 - 12)^b!!
    #   Wait: x in [1, 3] => u = x + 3/x in [2*sqrt(3), 4]!!
    #   And F(u) = (4 - u)^a * (u^2 - 12)^b has critical points:
    #     -a/(4 - u) + 2*b*u/(u^2 - 12) = 0  <=>  (2b - a) u^2 + 8b u + 12a = 0 (wait: check sign!)
    #     -a(u^2 - 12) + 2bu(4 - u) = 0  <=>  -(a + 2b) u^2 + 8bu + 12a = 0!!
    #     Quadratic in u!!
    #     u_in  = (4b + sqrt(16 b^2 + 12 a (a + 2b))) / (a + 2b)   (in (2*sqrt(3), 4)!)
    #     u_out = (4b - sqrt(16 b^2 + 12 a (a + 2b))) / (a + 2b)   (NEGATIVE! < -2*sqrt(3)!)
    disc = math.sqrt(16 * b0 * b0 + 12 * a0 * (a0 + 2 * b0))
    u_in = (4 * b0 + disc) / (a0 + 2 * b0)
    u_out = (4 * b0 - disc) / (a0 + 2 * b0)
    M_in = -(a0 * math.log(abs(4.0 - u_in)) + b0 * math.log(abs(u_in * u_in - 12.0)))
    M_out = a0 * math.log(abs(4.0 - u_out)) + b0 * math.log(abs(u_out * u_out - 12.0))
    print(f"  Exact u-saddles: u_in={u_in:.6f} (M_in={M_in:.6f}), u_out={u_out:.6f} (M_out={M_out:.6f})", flush=True)
    for n in [2, 4, 6]:
        A, B = eval_salikhov_ln3(a0 * n, b0 * n)
        I_val = mp.mpf(A.numerator) / A.denominator * mp.log(3) + mp.mpf(B.numerator) / B.denominator
        lA = float(mp.log(abs(mp.mpf(A.numerator) / A.denominator))) / n
        lI = float(mp.log(abs(I_val))) / n
        # Check which primes p <= c0*n divide gcd(d_{c0*n}*A, d_{c0*n}*B)!
        # Specifically compute exact log(lcm(A.den, B.den)) - log(gcd(num))!
        L = math.lcm(A.denominator, B.denominator)
        G = math.gcd(int(A * L), int(B * L))
        logD_n = (math.log(L) - math.log(G)) / n
        mu_n = 1.0 + (lA + logD_n) / (-lI - logD_n) if (-lI - logD_n) > 0 else 999.0
        print(
            f"  n={n}: log|A|/n={lA:+.5f}, log|I|/n={lI:+.5f} | "
            f"v2(A,B)=({vp_frac(A,2)},{vp_frac(B,2)}), v3=({vp_frac(A,3)},{vp_frac(B,3)}) | "
            f"logD_n={logD_n:.5f}, mu_n={mu_n:.5f}",
            flush=True,
        )
    # Inspect prime cancellation pattern at n = 6!
    n = 6
    A, B = eval_salikhov_ln3(a0 * n, b0 * n)
    saved_p = []
    for p in primes_up_to(c0 * n):
        if p < 11: continue
        vo = min(vp_frac(A, p), vp_frac(B, p))
        if vo >= 0:
            saved_p.append((p, round((n / p) % 1.0, 4), vo))
    print(f"  Saved primes p>=11 at n=6 ({len(saved_p)} total): {saved_p[:12]}", flush=True)
