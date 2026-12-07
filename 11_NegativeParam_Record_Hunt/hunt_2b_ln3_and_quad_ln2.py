"""
Track 4 - Target 2B: Exact Calibration & Negative-Parameter Hunt for:
  (A) K(X, Y; 3/2) for mu(ln 3) — 36-element S_3(X) x S_3(Y) group!
  (B) Quadratically symmetrized I_quad(X, Y; L = 4) for mu(ln 3) — 12-element S_2 x S_3 group + NEGATIVE x3 CONE!
  (C) Quadratically symmetrized I_quad(X, Y; L = 9) for mu(ln 2) — 12-element S_2 x S_3 group + NEGATIVE x3 CONE!

Published peer-reviewed records to beat:
  - mu(ln 3) <= 5.1163051 (Wu & Wang 2014, J. Number Theory 142; Salikhov 2007: 5.125)
  - mu(ln 2) <= 3.57455391 (Marcovecchio 2009, Acta Arith. 139.2)

IRONCLAD PROTOCOL:
  Step 1: Match saddle points & v_2, v_3 linear slopes & large-prime FP=0 against EXACT Fraction n=1,2,3,4 evaluations!
  Step 2: Full 5D + negative-parameter search + multi-scale descent + 3124-direction perturbation!
  Step 3: Exact Fraction prime-by-prime audit (FP = 0) on every champion!
"""
import itertools
import math
import time
from fractions import Fraction
import numpy as np
import mpmath as mp

t0 = time.perf_counter()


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
                if qj: res[i + j] += pi * qj
    return res


def fpoly_pow(p, ex):
    res = [Fraction(1)]; base = list(p)
    while ex > 0:
        if ex & 1: res = fpoly_mul(res, base)
        base = fpoly_mul(base, base); ex >>= 1
    return res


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


def eval_K_log(X, Y, z0):
    a, b, c, d, e, f, g = xy_to_params(X, Y)
    al = z0 - 1
    P1 = fpoly_mul(fpoly_pow([z0, Fraction(-1)], a), fpoly_pow([-al, Fraction(1)], b))
    P2 = fpoly_mul(fpoly_pow([z0, Fraction(-1)], c), fpoly_pow([-al, Fraction(1)], d))
    sgn = -1 if (e & 1) else 1
    D2 = [sgn * bk * binom_signed(k - f - 1, e) for k, bk in enumerate(P2)]
    while len(D2) > 1 and D2[-1] == 0: D2.pop()
    Prod = fpoly_mul(P1, D2)
    shift = e + f + 1
    A = Fraction(0); B = Fraction(0)
    for j, cj in enumerate(Prod):
        if cj == 0: continue
        pw = j - shift
        if pw == -1: A += cj
        else: B += cj * (z0**(pw+1) - al**(pw+1)) / (pw+1)
    return A, B


def eval_Iquad(X, Y, L):
    R = math.isqrt(L)
    a, b, c, d, e, f, g = xy_to_params(X, Y)
    P1 = fpoly_mul(fpoly_pow([Fraction(-(L-1)), Fraction(1)], a), fpoly_pow([Fraction(L), Fraction(-1)], b))
    P2 = fpoly_mul(fpoly_pow([Fraction(-(L-1)), Fraction(1)], c), fpoly_pow([Fraction(L), Fraction(-1)], d))
    D2 = [bk * binom_signed(k - f - 1, e) for k, bk in enumerate(P2)]
    while len(D2) > 1 and D2[-1] == 0: D2.pop()
    Prod = fpoly_mul(P1, D2)
    shift = e + f + 1
    JM = [(Fraction(0), Fraction(0)), (Fraction(1, 2*R), Fraction(0))]
    for k in range(1, shift):
        ja, jb = JM[-1]
        JM.append((ja * Fraction(4*k - 2, 4*k*L), (jb*(4*k - 2) + Fraction(2, (L-1)**k)) / (4*k*L)))
    max_k = max(0, len(Prod) - 1 - shift)
    IK = [Fraction(1)]
    for k in range(1, max_k + 1):
        IK.append((4*k*L*IK[-1] + 2*Fraction((L-1)**k)) / (4*k + 2))
    A = Fraction(0); B = Fraction(0)
    for j, cj in enumerate(Prod):
        if cj == 0: continue
        pw = j - shift
        if pw < 0:
            ja, jb = JM[-pw]; A += cj*ja; B += cj*jb
        else:
            B += cj * IK[pw]
    return A, B


def find_saddles_general(a, b, c, d, e, f, z0):
    """All critical points of t^a (1-t)^b s^c (1-s)^d / ((s-t)^e (z0-s)^f) for ANY real z0 != 0, 1."""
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
    if len(nz) == 0: return []
    roots = np.roots(eq[nz[0]:])
    out = []
    for t in roots:
        if abs(t) < 1e-10 or abs(1.0 - t) < 1e-10: continue
        n1v = np.polyval(N1, t)
        if abs(n1v) < 1e-12: continue
        s = t + ef*np.polyval(D1, t)/n1v
        if min(abs(s), abs(1.0-s), abs(z0-s), abs(s-t)) < 1e-10: continue
        if abs(af/t - bf/(1-t) + ef/(s-t)) + abs(cf/s - df/(1-s) + ff/(z0-s) - ef/(s-t)) > 1e-6: continue
        lv = (a*math.log(abs(t)) + b*math.log(abs(1-t)) + c*math.log(abs(s)) + d*math.log(abs(1-s))
              - e*math.log(abs(s-t)) - f*math.log(abs(z0-s)))
        out.append((lv, t, s))
    out.sort(key=lambda u: u[0])
    return out


print("=" * 105, flush=True)
print("PART 1: CALIBRATING EXACT SADDLES & v_2, v_3 FORMULAS FOR ALL 3 CONSTRUCTIONS!", flush=True)
print("=" * 105, flush=True)
mp.mp.dps = 120

# --- (A) K(X, Y; 3/2) for ln 3 ---
print("\n--- (A) K(X, Y; 3/2) for ln 3 (S_3 x S_3, order 36) ---", flush=True)
for X, Y in [((0, 1, 2), (3, 4, 5)), ((0, 2, 3), (4, 6, 7))]:
    a, b, c, d, e, f, g = xy_to_params(X, Y)
    sads = find_saddles_general(a, b, c, d, e, f, z0=1.5)
    print(f"X={X}, Y={Y} -> (a,b,c,d,e,f;g)=({a},{b},{c},{d},{e},{f};{g}):", flush=True)
    for lv, t, s in sads:
        print(f"  saddle: Re log F = {lv:+.8f} at t={t.real:+.4f}{t.imag:+.4f}i, s={s.real:+.4f}{s.imag:+.4f}i", flush=True)
    for n in [1, 2, 3, 4]:
        Xn, Yn = tuple(n*x for x in X), tuple(n*y for y in Y)
        An, Bn = eval_K_log(Xn, Yn, Fraction(3, 2))
        Kn = mp.mpf(An.numerator)/An.denominator * mp.log(3) + mp.mpf(Bn.numerator)/Bn.denominator
        print(
            f"  n={n}: log|A|/n={float(mp.log(abs(mp.mpf(An.numerator)/An.denominator)))/n:+.6f}, "
            f"log|K|/n={float(mp.log(abs(Kn)))/n:+.6f} | "
            f"v2(A)={vp_frac(An,2):+d}, v2(B)={vp_frac(Bn,2):+d} | "
            f"v3(A)={vp_frac(An,3):+d}, v3(B)={vp_frac(Bn,3):+d}",
            flush=True,
        )

# --- (B) I_quad(X, Y; L=4, z0=-3) for ln 3 ---
print("\n--- (B) I_quad(X, Y; L=4, z0=-3) for ln 3 (S_2 x S_3, order 12) ---", flush=True)
for X, Y in [((0, 2, 0), (3, 4, 6)), ((0, 2, -1), (3, 4, 6))]:
    a, b, c, d, e, f, g = xy_to_params(X, Y)
    sads = find_saddles_general(a, b, c, d, e, f, z0=-3.0)
    print(f"X={X}, Y={Y} -> (a,b,c,d,e,f;g)=({a},{b},{c},{d},{e},{f};{g}):", flush=True)
    for lv, t, s in sads:
        print(f"  saddle: Re log F = {lv:+.8f} at t={t.real:+.4f}{t.imag:+.4f}i, s={s.real:+.4f}{s.imag:+.4f}i", flush=True)
    for n in [1, 2, 3, 4]:
        Xn, Yn = tuple(n*x for x in X), tuple(n*y for y in Y)
        An, Bn = eval_Iquad(Xn, Yn, L=4)
        In = mp.mpf(An.numerator)/An.denominator * mp.log(3) + mp.mpf(Bn.numerator)/Bn.denominator
        print(
            f"  n={n}: log|A|/n={float(mp.log(abs(mp.mpf(An.numerator)/An.denominator)))/n:+.6f}, "
            f"log|I|/n={float(mp.log(abs(In)))/n:+.6f} | "
            f"v2(A)={vp_frac(An,2):+d}, v2(B)={vp_frac(Bn,2):+d} | "
            f"v3(A)={vp_frac(An,3):+d}, v3(B)={vp_frac(Bn,3):+d}",
            flush=True,
        )

# --- (C) I_quad(X, Y; L=9, z0=-8) for ln 2 ---
print("\n--- (C) I_quad(X, Y; L=9, z0=-8) for ln 2 (S_2 x S_3, order 12) ---", flush=True)
for X, Y in [((0, 2, 0), (3, 4, 6)), ((0, 2, -1), (3, 4, 6))]:
    a, b, c, d, e, f, g = xy_to_params(X, Y)
    sads = find_saddles_general(a, b, c, d, e, f, z0=-8.0)
    print(f"X={X}, Y={Y} -> (a,b,c,d,e,f;g)=({a},{b},{c},{d},{e},{f};{g}):", flush=True)
    for lv, t, s in sads:
        print(f"  saddle: Re log F = {lv:+.8f} at t={t.real:+.4f}{t.imag:+.4f}i, s={s.real:+.4f}{s.imag:+.4f}i", flush=True)
    for n in [1, 2, 3, 4]:
        Xn, Yn = tuple(n*x for x in X), tuple(n*y for y in Y)
        An, Bn = eval_Iquad(Xn, Yn, L=9)
        In = mp.mpf(An.numerator)/An.denominator * mp.log(2) + mp.mpf(Bn.numerator)/Bn.denominator
        print(
            f"  n={n}: log|A|/n={float(mp.log(abs(mp.mpf(An.numerator)/An.denominator)))/n:+.6f}, "
            f"log|I|/n={float(mp.log(abs(In)))/n:+.6f} | "
            f"v2(A)={vp_frac(An,2):+d}, v2(B)={vp_frac(Bn,2):+d} | "
            f"v3(A)={vp_frac(An,3):+d}, v3(B)={vp_frac(Bn,3):+d}",
            flush=True,
        )
