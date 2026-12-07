"""
Probe Marcovecchio's K(X, Y; 2) integral for mu(log 2):
  1. Exact prime-by-prime audit (including p = 2!) at n = 1, 2, 3.
  2. Saddle points (inner complex or real? Wait: check!) and exact S_3(X) x S_3(Y) digamma logD.
  3. Optimize (X, Y) in nonnegative cone AND negative-parameter cone to check against Marcovecchio (2009) 3.57455391!
"""
import itertools
import math
import time
from fractions import Fraction
import numpy as np
import mpmath as mp

from probe_marcovecchio_log2 import eval_K_log, xy_to_params


def vp(n, p):
    if n == 0:
        return 10**9
    n = abs(n)
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c


def vp_frac(fr, p):
    return vp(fr.numerator, p) - vp(fr.denominator, p)


def primes_up_to(N):
    s = [True] * (N + 1)
    for i in range(2, int(N**0.5) + 1):
        if s[i]:
            for j in range(i * i, N + 1, i):
                s[j] = False
    return [i for i in range(2, N + 1) if s[i]]


def digamma_vec(x):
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


def find_saddles_K2(a, b, c, d, e, f, z0=2.0):
    """
    Critical points of F(t, s) = t^a (1-t)^b s^c (1-s)^d / ((s-t)^e (z0 - s)^f).
      g1(t, s) = a/t - b/(1-t) + e/(s-t) = 0
      g2(t, s) = c/s - d/(1-s) + f/(z0-s) - e/(s-t) = 0
    From g1 = 0: e/(s-t) = b/(1-t) - a/t = ((a+b)t - a) / (t(1-t))
      => s = t + e * t(1-t) / ((a+b)t - a) = P(t) / N(t).
    """
    S = float(a + b + c + d + e + f)
    af, bf, cf, df, ef, ff = a / S, b / S, c / S, d / S, e / S, f / S

    def padd(p, q):
        L = max(len(p), len(q))
        r = np.zeros(L, dtype=np.float64)
        r[L - len(p):] += p
        r[L - len(q):] += q
        return r

    D1 = np.array([-1.0, 1.0, 0.0], dtype=np.float64)  # t(1-t)
    N1 = np.array([af + bf, -af], dtype=np.float64)    # (a+b)t - a
    Pv = padd(np.convolve([1.0, 0.0], N1), ef * D1)    # s * N1
    Qv = padd(N1, -Pv)                                 # (1-s) * N1
    Rv = padd(z0 * N1, -Pv)                            # (z0-s) * N1
    lhs = padd(padd(cf * np.convolve(Qv, Rv), -df * np.convolve(Pv, Rv)), ff * np.convolve(Pv, Qv))
    eq = padd(np.convolve(D1, lhs), -np.convolve(Pv, np.convolve(Qv, Rv)))
    nz = np.where(np.abs(eq) > 1e-14)[0]
    if len(nz) == 0:
        return None
    roots = np.roots(eq[nz[0]:])
    sads = []
    for t in roots:
        if abs(t) < 1e-10 or abs(1.0 - t) < 1e-10:
            continue
        n1v = np.polyval(N1, t)
        if abs(n1v) < 1e-12:
            continue
        s = t + ef * np.polyval(D1, t) / n1v
        if min(abs(s), abs(1.0 - s), abs(z0 - s), abs(s - t)) < 1e-10:
            continue
        r1 = abs(af / t - bf / (1.0 - t) + ef / (s - t))
        r2 = abs(cf / s - df / (1.0 - s) + ff / (z0 - s) - ef / (s - t))
        if r1 + r2 > 1e-6:
            continue
        lv = (
            a * math.log(abs(t))
            + b * math.log(abs(1.0 - t))
            + c * math.log(abs(s))
            + d * math.log(abs(1.0 - s))
            - e * math.log(abs(s - t))
            - f * math.log(abs(z0 - s))
        )
        sads.append((lv, t, s))
    sads.sort(key=lambda u: u[0])
    return sads


print("=== 1. EXACT AUDIT OF SADDLES & PRIME VALUATIONS FOR K(X, Y; 2) ===", flush=True)
# Test symmetric and asymmetric tuples:
for X, Y in [((0, 1, 2), (2, 3, 4)), ((0, 0, 1), (1, 2, 3)), ((0, 1, 1), (2, 2, 3))]:
    a, b, c, d, e, f, g = xy_to_params(X, Y)
    sads = find_saddles_K2(a, b, c, d, e, f, z0=2.0)
    print(f"\nX={X}, Y={Y} -> (a,b,c,d,e,f;g)=({a},{b},{c},{d},{e},{f};{g}):", flush=True)
    for lv, t, s in sads:
        print(f"  saddle: Re log F = {lv:+.8f} at t={t.real:+.5f}{t.imag:+.5f}i, s={s.real:+.5f}{s.imag:+.5f}i", flush=True)
    # Compare with exact n = 1, 2, 3, 4, 5!
    mp.mp.dps = 120
    for n in [2, 4, 6]:
        Xn = tuple(n * x for x in X)
        Yn = tuple(n * y for y in Y)
        An, Bn = eval_K_log(Xn, Yn, Fraction(2))
        Kn = mp.mpf(An.numerator) / An.denominator * mp.log(2) + mp.mpf(Bn.numerator) / Bn.denominator
        lA = float(mp.log(abs(mp.mpf(An.numerator) / An.denominator))) / n
        lK = float(mp.log(abs(Kn))) / n
        v2A, v2B = vp_frac(An, 2), vp_frac(Bn, 2)
        print(f"  n={n}: log|A|/n = {lA:+.6f}, log|K|/n = {lK:+.6f}, v2(A)={v2A:+d}, v2(B)={v2B:+d}, A_den={An.denominator}", flush=True)


def exact_logD_K2(X, Y):
    """
    Exact S_3(X) x S_3(Y) logD for K(X, Y; 2) (36-element orbit!).
    In H_2(X, Y) = (-1)^(-x1) 2^(y2) e! f! g! K(X, Y; 2):
      For prime p > sqrt(e+f), p >= 3:
        v_p(A_n) >= 0, v_p(B_n) >= -1_{p <= max(e, f, g)*n}
      Wait: verify whether p = 2 also gets group-enhanced valuation!
    """
    e0, f0, g0 = X[0] + Y[0], X[1] + Y[1], X[2] + Y[2]
    M0 = max(e0, f0, g0)
    triples = list({
        (xp[0] + yp[0], xp[1] + yp[1], xp[2] + yp[2])
        for xp in itertools.permutations(X)
        for yp in itertools.permutations(Y)
    })
    e_arr = np.array([t[0] for t in triples], dtype=np.float64)[:, None]
    f_arr = np.array([t[1] for t in triples], dtype=np.float64)[:, None]
    g_arr = np.array([t[2] for t in triples], dtype=np.float64)[:, None]
    M_arr = np.array([max(t[0], t[1], t[2]) for t in triples], dtype=np.float64)[:, None]
    invM_arr = 1.0 / M_arr

    ks = {e0, f0, g0}
    invMs = {1.0 / M0}
    for ee, ff, gg in triples:
        ks.update((ee, ff, gg))
        invMs.add(1.0 / max(ee, ff, gg))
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
    mid = 0.5 * (u + v)

    db = np.floor(e0 * mid) + np.floor(f0 * mid) + np.floor(g0 * mid)
    delta = (
        np.floor(e_arr * mid[None, :])
        + np.floor(f_arr * mid[None, :])
        + np.floor(g_arr * mid[None, :])
        - db[None, :]
    )
    S_ge1 = np.maximum(0.0, np.max(delta, axis=0))
    pen = (mid[None, :] >= invM_arr).astype(np.float64)
    S_0 = (mid >= (1.0 / M0)).astype(np.float64) + np.max(delta - pen, axis=0)

    s_pad = np.empty(len(S_ge1) + 2, dtype=np.float64)
    s_pad[0] = 0.0
    s_pad[1:-1] = S_ge1
    s_pad[-1] = 0.0
    jumps = s_pad[:-1] - s_pad[1:]
    j_idx = np.nonzero(jumps != 0.0)[0]
    bp_j = np.where(j_idx < len(u), u[np.minimum(j_idx, len(u) - 1)], 1.0)
    om_ge1 = float(np.sum(jumps[j_idx] * digamma_vec(1.0 + bp_j))) if len(j_idx) > 0 else 0.0
    nz0 = S_0 != 0.0
    om_0 = float(np.sum(S_0[nz0] * (1.0 / u[nz0] - 1.0 / v[nz0]))) if np.any(nz0) else 0.0

    # 2-adic valuation lower bound:
    # From H_2(X,Y) = (-1)^(-x1) 2^(y2) e! f! g! K(X, Y; 2),
    # for each pi in S_3(X) x S_3(Y), v_2(K(pi)) >= min(0, y'_3 - y'_2),
    # wait: for K(X, Y; 2) itself, A in Z and v_2(B) >= min(0, y3 - y2) - O(log n)!
    # Across orbit: v_2(K(X,Y;2)) >= max_{y_perm} ( (y'_2 - y2) + min(0, y'_3 - y'_2) )
    #                             = max_{y_perm} ( min(y'_2, y'_3) - y2 ) = mid(Y) - y2!
    # Wait: since e+f+g is invariant, v_2((e_pi n)! (f_pi n)! (g_pi n)!) - v_2((e0 n)!(f0 n)!(g0 n)!) = O(log n)!
    # So the linear-in-n 2-adic valuation of K(X, Y; 2) is at least (sorted(Y)[1] - Y[1])!
    # Wait: when Y is sorted y1 <= y2 <= y3, sorted(Y)[1] - Y[1] = 0!
    v2_gain = sorted(Y)[1] - Y[1]  # >= 0 if Y is unsorted, 0 if Y is sorted!
    logD = M0 - om_ge1 - om_0 - v2_gain * math.log(2.0)
    return logD


def eval_mu_K2(X, Y):
    if min(X) + min(Y) < 1:
        return 999.0, None
    a, b, c, d, e, f, g = xy_to_params(X, Y)
    sads = find_saddles_K2(a, b, c, d, e, f, z0=2.0)
    if not sads:
        return 999.0, None
    # Identify dominant inner saddle (0 < Re t, Re s < 1 or complex conjugate pair) and outer real saddle (t, s > 1 or > 2)!
    # Wait: from Test 1 above we'll see EXACTLY which saddle matches log|K|/n and log|A|/n!
    # Outer real saddle has largest Re log F (> 0), inner saddle has smallest Re log F (< 0) (complex or real in (0,1)).
    out_s = [u for u in sads if abs(u[1].imag) < 1e-7 and abs(u[2].imag) < 1e-7 and u[1].real > 2.0 and u[2].real > 1.0]
    in_s = [u for u in sads if 0.0 < u[1].real < 1.0 and 0.0 < u[2].real < 1.0]
    if not out_s or not in_s:
        return 999.0, None
    M_out = out_s[-1][0]
    M_in = -in_s[-1][0]
    logD = exact_logD_K2(X, Y)
    alpha = M_in - logD
    beta = M_out + logD
    if alpha <= 1e-9 or beta <= 0.0:
        return 999.0, None
    return 1.0 + beta / alpha, (M_in, M_out, logD, in_s[-1], out_s[-1])


print("\n=== 2. CHECKING OPTIMAL mu(log 2) IN K(X, Y; 2) (COMPARE MARCOVECCHIO 3.57455391!) ===", flush=True)
# Test symmetric and asymmetric small tuples!
best = (999.0, None, None)
# Symmetric X = (0, x1, x2), Y = (y0, y1, y2):
for y2 in [6, 10, 12, 16, 20]:
    for y1 in range(y2 // 2, y2 + 1):
        for y0 in range(1, y1 + 1):
            for x2 in range(0, y2 + 1, max(1, y2 // 6)):
                for x1 in range(0, x2 + 1, max(1, y2 // 6)):
                    X = (0, x1, x2)
                    Y = (y0, y1, y2)
                    mu, info = eval_mu_K2(X, Y)
                    if mu < best[0]:
                        best = (mu, X, Y)
print(f"Coarse scan best in K(X,Y;2): mu = {best[0]:.10f} at X={best[1]}, Y={best[2]}", flush=True)
# Also test X = Y = (a, b, c) and famous Marcovecchio-like ratios!
for X, Y in [
    ((0, 0, 0), (1, 1, 1)),
    ((0, 1, 1), (2, 2, 3)),
    ((0, 1, 2), (2, 3, 4)),
    ((0, 1, 2), (3, 4, 5)),
    ((0, 1, 2), (3, 4, 6)),
    ((0, 2, 3), (4, 5, 7)),
    ((0, 2, 4), (5, 7, 9)),
    ((0, 3, 5), (6, 8, 11)),
    ((0, 4, 5), (7, 9, 12)),
    ((0, 5, 7), (9, 12, 16)),
]:
    mu, info = eval_mu_K2(X, Y)
    print(f"  X={X}, Y={Y} -> mu = {mu:.10f}", flush=True)
