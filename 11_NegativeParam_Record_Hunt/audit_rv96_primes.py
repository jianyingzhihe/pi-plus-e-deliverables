"""
Inspect EXACT prime valuations of Rhin-Viola's I(12n, 12n, 14n, 14n, 13n) at n = 1, 2
to check BOTH:
  1. FP = 0 audit of Rhin-Viola (1996) S_5 prime cancellation formula!
  2. Whether there are ANY extra primes cancelled beyond S_5 (from Whipple 6F5(-1) Tale 2!!)!
"""
import itertools
import math
from fractions import Fraction

from hunt_3a_rhin_viola_zeta2 import eval_RV_zeta2_exact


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


h0, i0, j0, k0, l0 = 12, 12, 14, 14, 13
X2 = (9, 11, 13, 15, 17)
# Build all 12 pentagons
orb = []
for a in range(1, 5):
    for b in range(a + 1, 5):
        rem = [v for v in range(1, 5) if v != a and v != b]
        for c, d in [(rem[0], rem[1]), (rem[1], rem[0])]:
            orb.append((
                (X2[0] + X2[a]) // 2,
                (X2[a] + X2[c]) // 2,
                (X2[c] + X2[d]) // 2,
                (X2[d] + X2[b]) // 2,
                (X2[b] + X2[0]) // 2,
            ))

r0_base = (h0, i0, j0, k0, l0)
M1, M2 = 16, 15

for n in [1, 2, 3]:
    A, B = eval_RV_zeta2_exact(h0*n, i0*n, j0*n, k0*n, l0*n)
    p_cut = int(math.isqrt(M1 * n)) + 1
    fp = 0; extra = []
    tot = 0
    for p in primes_up_to(M1 * n + 10):
        if p < p_cut: continue
        tot += 1
        vo = min(vp_frac(A, p), vp_frac(B, p))
        d0 = sum((v * n) // p for v in r0_base)
        pen = (1 if p <= M1 * n else 0) + (1 if p <= M2 * n else 0)
        dmax = max(d0 - sum((v * n) // p for v in o) for o in orb)
        v_pred = dmax - pen
        if vo < v_pred:
            fp += 1
            print(f"  FALSE POSITIVE at n={n}, p={p}: obs={vo} < pred={v_pred}")
        elif vo > v_pred and p <= M1 * n:
            extra.append((p, round((n / p) % 1.0, 4), vo, v_pred, vo - v_pred))
    print(f"n={n}: audited {tot} primes p>={p_cut}, FP={fp} | EXTRA saved primes ({len(extra)}): {extra[:12]}", flush=True)
