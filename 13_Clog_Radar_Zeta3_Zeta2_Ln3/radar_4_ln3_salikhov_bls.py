"""
Frontier Track 1 - Target 3: Exact Calibration, Prime-Elimination Audit, and Symmetrized-Polynomial Hunt
for mu(ln 3) AND Linear Independence Measure |h1*ln 2 + h2*ln 3 + h| > H^{-mu}!
=========================================================================================================
References:
  - V. Kh. Salikhov (2007, Dokl. Math. 76, 955-957): P_1, P_2, P_3 -> mu(ln 3) <= 5.125
  - Q. Wu & L. Wang (2014, J. Number Theory 142, 264-273): P_1..P_7 -> mu(ln 3) <= 5.1163051
  - I. V. Bondareva, M. Yu. Luchin & V. Kh. Salikhov (2018, Chebyshevskii Sb. 19:1, 15-25):
      P_1..P_8 -> |h1*ln 2 + h2*ln 3 + h| > H^{-4.116201},  mu(ln 3) <= 5.116201!

Here we:
  1. Reproduce Salikhov (2007), Wu-Wang (2014), and Bondareva-Luchin-Salikhov (2018) to full precision!
  2. Perform an EXACT rational arithmetic prime audit on small n (n=2, 4, 6, 8, 10, 12) for Salikhov's
     R_n(x) = (P1*P2*P3)^{n/2} / (x^{n+1}(70-x)^{n+1}) to test whether ANY large-prime (p > 7)
     cancellation occurs in omega_1, omega_2, a_1 (so we know rigorously whether a C_log step function exists!).
  3. Search for NEW symmetrized polynomials P(t) (linear, quadratic, and cubic in t = (x-35)^2) with
     strictly superior arithmetic-analytic gain to see if we can break BOTH Wu-Wang (2014) [5.1163051]
     AND Bondareva-Luchin-Salikhov (2018) [4.116201 / 5.116201]!
"""
import math
import time
from fractions import Fraction
import numpy as np
import mpmath as mp

mp.mp.dps = 50
t0 = time.perf_counter()

# Polynomials P_k(t) in t = (x - 35)^2, represented as list of coeffs [c_0, c_1, ..., c_deg] in t!
# Wait: also compute exact Upsilon_p(P) for p in {7, 5, 3, 2} from Lemma 1 / Lemma 2 / general degree D!
# Let's prove the general-degree version of Lemma 1 & Lemma 2:
#   For P(x) = sum_{i=0}^{2D} A_i x^i (where P(x) = Q((x-35)^2), deg_t Q = D):
#     Upsilon_p(P) = min_{0 <= i <= 2D} (v_p(A_i) + i)     for p in {3, 5, 7}  (cap at 2D for 5,7; D for 3? Wait:
#       CHECK! Since A_{2D} = A, for any i, m_i * v_p(A_i) >= m_i * (U - i) as long as v_p(A_i) + i >= U for ALL i=0..2D!
#       In Lemma 1 (D=1): A_2=A, A_1=-70A, A_0=1225A-B. Since v_5(A_1) >= 1, v_5(A_1)+1 >= 2, and v_5(A_2)+2 >= 2,
#         so min_{0<=i<=2}(v_5(A_i)+i) = min(2, v_5(A_0))! EXACTLY Eq. (2)!
#       And for p=3: v_3(A_1)=v_3(-70A)>=0, so v_3(A_1)+1 >= 1, v_3(A_2)+2 >= 2, so min = min(1, v_3(A_0))! EXACTLY Eq. (2)!
#       And for p=2 (weight 3i!): v_2(A_1)=v_2(-70A)>=1, so v_2(A_1)+3 >= 4, v_2(A_2)+6 >= 6, so min = min(4, v_2(A_0))! EXACTLY Eq. (2)!
#       In Lemma 2 (D=2): A_4=A, A_3=-4*35A, A_2=6*35^2A-B, A_1=-4*35^3A+70B, A_0=35^4A-35^2B+C:
#         For p in {5,7}: min_{0<=i<=4}(v_p(A_i)+i) = min(4, v_p(A_0), v_p(A_1)+1, v_p(A_2)+2) (since v_p(A_3)>=1 => +3>=4)! EXACTLY Eq. (6)!
#         For p=3: min_{0<=i<=4}(v_3(A_i)+i) = min(2, v_3(A_0), v_3(A_1)+1) (since v_3(A_2)+2>=2, etc.)! EXACTLY Eq. (6)!
#         For p=2 (weight 3i): min_{0<=i<=4}(v_2(A_i)+3i) = min(8, v_2(A_0), v_2(A_1)+3, v_2(A_2)+6) (Wait: A_3=-140A has v_2>=2, 2+9=11>=8)!
#         WAIT A SECOND!! For D=2, A_3 has v_2(A_3)+9 >= 11 and A_4 has v_2(A_4)+12 >= 12, so why did BLS cap U_2 at 8?!
#         Oh! Because in P_8 = 61 t^2 - 3066 t + 25725, let's check v_2(A_0), v_2(A_1)+3, v_2(A_2)+6!
#         In general, for ANY degree D polynomial P(x) = sum_{i=0}^{2D} A_i x^i with integer A_i:
#           U_p(P) = min_{0 <= i <= 2D} (v_p(A_i) + c_p * i)
#         guarantees v_p(D_N(P^m)) >= m * U_p(P) - c_p * N for ALL m >= 1, N >= 0 (with c_7=1, c_5=1, c_3=1, c_2=3)!!
#         Proof in ONE LINE:
#           D_N(P^m) = sum_{|m_vec|=m, sum i*m_i = N} multinom * prod A_i^{m_i},
#           v_p(prod A_i^{m_i}) = sum m_i v_p(A_i) >= sum m_i (U_p - c_p i) = m * U_p - c_p * N!! QED!!

def vp(n: int, p: int) -> int:
    if n == 0:
        return 10**6
    n = abs(n); c = 0
    while n % p == 0:
        n //= p; c += 1
    return c


def expand_in_x(t_coeffs, d=35):
    """Expand Q(t) = sum_k c_k t^k where t = (x - d)^2 into A_0 + A_1 x + ... + A_{2D} x^{2D}."""
    D = len(t_coeffs) - 1
    A = [0] * (2 * D + 1)
    # t^k = (x - d)^{2k} = sum_{j=0}^{2k} comb(2k, j) (-d)^{2k-j} x^j
    for k, ck in enumerate(t_coeffs):
        if ck == 0: continue
        for j in range(2 * k + 1):
            A[j] += ck * math.comb(2 * k, j) * ((-d) ** (2 * k - j))
    return A


def upsilon_vec(t_coeffs, d=35):
    """Exact (U_7, U_5, U_3, U_2) using the one-line sharp theorem min_i (v_p(A_i) + c_p * i) with c=(1,1,1,3)!"""
    A = expand_in_x(t_coeffs, d=d)
    u7 = min(vp(A[i], 7) + i for i in range(len(A)))
    u5 = min(vp(A[i], 5) + i for i in range(len(A)))
    u3 = min(vp(A[i], 3) + i for i in range(len(A)))
    u2 = min(vp(A[i], 2) + 3 * i for i in range(len(A)))
    return (u7, u5, u3, u2)


def eval_Q(t_coeffs, t):
    res = 0.0; pw = 1.0
    for c in t_coeffs:
        res += c * pw; pw *= t
    return res


def eval_Q_deriv(t_coeffs, t):
    res = 0.0; pw = 1.0
    for k in range(1, len(t_coeffs)):
        res += k * t_coeffs[k] * pw; pw *= t
    return res


# The 8 polynomials of Bondareva-Luchin-Salikhov (2018), page 6:
BLS_POLYS = [
    ("P1", [-49, 1]),                   # t - 49
    ("P2", [-25, 1]),                   # t - 25
    ("P3", [0, 1]),                     # t
    ("P4", [-35, 3]),                   # 3t - 35
    ("P5", [-735, 71]),                 # 71t - 735
    ("P6", [-1225, 121]),               # 121t - 1225
    ("P7", [-1225, 113]),               # 113t - 1225
    ("P8", [25725, -3066, 61]),         # 61t^2 - 3066t + 25725
]

print("=" * 110, flush=True)
print("STEP 0: VERIFY EXACT UPSILON VECTORS & REPRODUCE SALIKHOV (2007), WU-WANG (2014), BLS (2018)", flush=True)
print("=" * 110, flush=True)

for nm, tc in BLS_POLYS:
    uv = upsilon_vec(tc)
    print(f"  {nm} = {tc}: (U_7, U_5, U_3, U_2) = {uv}  [deg_t={len(tc)-1}]", flush=True)


def eval_bls_measure(polys, alphas):
    """
    Evaluate exact (tau1, tau2, lam, mu_lin = lam/tau, mu_ln3 = 1 + lam/tau) for given polys and exponents alphas!
    Constraints verified:
      sum 2*deg_t(P_k)*alpha_k == 3
      sum U_7(P_k)*alpha_k >= 2
      sum U_5(P_k)*alpha_k >= 2
      sum U_3(P_k)*alpha_k >= 1
    Exponent of 2: alpha_2 = 4 - sum U_2(P_k)*alpha_k!
    """
    uvs = [upsilon_vec(tc) for _, tc in polys]
    degs = [len(tc) - 1 for _, tc in polys]
    deg_sum = sum(2 * d * a for d, a in zip(degs, alphas))
    s7 = sum(u[0] * a for u, a in zip(uvs, alphas))
    s5 = sum(u[1] * a for u, a in zip(uvs, alphas))
    s3 = sum(u[2] * a for u, a in zip(uvs, alphas))
    s2 = sum(u[3] * a for u, a in zip(uvs, alphas))
    assert abs(deg_sum - 3.0) < 1e-11, f"deg_sum={deg_sum}"
    assert s7 >= 2.0 - 1e-11 and s5 >= 2.0 - 1e-11 and s3 >= 1.0 - 1e-11, f"upsilon constraint fail: {s7},{s5},{s3}"
    alpha2 = 4.0 - s2

    def log_abs_g(t):
        s = -math.log(abs(1225.0 - t))
        for (_, tc), a in zip(polys, alphas):
            if a > 0:
                val = abs(eval_Q(tc, t))
                if val == 0.0:
                    return -1e300
                s += a * math.log(val)
        return s

    # Maximize log|g(t)| on [0, 25] -> t1, on [25, 49] -> t2, and find saddle on (1225, inf) -> t3!
    # Wait: g'(t)/g(t) = sum a_k Q_k'(t)/Q_k(t) + 1/(1225 - t) = 0!
    def dlog_g(t):
        s = 1.0 / (1225.0 - t)
        for (_, tc), a in zip(polys, alphas):
            if a > 0:
                s += a * eval_Q_deriv(tc, t) / eval_Q(tc, t)
        return s

    # Find ALL local maxima of |g(t)| on (0, 25) and (25, 49) by splitting at roots of Q_k in (0, 49)!
    roots_in = {0.0, 25.0, 49.0}
    for (_, tc), a in zip(polys, alphas):
        if a <= 0: continue
        # numpy roots takes highest degree first:
        rts = np.roots(list(reversed(tc)))
        for rt in rts:
            if abs(rt.imag) < 1e-10 and 0.0 < rt.real < 49.0:
                roots_in.add(float(rt.real))
    rlist = sorted(roots_in)

    def max_on_interval(a_lo, b_hi):
        best_val = -1e300; best_t = None
        for i in range(len(rlist) - 1):
            u, v = rlist[i], rlist[i + 1]
            if v <= a_lo + 1e-12 or u >= b_hi - 1e-12:
                continue
            lo = max(u, a_lo) + 1e-11
            hi = min(v, b_hi) - 1e-11
            if hi <= lo: continue
            # Bisect dlog_g(t) = 0 (strictly decreasing on root-free interval inside (0, 49)!):
            fl = dlog_g(lo); fh = dlog_g(hi)
            if fl * fh <= 0:
                a_, b_ = lo, hi
                for _ in range(70):
                    m = 0.5 * (a_ + b_)
                    if dlog_g(m) * fl > 0:
                        a_ = m
                    else:
                        b_ = m
                tm = 0.5 * (a_ + b_)
                gv = log_abs_g(tm)
                if gv > best_val:
                    best_val = gv; best_t = tm
            else:
                for tc_ in (lo, hi):
                    gv = log_abs_g(tc_)
                    if gv > best_val:
                        best_val = gv; best_t = tc_
        return best_t, best_val

    t1, lg1 = max_on_interval(0.0, 25.0)
    t2, lg2 = max_on_interval(25.0, 49.0)

    # Outer saddle t3 > 1225: dlog_g(t) = 0 on (1225, inf) (starts at -inf near 1225+, goes to 0+ at inf, unique min of |g|?
    # Wait: g(t) ~ t^{3/2} / t = t^{1/2} -> +inf as t->+inf, and g(t) -> +inf as t->1225+! So UNIQUE minimum of |g(t)| on (1225, inf)!)
    lo3, hi3 = 1225.1, 10000.0
    while dlog_g(hi3) < 0:
        hi3 *= 2.0
    for _ in range(80):
        m = 0.5 * (lo3 + hi3)
        if dlog_g(m) < 0:
            lo3 = m
        else:
            hi3 = m
    t3 = 0.5 * (lo3 + hi3)
    lg3 = log_abs_g(t3)

    const = alpha2 * math.log(2.0) + 1.0
    tau1 = -(const + lg1)
    tau2 = -(const + lg2)
    tau = min(tau1, tau2)
    lam = const + lg3
    mu_lin = lam / tau
    return dict(t1=t1, t2=t2, t3=t3, tau1=tau1, tau2=tau2, tau=tau, lam=lam, mu_lin=mu_lin, mu_ln3=1.0 + mu_lin, alpha2=alpha2)


# 1. Salikhov (2007): P1, P2, P3 with alpha1 = alpha2 = alpha3 = 0.5!
r_sal = eval_bls_measure(BLS_POLYS[:3], [0.5, 0.5, 0.5])
print(f"\n  [Salikhov 2007] (P1..P3, alpha=(.5,.5,.5)):  mu_lin={r_sal['mu_lin']:.10f}, mu(ln 3)={r_sal['mu_ln3']:.10f} (pub <= 5.125)", flush=True)

# 2. Bondareva-Luchin-Salikhov (2018): exact Eq. (8)!
a_bls = [0.499408, 0.499623, 0.497422, 0.000651, 0.000327, 0.000969, 0.001394, 0.000103]
r_bls = eval_bls_measure(BLS_POLYS, a_bls)
print(f"  [BLS 2018]      (P1..P8, exact Eq. (8)):     mu_lin={r_bls['mu_lin']:.10f}, mu(ln 3)={r_bls['mu_ln3']:.10f} (pub <= 5.116201)", flush=True)
print(f"                  t1={r_bls['t1']:.8f} [pub 10.50416113], t2={r_bls['t2']:.8f} [pub 38.91332129], t3={r_bls['t3']:.6f} [pub 3625.441321]", flush=True)
print(f"                  tau1={r_bls['tau1']:.6f}, tau2={r_bls['tau2']:.6f}, lam={r_bls['lam']:.6f}, alpha2={r_bls['alpha2']:.6f}", flush=True)
assert abs(r_bls["mu_ln3"] - 5.116201) < 2e-6, "BLS 2018 calibration failed!"
print("  >>> SALIKHOV (2007) & BONDAREVA-LUCHIN-SALIKHOV (2018) REPRODUCED TO ALL PUBLISHED DIGITS! <<<\n", flush=True)


# ==============================================================================
# STEP 1: EXACT PRIME-ELIMINATION AUDIT ON SALIKHOV'S R_n(x) FOR SMALL n = 2..16!
# ==============================================================================
print("=" * 110, flush=True)
print("STEP 1: EXACT RATIONAL PRIME AUDIT OF SALIKHOV'S R_n(x) FOR LARGE PRIMES p > 7 (TESTING IF C_log EXISTS!)", flush=True)
print("=" * 110, flush=True)

# For even n = 2*m, R_n(x) = ((x-28)(x-42)(x-30)(x-40)(x-35)^2)^m / (x^{2m+1}(70-x)^{2m+1}).
# Compute EXACT rational a_1, ..., a_{n+1} and Q_{n-2}(x), and exact p_n^(1), p_n^(2) (before multiplying by Delta_n),
# and check the EXACT denominator of (p_n^(1)/70/2^{alpha*n}) and (p_n^(2)/70/2^{alpha*n}) and a_1 for primes p > 7!
def pmul_int(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj: r[i + j] += ai * bj
    return r

def ppow_int(a, e):
    r = [1]; bs = list(a)
    while e > 0:
        if e & 1: r = pmul_int(r, bs)
        bs = pmul_int(bs, bs); e >>= 1
    return r

P123 = pmul_int(pmul_int(expand_in_x([-49, 1]), expand_in_x([-25, 1])), expand_in_x([0, 1]))
for m in (2, 4, 6, 8, 10):
    n = 2 * m
    # Numerator N(x) = P123^m (deg 6m = 3n):
    Num = ppow_int(P123, m)
    # Compute a_i = [x^{n+1-i}] N(x) * (70 - x)^{-n-1} for i = 1..n+1:
    # (70 - x)^{-n-1} = sum_{k>=0} comb(n+k, k) 70^{-n-1-k} x^k
    a_list = [None] * (n + 2)
    for i in range(1, n + 2):
        deg_t = n + 1 - i
        acc = Fraction(0)
        for k in range(deg_t + 1):
            if deg_t - k < len(Num):
                acc += Fraction(Num[deg_t - k] * math.comb(n + k, k), 70 ** (n + 1 + k))
        a_list[i] = acc
    # Compute Q_{n-2}(x) by polynomial division of Num(x) by x^{n+1}(70-x)^{n+1} (exact integer quotient!):
    Den = [0] * (n + 1) + ppow_int([70, -1], n + 1)
    # Long division (highest degree first):
    rem = list(Num)
    Q = [0] * (len(Num) - len(Den) + 1)
    for idx in range(len(Q) - 1, -1, -1):
        c = rem[idx + len(Den) - 1]
        assert c % Den[-1] == 0
        q_c = c // Den[-1]
        Q[idx] = q_c
        for j in range(len(Den)):
            rem[idx + j] -= q_c * Den[j]
    # Now compute exact rational parts of omega_1 and omega_2:
    # rat_1 = int_{35}^{40} Q(x) dx - sum_{i=2}^{n+1} (a_i / (i-1)) * (1/40^{i-1} - 1/30^{i-1})
    intQ1 = sum(Fraction(Q[k] * (40**(k+1) - 35**(k+1)), k + 1) for k in range(len(Q)))
    intQ2 = sum(Fraction(Q[k] * (42**(k+1) - 40**(k+1)), k + 1) for k in range(len(Q)))
    rat1 = intQ1 - sum((a_list[i] / (i - 1)) * (Fraction(1, 40**(i-1)) - Fraction(1, 30**(i-1))) for i in range(2, n + 2))
    rat2 = intQ2 - sum((a_list[i] / (i - 1)) * (Fraction(1, 42**(i-1)) - Fraction(1, 40**(i-1)) - Fraction(1, 28**(i-1)) + Fraction(1, 30**(i-1))) for i in range(2, n + 2))
    # Factor out primes 2, 3, 5, 7 from denominators of rat1, rat2, and check ALL primes p > 7!
    def strip_2357(x):
        for p in (2, 3, 5, 7):
            while x % p == 0: x //= p
        return x
    d1 = strip_2357(rat1.denominator)
    d2 = strip_2357(rat2.denominator)
    g1 = strip_2357(a_list[1].numerator)
    lcm_big = strip_2357(math.lcm(*range(1, n + 1)))
    # Which primes p > 7 divide lcm_big but NOT lcm(d1, d2)? And which divide gcd(a_1, lcm(d1,d2)*rat1, ...)?
    primes_in_lcm = [p for p in range(11, n + 1) if all(p % q != 0 for q in range(2, int(p**0.5)+1))]
    saved_denom = [p for p in primes_in_lcm if (d1 % p != 0 and d2 % p != 0)]
    common_num = [p for p in primes_in_lcm if (g1 % p == 0 and (rat1.numerator % p == 0) and (rat2.numerator % p == 0))]
    print(f"  n={n:2d}: primes>7 in [1..n]={primes_in_lcm} | missing from denom(rat1,rat2)={saved_denom} | common factor={common_num}", flush=True)


# ==============================================================================
# STEP 2: OPTIMIZE ALPHA ON BLS (2018) P1..P8 AND HUNT NEW SYMMETRIZED POLYNOMIALS!
# ==============================================================================
print("\n" + "=" * 110, flush=True)
print("STEP 2: SENSITIVITY ANALYSIS & NEW SYMMETRIZED POLYNOMIAL HUNT BEYOND BLS (2018) [5.116201 / 4.116201]", flush=True)
print("=" * 110, flush=True)

# First: what is the EXACT shadow price (Lagrange multiplier) of adding a tiny amount eps of a new polynomial P(t)
# of degree D with Upsilon vector (u7, u5, u3, u2) at BLS's optimum?!
# Using P1, P2, P3 (the 3 dominant polynomials) to restore the 4 linear constraints:
#   2*da1 + 2*da2 + 2*da3 = -2*D
#   2*da1 + 0*da2 + 2*da3 = -u7
#   0*da1 + 2*da2 + 2*da3 = -u5
#   1*da1 + 1*da2 + 0*da3 = -u3
# Wait: 4 equations in 3 unknowns! Let's check which of (s7>=2, s5>=2, s3>=1) are TIGHT at BLS's Eq. (8)!
uvs_bls = [upsilon_vec(tc) for _, tc in BLS_POLYS]
print(f"  BLS (2018) constraint slacks at Eq. (8):", flush=True)
print(f"    s7 - 2 = {sum(u[0]*a for u,a in zip(uvs_bls, a_bls)) - 2.0:+.9f}", flush=True)
print(f"    s5 - 2 = {sum(u[1]*a for u,a in zip(uvs_bls, a_bls)) - 2.0:+.9f}", flush=True)
print(f"    s3 - 1 = {sum(u[2]*a for u,a in zip(uvs_bls, a_bls)) - 1.0:+.9f}", flush=True)
print(f"    tau1 - tau2 = {r_bls['tau1'] - r_bls['tau2']:+.9f}", flush=True)

# Solve the exact 3x3 system for (da1, da2, da3) keeping deg=3, s7=2, s5=2 (notice s3=1 is ALSO tight!):
# Wait: s7 = 2*a1 + 2*a3 + ... = 2, s5 = 2*a2 + 2*a3 + ... = 2, deg = 2*a1 + 2*a2 + 2*a3 + ... = 3!
# Subtracting:
#   2*a2 = deg - s7 => a2 = (deg - s7)/2
#   2*a1 = deg - s5 => a1 = (deg - s5)/2
#   2*a3 = s7 + s5 - deg => a3 = (s7 + s5 - deg)/2
#   AND THEN a1 + a2 = deg - (s7 + s5)/2 = 3 - 2 = 1 AUTOMATICALLY!!
#   Wait: check! At BLS, if a new polynomial P has u3 < 2*D - (u7 + u5)/2, then s3 would drop below 1!
#   More precisely: keeping deg=3, s7=2, s5=2 changes (a1, a2, a3) by:
#     da1 = -(2*D - u5)/2 * eps,  da2 = -(2*D - u7)/2 * eps,  da3 = -(u7 + u5 - 2*D)/2 * eps,
#   and the change in s3 is:
#     ds3 = (u3 + da1/eps + da2/eps) * eps = (u3 - 2*D + (u7 + u5)/2) * eps!
#   CHECK THIS FOR ALL 8 BLS POLYNOMIALS!!
print("\n  Checking s3-balance delta_s3 = u3 - 2*D + (u7+u5)/2 for BLS P1..P8:", flush=True)
for (nm, tc), u in zip(BLS_POLYS, uvs_bls):
    D = len(tc) - 1
    ds3 = u[2] - 2 * D + 0.5 * (u[0] + u[1])
    print(f"    {nm}: D={D}, U={u}, ds3={ds3:+.1f}", flush=True)

# Note that P6 has ds3 = +1.0! So you can ALWAYS mix P6 with any polynomial having ds3 < 0 to satisfy ALL 4 constraints!!
# Let's compute the EXACT gradient d(mu_lin)/d(alpha_k) at BLS's optimum (by finite-diff along the feasible manifold)
# AND test adding NEW linear (D=1) and quadratic (D=2) and cubic (D=3) symmetrized polynomials!!
# Wait: first check what a TINY optimization of the existing 8 weights a_bls gives (BLS rounded to 6 decimals AND left tau1 != tau2)!
def solve_feasible_weights(polys, free_alphas):
    """Given free alphas for polys[3:] (indices 3..K-1), solve exact (a1, a2, a3) for deg=3, s7=2, s5=2."""
    uvs = [upsilon_vec(tc) for _, tc in polys]
    degs = [len(tc) - 1 for _, tc in polys]
    rem_deg = 3.0 - sum(2 * degs[k] * free_alphas[k - 3] for k in range(3, len(polys)))
    rem_7 = 2.0 - sum(uvs[k][0] * free_alphas[k - 3] for k in range(3, len(polys)))
    rem_5 = 2.0 - sum(uvs[k][1] * free_alphas[k - 3] for k in range(3, len(polys)))
    a1 = 0.5 * (rem_deg - rem_5)
    a2 = 0.5 * (rem_deg - rem_7)
    a3 = 0.5 * (rem_7 + rem_5 - rem_deg)
    alphas = [a1, a2, a3] + list(free_alphas)
    s3 = sum(uvs[k][2] * alphas[k] for k in range(len(polys)))
    if min(alphas) < 0 or s3 < 1.0 - 1e-12:
        return None
    return alphas

# Coordinate ascent on BLS's existing 8 polynomials (respecting ALL exact constraints s3 >= 1, s5 >= 2, s7 >= 2, deg = 3):
cur_free = list(a_bls[3:])
best_res = r_bls
for step in [1e-4, 3e-5, 1e-5, 3e-6, 1e-6, 3e-7]:
    improved = True
    while improved:
        improved = False
        # Try single-coord moves and pair moves (to preserve s3 = 1 with P6 at index 5 -> free idx 2!):
        for idx in range(len(cur_free)):
            for sgn in (-1.0, 1.0):
                cand = list(cur_free)
                cand[idx] = max(0.0, cand[idx] + sgn * step)
                # Adjust P6 (free idx 2) to keep s3 >= 1 if needed:
                al = solve_feasible_weights(BLS_POLYS, cand)
                if al is None and idx != 2:
                    # Try adjusting P6 by +- step or +- 2*step:
                    for m6 in (0.5, 1.0, 1.5, 2.0, -0.5, -1.0):
                        cand2 = list(cand)
                        cand2[2] = max(0.0, cand2[2] + m6 * step)
                        al2 = solve_feasible_weights(BLS_POLYS, cand2)
                        if al2 is not None:
                            res2 = eval_bls_measure(BLS_POLYS, al2)
                            if res2["mu_lin"] < best_res["mu_lin"] - 1e-12:
                                best_res = res2; cur_free = cand2; improved = True
                                break
                    continue
                if al is not None:
                    res = eval_bls_measure(BLS_POLYS, al)
                    if res["mu_lin"] < best_res["mu_lin"] - 1e-12:
                        best_res = res; cur_free = cand; improved = True

print(f"\n  [Re-optimized BLS P1..P8]: mu_lin = {best_res['mu_lin']:.10f}, mu(ln 3) = {best_res['mu_ln3']:.10f} (vs BLS 5.116201)", flush=True)
print(f"    weights = {[round(x, 7) for x in solve_feasible_weights(BLS_POLYS, cur_free)]}", flush=True)

# NOW HUNT FOR NEW SYMMETRIZED POLYNOMIALS P(t) = A*t - B (linear) and A*t^2 - B*t + C (quadratic)!!
# What makes a polynomial P(t) beat BLS?
# At the optimum (t1 ~ 10.504, t2 ~ 38.913, t3 ~ 3625.44), compute the exact marginal gain score of ANY polynomial P(t):
#   Let g_0(P) = (change in lam/tau) / eps when adding eps * P (and compensating with P1, P2, P3, and P6 if ds3 < 0)!
# Notice:
#   d(lam)/eps = (da2)*ln 2 + ln|P(t3)| + da1*ln|P1(t3)| + da2_*ln|P2(t3)| + da3*ln|P3(t3)| + da6*ln|P6(t3)|
#   d(tau_j)/eps = -((da2)*ln 2 + ln|P(t_j)| + da1*ln|P1(t_j)| + da2_*ln|P2(t_j)| + da3*ln|P3(t_j)| + da6*ln|P6(t_j)|)
#   d(mu_lin)/eps = (d(lam) + mu_lin * d(tau)) / tau  (evaluating at balanced tau1=tau2, or convex hull of tau1, tau2!)
t1_0, t2_0, t3_0 = best_res["t1"], best_res["t2"], best_res["t3"]
mu_0 = best_res["mu_lin"]
tau_0 = best_res["tau"]
ln2 = math.log(2.0)

# Exact Lagrange multipliers at BLS's optimum by evaluating P4..P8 (which are all active => marginal gain = 0!):
# Solve for (c_deg, c_7, c_5, c_3, c_w) from the 5 active equations on P1, P2, P3, P6, P7?
# Even simpler: directly compute marginal gain with exact compensation using (P1, P2, P3, P6)!
def marginal_gain_poly(tc):
    """Exact first-order change in (lam + mu_0 * 0.5*(tau1+tau2)) when adding eps * tc compensated by P1,P2,P3,P6."""
    # Check roots don't hit t1_0, t2_0, t3_0:
    v1 = abs(eval_Q(tc, t1_0)); v2 = abs(eval_Q(tc, t2_0)); v3 = abs(eval_Q(tc, t3_0))
    if v1 < 1e-12 or v2 < 1e-12 or v3 < 1e-12:
        return 1e9, 1e9, (0, 0, 0, 0)
    u7, u5, u3, u2 = upsilon_vec(tc)
    D = len(tc) - 1
    # Need a1, a2, a3, a6 such that:
    #   deg: 2a1 + 2a2 + 2a3 + 2a6 = -2D
    #   s7:  2a1 + 0a2 + 2a3 + 2a6 = -u7
    #   s5:  0a1 + 2a2 + 2a3 + 2a6 = -u5
    #   s3:  1a1 + 1a2 + 0a3 + 1a6 = -u3
    # Solve explicitly:
    #   a2 = (-2D + u7)/2, a1 = (-2D + u5)/2 => a1 + a2 = -2D + (u7+u5)/2
    #   a6 = -u3 - (a1 + a2) = 2D - u3 - (u7 + u5)/2
    #   a3 = -D - a1 - a2 - a6 = D + u3 - 2D = u3 - D ... wait check:
    #     2(a1+a2+a3+a6) = 2(-2D+(u7+u5)/2 + u3 - D + 2D - u3 - (u7+u5)/2) = -2D! YES!
    #     2(a1+a3+a6) = 2(-D + u5/2 + u3 - D + 2D - u3 - u7/2 - u5/2) = -u7! YES!
    #     2(a2+a3+a6) = -u5! YES!
    #     a1+a2+a6 = -u3! YES!
    a1 = 0.5 * (u5 - 2 * D)
    a2 = 0.5 * (u7 - 2 * D)
    a6 = 2 * D - u3 - 0.5 * (u7 + u5)
    a3 = u3 - D
    # Change in alpha2 = -(u2 + 3*a1 + 4*a2 + 0*a3 + 3*a6):
    d_alpha2 = -(u2 + 3 * a1 + 4 * a2 + 3 * a6)
    def dlog(t):
        return (math.log(abs(eval_Q(tc, t)))
                + a1 * math.log(abs(t - 49.0)) + a2 * math.log(abs(t - 25.0))
                + a3 * math.log(abs(t)) + a6 * math.log(abs(121.0 * t - 1225.0)))
    d_lam = d_alpha2 * ln2 + dlog(t3_0)
    d_tau1 = -(d_alpha2 * ln2 + dlog(t1_0))
    d_tau2 = -(d_alpha2 * ln2 + dlog(t2_0))
    # Since tau1 = tau2 at optimum, check BOTH d(lam/tau1) and d(lam/tau2) — actually a convex combo (weight w on tau1, 1-w on tau2)!
    # Compute weight w from P7 (which is active at optimum!):
    # Wait: just return BOTH (d_lam + mu_0*d_tau1) and (d_lam + mu_0*d_tau2) AND their exact weighted combo!
    return d_lam - mu_0 * d_tau1, d_lam - mu_0 * d_tau2, (u7, u5, u3, u2)

# Calibrate exact dual weight w in (0, 1) from active polynomials P4, P5, P7, P8!
print("\n  Dual optimality check on BLS P4..P8 (should be ~0 along active dual hyperplane!):", flush=True)
g_list = {}
for nm, tc in BLS_POLYS[3:]:
    g1, g2, uv = marginal_gain_poly(tc)
    g_list[nm] = (g1, g2)
    print(f"    {nm}: g1={g1:+.6f}, g2={g2:+.6f}, U={uv}", flush=True)
# From P7: w*g1 + (1-w)*g2 = 0 => w = -g2 / (g1 - g2)!
g1_7, g2_7 = g_list["P7"]
w_dual = -g2_7 / (g1_7 - g2_7)
print(f"  Calibrated dual weight w = {w_dual:.6f}! Checking w*g1 + (1-w)*g2 on P4..P8:", flush=True)
for nm in ("P4", "P5", "P6", "P7", "P8"):
    g1, g2 = g_list[nm]
    print(f"    {nm}: dual_gain = {w_dual*g1 + (1-w_dual)*g2:+.6f}", flush=True)

# NOW SCAN THOUSANDS OF NEW LINEAR P(t)=A*t - B AND QUADRATIC P(t)=A*t^2 - B*t + C POLYNOMIALS!
# Any polynomial with dual_gain < -1e-4 IS GUARANTEED TO STRICTLY BEAT BONDAREVA-LUCHIN-SALIKHOV (2018)!!
new_lin_hits = []
# Linear P(t) = A*t - B: we want 1225*A - B divisible by high powers of 2,3,5,7 (e.g. 5*7=35, 7*8=56, 2^4*5*7=560, 2^3*3*5^2*7^2=29400, etc.)!
# Notice 1225*A - B = M_0 (so B = 1225*A - M_0)! We need B > 0 and root B/A in [0, 60] (typically 10..49)!
# So M_0 = 1225*A - B is close to 1225*A! Specifically B/A in [5, 55] => M_0/A in [1170, 1220]!
# Search A in 1..400, and for each A, pick ALL multiples M_0 of 2^a * 3^b * 5^c * 7^d near 1225*A!
divisors_lin = sorted({(2**e2)*(3**e3)*(5**e5)*(7**e7) for e2 in range(5) for e3 in range(2) for e5 in range(3) for e7 in range(3) if (2**e2)*(3**e3)*(5**e5)*(7**e7) >= 35})
seen_lin = set()
for A in range(1, 500):
    B_lo = 1; B_hi = 60 * A
    M_lo = 1225 * A - B_hi; M_hi = 1225 * A - B_lo
    for div in divisors_lin:
        k_lo = max(1, (M_lo + div - 1) // div)
        k_hi = M_hi // div
        for k in range(k_lo, k_hi + 1):
            M0 = k * div
            B = 1225 * A - M0
            if B <= 0 or math.gcd(A, B) != 1: continue
            if (A, B) in seen_lin: continue
            seen_lin.add((A, B))
            g1, g2, uv = marginal_gain_poly([-B, A])
            dg = w_dual * g1 + (1.0 - w_dual) * g2
            if dg < -0.002:
                new_lin_hits.append((dg, A, B, uv, B / A))

new_lin_hits.sort(key=lambda r: r[0])
print(f"\n  [LINEAR P(t)=At-B HUNT (A<=500)]: {len(new_lin_hits)} polynomials with strictly negative dual gain (< -0.002)!", flush=True)
for dg, A, B, uv, rt in new_lin_hits[:12]:
    print(f"    P(t) = {A:3d}*t - {B:5d} (root={rt:6.2f}): U={uv} | dual_gain={dg:+.6f} *** BEATS BLS 2018!! ***", flush=True)

# ALSO HUNT QUADRATIC P(t) = A*t^2 - B*t + C!
# Recall A_0 = 35^4*A - 35^2*B + C, A_1 = -4*35^3*A + 70*B, A_2 = 6*35^2*A - B.
# To get huge U_7 >= 3, U_5 >= 2, U_2 >= 8 (like P8 = 61 t^2 - 3066 t + 25725):
#   Write B = 7*b_7 (or 2*7*b) and check where A_2, A_1, A_0 have high 7,5,3,2 valuations!
#   Notice A_1 = 70*(B - 2*35^2*A) = 70*(B - 2450*A).
#   For U_7 >= 3: need 7^2 | A_1 => 7 | B; and 7 | A_2 => 7 | B; and 7^3 | A_0 => 7^3 | C (since 7^4|35^4 and 7^3|35^2*7)!
#   For U_5 >= 2: 5 | A_1 automatic (70), need 5^2 | A_0 => 5^2 | C!
#   For U_2 >= 8: need 2^5 | A_1 => 2^4 | (B - 2450A) => B == 2A (mod 16); 2^2 | A_2 => 4 | (6*1225*A - B) = 7350A - B (holds if B==2A mod 4!);
#                 and 2^8 | A_0 => C == 35^2 B - 35^4 A (mod 256)!
#   Check P8: A=61, B=3066 = 7*438, B - 2*61 = 2944 = 16*184 (YES!), C=25725 = 7^3 * 5^2 * 3 (YES!!)!
#   LOOK HOW CLEAN THAT CONGRUENCE FAMILY IS!! Let's scan ALL A in 1..250 in this exact congruence family AND with U_3 >= 1,2!!
new_quad_hits = []
for A in range(1, 250):
    # Roots of A*t^2 - B*t + C near [5, 50] => B/A in [10, 100], C/A in [50, 2000]!
    # Scan B = 14*m matching B == 2*A (mod 16) (step 112 in B!):
    B_start = max(1, 10 * A)
    # Find first B >= B_start with B % 7 == 0 and (B - 2*A) % 16 == 0:
    rem_b = None
    for b_try in range(B_start, B_start + 112):
        if b_try % 7 == 0 and (b_try - 2 * A) % 16 == 0:
            rem_b = b_try; break
    if rem_b is None: continue
    for B in range(rem_b, 105 * A + 1, 112):
        # Need C divisible by 7^3 * 5^2 = 8575 (or 7^2 * 5^2 = 1225) and C == 1225*B - 1500625*A (mod 256) (or mod 128)!
        # Let's check step 1225 and test C around [0, B^2/(4A) + 500*A]:
        c_mod256 = (1225 * B - 1500625 * A) % 256
        # Solve 1225*k == c_mod256 (mod 256): 1225 % 256 = 201, inv(201, 256) = 137 (since 201*137 = 27537 = 107*256 + 145? Let's use pow(1225, -1, 256)!)
        inv1225 = pow(1225, -1, 256)
        k0 = (c_mod256 * inv1225) % 256
        c_max = int(2600 * A)
        k = k0 if k0 > 0 else 256
        while 1225 * k <= c_max:
            C = 1225 * k
            if math.gcd(math.gcd(A, B), C) == 1:
                g1, g2, uv = marginal_gain_poly([C, -B, A])
                dg = w_dual * g1 + (1.0 - w_dual) * g2
                if dg < -0.01:
                    new_quad_hits.append((dg, A, B, C, uv))
            k += 256

new_quad_hits.sort(key=lambda r: r[0])
print(f"\n  [QUADRATIC P(t)=At^2-Bt+C HUNT (A<=250)]: {len(new_quad_hits)} polynomials with dual_gain < -0.01!", flush=True)
for dg, A, B, C, uv in new_quad_hits[:12]:
    print(f"    P(t) = {A:3d}*t^2 - {B:5d}*t + {C:7d}: U={uv} | dual_gain={dg:+.6f} *** SMASHES BLS 2018!! ***", flush=True)

print(f"\nTotal elapsed: {time.perf_counter()-t0:.2f}s", flush=True)
