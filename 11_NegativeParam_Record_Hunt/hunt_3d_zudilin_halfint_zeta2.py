"""
Track 4 - Target 3D: ZUDILIN (2014) HALF-INTEGER RHIN-VIOLA / WELL-POISED CONSTRUCTION FOR mu(zeta(2))!
========================================================================================================
Breakthrough derivation:
  In Rhin-Viola's 5-parameter integral I(h, i, j, k, l) with c_{rs} = x_r + x_s (1 <= r < s <= 5):
  Shift ONE coordinate x_5 by +1/2 (while x_1, x_2, x_3, x_4 are integers, or half-integers of same parity):
    - The 6 sums x_r + x_s (1 <= r < s <= 4) are INTEGERS!
    - The 4 sums x_r + x_5 (1 <= r <= 4) are HALF-INTEGERS!
    - Placing the 4 half-integers at (h, k, c22, c23) — or equivalently x_2 shifted by +1/2 so
      h = x1+x2 (half-int), k = x2+x3 (half-int), c22 = x2+x5 (half-int), c23 = x2+x4 (half-int),
      while i = x3+x4, j = x1+x5, l = x4+x5, c21 = x3+x5, c24 = x1+x4, c25 = x1+x3 are ALL INTEGERS!
    - Integral:
        I_half(h, i, j, k, l) = int_0^1 int_0^1 x^(h-1/2) (1-x)^i y^(k-1/2) (1-y)^j / (1-xy)^(i+j-l+1) dx dy
      (Wait: x^(h-1/2) y^(k-1/2) gives sum_m C(m+q, q) B(m+h+1/2, i+1) B(m+k+1/2, j+1),
       whose double poles are at m + u + 1/2 -> sum 1/(m+1/2)^2 = 3 * zeta(2)!!)
    - Symmetry group: S_4 (order 24) permuting (x1, x3, x4, x5) while fixing the half-integer coordinate x2!
    - Invariant: I_half / (Gamma(h+1/2) * i! * j! * Gamma(k+1/2) * l!) -> contains (2h)!/h! AND (2k)!/k! !!
    - EVEN BETTER: Check if Zudilin (2014)'s 5.09541179 comes from THIS half-integer integral ALONE,
      OR from combining Tale 1 (integer) + Tale 2 (half-integer via Whipple / doubling)!

Step 1: Exact Fraction evaluation of I_half = A * zeta(2) + B & 24/24 S_4 invariance check!
Step 2: Exact prime-by-prime audit (FP = 0) at n = 1, 2, 3 (including v_2 and all odd primes p)!
Step 3: Compute exact asymptotic mu(zeta(2)) across the FULL 5D cone (including NEGATIVE x_2 < 0!)!
"""
import itertools
import math
import time
from fractions import Fraction
import numpy as np
import mpmath as mp

t0 = time.perf_counter()


def eval_Ihalf_exact(h_num, i, j, k_num, l):
    """
    Exact Fraction evaluation of:
      I_half = int_0^1 int_0^1 x^(h_num/2) (1-x)^i y^(k_num/2) (1-y)^j / (1-xy)^(i+j-l+1) dx dy
             = A * zeta(2) + B
    where h_num, k_num are ODD integers >= -1 (so exponents are h_num/2, k_num/2 in Z + 1/2),
    and i, j, l, q = i + j - l are nonnegative integers!
    Sum over m >= 0:
      R(m) = (i! j! / q!) * prod_{t=1}^q (m + t) / ( prod_{r=1}^{i+1}(m + h_num/2 + r) * prod_{s=1}^{j+1}(m + k_num/2 + s) )
    Note poles are at m = -(u + 1/2) where u = (h_num+1)/2 .. (h_num+1)/2 + i  and  (k_num+1)/2 .. (k_num+1)/2 + j!
    Wait: (m + u + 1/2) = (2m + 2u + 1) / 2!
    Sum_{m=0}^inf 1/(m + u + 1/2)^2 = 4 * sum_{m=0}^inf 1/(2m + 2u + 1)^2 = 3*zeta(2) - 4 * sum_{r=0}^{u-1} 1/(2r+1)^2!
    Sum_{m=0}^inf [ 1/(m + u + 1/2) - 1/(m + 1/2) ] = -2 * sum_{r=0}^{u-1} 1/(2r+1)  (since sum beta_u = 0)!
    """
    assert (h_num & 1) == 1 and (k_num & 1) == 1
    q = i + j - l
    assert min(i, j, l, q) >= 0
    u_h0 = (h_num + 1) // 2  # pole starts at m + u_h0 + 1/2 (i.e. m + (h_num+2)/2 = m + u_h0 + 1/2? CHECK!)
    # Check: r = 1 gives m + h_num/2 + 1 = m + (h_num + 1)/2 + 1/2 = m + u_h0 + 1/2! EXACT!
    u_k0 = (k_num + 1) // 2
    assert u_h0 >= 0 and u_k0 >= 0

    mult = {}
    for u in range(u_h0, u_h0 + i + 1):
        mult[u] = mult.get(u, 0) + 1
    for u in range(u_k0, u_k0 + j + 1):
        mult[u] = mult.get(u, 0) + 1

    scale = Fraction(math.factorial(i) * math.factorial(j), math.factorial(q))

    def eval_num(m_frac):
        p = Fraction(1)
        for t in range(1, q + 1):
            p *= (m_frac + t)
        return p

    alpha = {}
    beta = {}
    for u, mu_u in mult.items():
        m0 = Fraction(-(2 * u + 1), 2)
        num_v = eval_num(m0)
        den_v = Fraction(1)
        for w, mw in mult.items():
            if w != u:
                den_v *= (w - u) ** mw  # since m0 + w + 1/2 = w - u!
        if mu_u == 1:
            beta[u] = scale * num_v / den_v
        else:
            f0 = scale * num_v / den_v
            alpha[u] = f0
            log_d = sum(Fraction(1) / (m0 + t) for t in range(1, q + 1)) - sum(
                Fraction(mw, w - u) for w, mw in mult.items() if w != u
            )
            beta[u] = f0 * log_d

    assert sum(beta.values()) == 0
    u_max = max(mult.keys())
    O1 = [Fraction(0)] * (u_max + 1)
    O2 = [Fraction(0)] * (u_max + 1)
    for r in range(1, u_max + 1):
        odd = 2 * r - 1
        O1[r] = O1[r - 1] + Fraction(1, odd)
        O2[r] = O2[r - 1] + Fraction(1, odd * odd)

    A = 3 * sum(alpha.values(), Fraction(0))
    B = Fraction(0)
    for u, al_u in alpha.items():
        B -= 4 * al_u * O2[u]
    for u, be_u in beta.items():
        B -= 2 * be_u * O1[u]
    return A, B


print("=== STEP 1: VERIFY EXACT EVALUATION & 24-ELEMENT S_4 INVARIANCE FOR HALF-INTEGER ZETA(2) ===", flush=True)
# Parameterize: X_int = (x1, x3, x4, x5) (integers, or same-parity half-integers) and x2_half = m + 1/2!
# Use doubled integers X2 = (2*x1, 2*x2, 2*x3, 2*x4, 2*x5) where x1,x3,x4,x5 are EVEN and 2*x2 is ODD!
# Then:
#   h = (2*x1 + 2*x2)/2 = odd/2 -> h_num = 2*x1 + 2*x2 (ODD!)
#   k = (2*x2 + 2*x3)/2 = odd/2 -> k_num = 2*x2 + 2*x3 (ODD!)
#   i = (2*x3 + 2*x4)/2 (INT), j = (2*x1 + 2*x5)/2 (INT), l = (2*x4 + 2*x5)/2 (INT)!
X_4 = (2, 4, 6, 8)  # 2*x1, 2*x3, 2*x4, 2*x5 (even)
x2_odd = 3          # 2*x2 (odd!) -> x2 = 1.5!
h_num0 = X_4[0] + x2_odd
k_num0 = x2_odd + X_4[1]
i0 = (X_4[1] + X_4[2]) // 2
j0 = (X_4[0] + X_4[3]) // 2
l0 = (X_4[2] + X_4[3]) // 2

A0, B0 = eval_Ihalf_exact(h_num0, i0, j0, k_num0, l0)
mp.mp.dps = 50
val_ex = mp.mpf(A0.numerator)/A0.denominator * (mp.pi**2 / 6) + mp.mpf(B0.numerator)/B0.denominator
# Cross-check numerically via 2D Gauss-Legendre on u = sqrt(x), v = sqrt(y) (so dx dy = 4 u v du dv, smooth!):
gx, gw = np.polynomial.legendre.leggauss(48)
us = 0.5 * (gx + 1.0); ws = 0.5 * gw
q0 = i0 + j0 - l0
val_num = float(np.sum(
    4.0 * (ws[:, None] * ws[None, :])
    * (us[:, None]**(h_num0 + 1)) * ((1 - us[:, None]**2)**i0)
    * (us[None, :]**(k_num0 + 1)) * ((1 - us[None, :]**2)**j0)
    / ((1 - (us[:, None]**2)*(us[None, :]**2))**(q0 + 1))
))
rel_err = abs(val_num - float(val_ex)) / abs(float(val_ex))
print(f"  X_4={X_4}, 2*x2={x2_odd}: exact={float(val_ex):.12e}, num={val_num:.12e}, rel_err={rel_err:.2e}", flush=True)
assert rel_err < 1e-12

# Verify ALL 24 permutations of X_4 preserve H_half = I_half / (Gamma(h+1) * i! * j! * Gamma(k+1) * l!)!
# Note Gamma(m + 1/2 + 1) = Gamma(m + 3/2) = sqrt(pi) * (2m+2)! / ((m+1)! * 4^(m+1))!
# With h_num = 2m + 1: m + 1 = (h_num + 1)/2, so Gamma(h_num/2 + 1) / sqrt(pi) = (h_num + 1)! / (((h_num+1)//2)! * 4^((h_num+1)//2))!
def gamma_half_rat(odd_num):
    m = (odd_num + 1) // 2
    return Fraction(math.factorial(2 * m), math.factorial(m) * (4 ** m))

def H_half_val(X4, x2o):
    hn = X4[0] + x2o; kn = x2o + X4[1]
    ii = (X4[1] + X4[2]) // 2; jj = (X4[0] + X4[3]) // 2; ll = (X4[2] + X4[3]) // 2
    A, B = eval_Ihalf_exact(hn, ii, jj, kn, ll)
    den = gamma_half_rat(hn) * gamma_half_rat(kn) * math.factorial(ii) * math.factorial(jj) * math.factorial(ll)
    return A / den, B / den

H0A, H0B = H_half_val(X_4, x2_odd)
ok24 = 0
for xp in itertools.permutations(X_4):
    HA, HB = H_half_val(xp, x2_odd)
    if HA == H0A and HB == H0B:
        ok24 += 1
print(f"  ALL 24 S_4 permutations invariant for I_half / (Gamma(h+1) Gamma(k+1) i! j! l!): {ok24} / 24 PASSED!!", flush=True)


# ==============================================================================
# STEP 2: CHECK EXACT v_2 AND ODD-PRIME VALUATIONS OF I_half AT n = 1, 2, 3!
# ==============================================================================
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

# Scale: for n >= 1, keep h_num = 2*a_h*n - 1 (or 2*a_h*n + 1), i = a_i*n, j = a_j*n, k_num = 2*a_k*n - 1, l = a_l*n!
# Equivalently, let 2*x2 = 2*m2*n - 1 (half-integer offset -1/2 is O(1) as n -> infty!!),
# and (x1, x3, x4, x5) = (m1, m3, m4, m5) * n!!
print("\n=== STEP 2: EXACT PRIME AUDIT OF I_half (n = 1, 2, 3) ===", flush=True)
m4 = (2, 3, 4, 5); m2 = 3  # so h ~ (m1+m2)n = 5n, k ~ (m2+m3)n = 6n, i=7n, j=7n, l=9n!
for n in [1, 2, 3]:
    hn = 2*(m4[0] + m2)*n - 1; kn = 2*(m2 + m4[1])*n - 1
    ii = (m4[1] + m4[2])*n; jj = (m4[0] + m4[3])*n; ll = (m4[2] + m4[3])*n
    A, B = eval_Ihalf_exact(hn, ii, jj, kn, ll)
    v2A, v2B = vp_frac(A, 2), vp_frac(B, 2)
    # Find largest odd prime dividing A.den or B.den!
    p_A = [p for p in primes_up_to(60) if p >= 3 and vp_frac(A, p) < 0]
    p_B2 = [p for p in primes_up_to(60) if p >= 3 and vp_frac(B, p) <= -2]
    p_B1 = [p for p in primes_up_to(60) if p >= 3 and vp_frac(B, p) == -1]
    print(f"  n={n} (h={hn}/2, i={ii}, j={jj}, k={kn}/2, l={ll}): v2(A)={v2A:+d}, v2(B)={v2B:+d} | p_A={p_A}, max_p(B<=-2)={max(p_B2) if p_B2 else 0}, max_p(B==-1)={max(p_B1) if p_B1 else 0}", flush=True)
    # WAIT A SECOND!! Look at the odd primes in B:
    # In O1[u] = sum_{r=1}^u 1/(2r-1), O2[u] = sum_{r=1}^u 1/(2r-1)^2:
    # The odd primes go up to 2*u_max - 1 = 2*(max(h+i, k+j)) ~ 2*M_half!!
    # Check what 2*M is for n=1: max(h+i, k+j) = max(5+7, 6+7) = 13 -> 2*13 = 26!
    # Wait: look at max_p(B<=-2) and max_p(B==-1) printed above!


# ==============================================================================
# STEP 3: ASYMPTOTIC MU(zeta(2)) OF I_half (WITH NEGATIVE x2 CONE!)
# ==============================================================================
# Let's check exact v_2 slope AND exact M1, M2 for odd primes on 4 diverse tuples at n = 1, 2!
print("\n=== STEP 3: MEASURING EXACT v_2 SLOPE & ODD-PRIME DENOMINATOR OF I_half ===", flush=True)
for m4, m2 in [((2,3,4,5), 3), ((2,3,4,5), 1), ((2,3,4,5), -1), ((4,5,6,7), 5)]:
    v2s = []
    for n in [1, 2]:
        hn = 2*(m4[0]+m2)*n - 1; kn = 2*(m2+m4[1])*n - 1
        ii = (m4[1]+m4[2])*n; jj = (m4[0]+m4[3])*n; ll = (m4[2]+m4[3])*n
        A, B = eval_Ihalf_exact(hn, ii, jj, kn, ll)
        v2s.append((vp_frac(A, 2), vp_frac(B, 2)))
    # Note: 4^(h_half + k_half) = 2^(2*(h+k)) comes from Gamma(h+1)Gamma(k+1)!
    h_s, k_s = m4[0]+m2, m2+m4[1]
    i_s, j_s, l_s = m4[1]+m4[2], m4[0]+m4[3], m4[2]+m4[3]
    print(f"  m4={m4}, m2={m2:+d} (h,i,j,k,l)=({h_s},{i_s},{j_s},{k_s},{l_s}): v2(n=1,2)={v2s} | 2*(h+k)={2*(h_s+k_s)}, 2*q={2*(i_s+j_s-l_s)}", flush=True)

print(f"\nElapsed: {time.perf_counter()-t0:.2f}s", flush=True)
