"""
Probe Salikhov (2007) [5.125] & Wu-Wang (2014) [5.1163051] 1D integral for mu(ln 3):
  I(a, b, c) = int_{-1}^1 y^(2b) * (1 - y^2)^a / (4 - y^2)^(c + 1) dy  =  A * ln(3) + B!
AND generalized with extra factors Q(y^2) in Z[y^2] (like Wu-Wang 2014 / Salikhov 2007 / Bondareva-Luchin-Salikhov 2018)!
Check:
  1. Exact Fraction evaluation I = A * ln(3) + B (verify non-zero, check v_2, v_3, Cartier primes!)
  2. Exact saddle points in u = y^2 in [0, 1] and u_out > 4!
  3. Exact Cartier prime cancellation mod p (and exact digamma logD)!
  4. Check if optimizing (a, b, c) reproduces Salikhov's 5.125 and Wu-Wang's 5.1163051 — AND test if adding
     new Cartier-preserving factors or Bai-style fine rational tuning beats 5.1163051!!
"""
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


def eval_salikhov_y2_ln3(a, b, c, extra_u=()):
    """
    Exact Fraction evaluation of:
      I = int_{-1}^1 (y^2)^b * (1 - y^2)^a * prod Q_i(y^2)^{e_i} / (4 - y^2)^(c + 1) dy
        = A * ln(3) + B.
    Set W = 4 - y^2, so y^2 = 4 - W, 1 - y^2 = W - 3!
    Then integrand = sum_j c_j W^(j - c - 1).
    Recall J_m = int_{-1}^1 dy / (4 - y^2)^m:
      d/dy [ y / (4 - y^2)^k ] = 1/W^k + 2k y^2 / W^(k+1) = (1 - 2k)/W^k + 8k / W^(k+1)
      Integrating over [-1, 1] (where W(+-1) = 3):
        2 / 3^k = (1 - 2k) J_k + 8k J_{k+1}
        => J_{k+1} = ((2k - 1) J_k + 2 / 3^k) / (8k),  J_1 = (1/2) ln(3)!
    And I_k = int_{-1}^1 (4 - y^2)^k dy:
      d/dy [ y W^k ] = W^k - 2k y^2 W^(k-1) = (2k + 1) W^k - 8k W^(k-1)
      Integrating over [-1, 1]:
        2 * 3^k = (2k + 1) I_k - 8k I_{k-1}
        => I_k = (8k I_{k-1} + 2 * 3^k) / (2k + 1),  I_0 = 2!
    """
    # Build numerator polynomial in W: y^2 = 4 - W = [4, -1], 1 - y^2 = W - 3 = [-3, 1]
    numW = poly_mul(poly_pow([4, -1], b), poly_pow([-3, 1], a))
    for Qu, e in extra_u:
        # Substitute u = 4 - W into Qu(u)
        QW = [0]
        up = [1]
        for coeff in Qu:
            if coeff:
                if len(QW) < len(up): QW += [0] * (len(up) - len(QW))
                for idx, val in enumerate(up): QW[idx] += coeff * val
            up = poly_mul(up, [4, -1])
        numW = poly_mul(numW, poly_pow(QW, e))

    shift = c + 1
    max_m = shift
    max_k = max(0, len(numW) - 1 - shift)
    JM = [(Fraction(0), Fraction(0)), (Fraction(1, 2), Fraction(0))]
    for k in range(1, max_m):
        ja, jb = JM[-1]
        JM.append((ja * Fraction(2*k - 1, 8*k), (jb*(2*k - 1) + Fraction(2, 3**k)) / (8*k)))
    IK = [Fraction(2)]
    for k in range(1, max_k + 1):
        IK.append((8*k*IK[-1] + 2 * Fraction(3**k)) / (2*k + 1))

    A = Fraction(0); B = Fraction(0)
    for j, cj in enumerate(numW):
        if cj == 0: continue
        pw = j - shift
        if pw < 0:
            ja, jb = JM[-pw]; A += cj*ja; B += cj*jb
        else:
            B += cj * IK[pw]
    return A, B


print("=== 1. EXACT AUDIT OF int_{-1}^1 y^(2b) (1-y^2)^a / (4-y^2)^(c+1) dy ===", flush=True)
mp.mp.dps = 120

def digamma_vec(x):
    r = np.zeros_like(x, dtype=np.float64)
    xv = x.astype(np.float64, copy=True)
    for _ in range(12): r -= 1.0/xv; xv += 1.0
    inv = 1.0/xv; inv2 = inv*inv
    r += np.log(xv) - 0.5*inv - inv2*(1/12 - inv2*(1/120 - inv2*(1/252 - inv2*(1/240 - inv2*(1/132 - inv2*(691/32760 - inv2/12))))))
    return r

# Test (a, b, c) with b ~ c (so 2-adic valuation of (4-W)^b cancels 8^c = 2^(3c) -> wait:
#   J_m has (8k)^(m-1), i.e., v_2(A_m^(0)) = -1 - 2(m-1) - (m-1 - s_2(m-1)) = -3(m-1) - 1 + O(log m)?
#   WAIT: check J_{k+1} = ((2k-1) J_k + 2/3^k) / (8k):
#     (2k-1) is ODD; 8k has v_2 = 3 + v_2(k); sum v_2(8k) = 3(m-1) + v_2((m-1)!) ~ 4(m-1)!
#   Wait: v_2((4-W)^b) = 2b! So if b = 2c, 2b = 4c COMPLETELY CANCELS 4(m-1)!!
#   HOLD EVERYTHING!! CHECK (a, b, c) = (1, 2, 1), (2, 3, 2), (2, 4, 2), (3, 5, 3) RIGHT NOW!!
for a0, b0, c0 in [(1, 1, 1), (1, 2, 1), (2, 3, 2), (3, 4, 2), (3, 5, 3), (4, 6, 3), (5, 7, 4)]:
    # Exact saddles of F(u) = u^b0 * (1-u)^a0 / (4-u)^c0:
    #   b0/u - a0/(1-u) + c0/(4-u) = 0
    #   b0(1-u)(4-u) - a0*u*(4-u) + c0*u*(1-u) = 0
    #   (b0 + a0 - c0) u^2 + (-5 b0 - 4 a0 + c0) u + 4 b0 = 0
    Aq = a0 + b0 - c0
    Bq = -5*b0 - 4*a0 + c0
    Cq = 4*b0
    if Aq == 0:
        u_in = -Cq / Bq; u_out = 1e9
    else:
        sq = math.sqrt(Bq*Bq - 4*Aq*Cq)
        roots = sorted([(-Bq - sq)/(2*Aq), (-Bq + sq)/(2*Aq)])
        u_in = [r for r in roots if 0 < r < 1][0]
        u_out = [r for r in roots if r > 4 or r < 0][0]
    M_in = -(b0*math.log(u_in) + a0*math.log(1-u_in) - c0*math.log(4-u_in))
    M_out = b0*math.log(abs(u_out)) + a0*math.log(abs(1-u_out)) - c0*math.log(abs(4-u_out))
    print(f"\n(a,b,c)=({a0},{b0},{c0}): u_in={u_in:.5f} (M_in={M_in:.5f}), u_out={u_out:.5f} (M_out={M_out:.5f})", flush=True)
    for n in [2, 4, 6]:
        A, B = eval_salikhov_y2_ln3(a0*n, b0*n, c0*n)
        Iv = mp.mpf(A.numerator)/A.denominator * mp.log(3) + mp.mpf(B.numerator)/B.denominator
        lA = float(mp.log(abs(mp.mpf(A.numerator)/A.denominator))) / n
        lI = float(mp.log(abs(Iv))) / n
        L = math.lcm(A.denominator, B.denominator)
        G = math.gcd(int(A*L), int(B*L))
        logD_n = (math.log(L) - math.log(G)) / n
        mu_n = 1.0 + (lA + logD_n) / (-lI - logD_n) if (-lI - logD_n) > 0 else 999.0
        print(f"  n={n}: lA={lA:+.4f}, lI={lI:+.4f} | v2=({vp_frac(A,2)},{vp_frac(B,2)}), v3=({vp_frac(A,3)},{vp_frac(B,3)}) | logD_n={logD_n:.4f}, mu_n={mu_n:.4f}", flush=True)
    # Check Cartier prime cancellation at n = 6!
    n = 6
    A, B = eval_salikhov_y2_ln3(a0*n, b0*n, c0*n)
    M_deg = max(c0, 2*(a0 + b0 - c0))
    saved = []
    for p in primes_up_to(M_deg * n):
        if p < 11: continue
        vo = min(vp_frac(A, p), vp_frac(B, p))
        if vo >= 0:
            saved.append((p, round((n/p) % 1.0, 3), vo))
    print(f"  Cartier saved primes p>=11 at n=6 ({len(saved)}/{len([p for p in primes_up_to(M_deg*n) if p>=11])}): {saved[:10]}", flush=True)
