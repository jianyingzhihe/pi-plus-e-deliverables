"""
Track 4 - Target 4C: Complete Exact First-Order Derivative Table (INCLUDING Cartier!) at ZZ & Bai
                     + Exact Finite-n (n=1..8) Prime Valuation Audit on Top Gradient Winners!
"""
import cmath
import math
import time
from fractions import Fraction
import numpy as np

t0 = time.perf_counter()


def v_p(n, p):
    if n == 0: return 10**9
    n = abs(n); c = 0
    while n % p == 0: n //= p; c += 1
    return c


def vp_frac(fr, p):
    return v_p(fr.numerator, p) - v_p(fr.denominator, p)


def primes_up_to(N):
    s = [True] * (N + 1)
    for i in range(2, int(N**0.5) + 1):
        if s[i]:
            for j in range(i * i, N + 1, i): s[j] = False
    return [i for i in range(2, N + 1) if s[i]]


def poly_mul(p, q, deg_limit=None):
    lp, lq = len(p), len(q)
    out = lp + lq - 1
    if deg_limit is not None: out = min(out, deg_limit + 1)
    res = [0] * out
    for i, pi in enumerate(p):
        if pi:
            lim = min(lq, out - i)
            for j in range(lim): res[i + j] += pi * q[j]
    return res


def poly_pow(p, e, deg_limit=None):
    res = [1]; base = list(p)
    while e > 0:
        if e & 1: res = poly_mul(res, base, deg_limit)
        e >>= 1
        if e > 0: base = poly_mul(base, base, deg_limit)
    return res


def shift6(pY):
    res = [0] * len(pY); zp = [1]
    for c in pY:
        if c:
            for i, v in enumerate(zp): res[i] += c * v
        zp = poly_mul(zp, [6, 1])
    return res


def poly_M5_L2(pY):
    hs = shift6(pY)
    M5 = min(v_p(h, 5) + 2 * j for j, h in enumerate(hs) if h != 0)
    pts2 = [(j, v_p(h, 2)) for j, h in enumerate(hs) if h != 0]
    L2_half = min(v + 0.5 * j for j, v in pts2)
    return M5, L2_half, hs[0]


def poly_val_c(pY, z):
    v = 0.0 + 0.0j
    for c in reversed(pY): v = v * z + c
    return v


def digamma_vec(x):
    r = np.zeros_like(x, dtype=np.float64)
    xv = x.astype(np.float64, copy=True)
    for _ in range(12): r -= 1.0/xv; xv += 1.0
    inv = 1.0/xv; inv2 = inv*inv
    r += np.log(xv) - 0.5*inv - inv2*(1/12 - inv2*(1/120 - inv2*(1/252 - inv2*(1/240 - inv2*(1/132 - inv2*(691/32760 - inv2/12))))))
    return r


def exact_3fac_cartier(a0, c0, d0, b0, deg_Q_Y):
    assert c0 % 2 == 0
    duQ = 2 * deg_Q_Y
    M0 = max(b0, 4 * a0 + c0 + duQ * d0 - 2 * b0)
    S = abs(4 * a0 + c0 + duQ * d0 - 2 * b0)
    arrs = [np.array([0.0, 1.0, 1.0 / M0])]
    for d in (a0, c0, d0, b0, S):
        if d > 1: arrs.append(np.arange(1, d, dtype=np.float64) / d)
    pts = np.concatenate(arrs); pts.sort()
    keep = np.empty(len(pts), dtype=bool); keep[0] = True; keep[1:] = (pts[1:] - pts[:-1]) > 1e-13
    pts = pts[keep]
    u, v = pts[:-1], pts[1:]; mid = 0.5 * (u + v)
    fa = (a0 * mid) % 1.0; fc = (c0 * mid) % 1.0; fd = (d0 * mid) % 1.0; fb = (b0 * mid) % 1.0
    c_odd = (np.floor(c0 * mid).astype(np.int64) & 1) == 1
    deg_u = 4.0 * fa + fc + duQ * fd
    hit = np.where(c_odd, deg_u <= 2.0 * fb, 2.0 * fb - deg_u >= 1.0)
    uh, vh = u[hit], v[hit]
    if len(uh) == 0: return 0.0, M0 / b0
    invM = 1.0 / M0
    part_kge1 = digamma_vec(1.0 + vh) - digamma_vec(1.0 + uh)
    u0 = np.maximum(uh, invM); v0 = np.maximum(vh, invM)
    part_k0 = np.where(v0 > u0, 1.0 / u0 - 1.0 / v0, 0.0)
    return float(np.sum(part_k0 + part_kge1)) / b0, M0 / b0


def zz_saddles(a, c):
    c3 = 2*a + 0.5*c - 1.0
    c2_p = -44*a - 9.5*c - 6.0
    c1_p = -150*a - 62.5*c - 25.0
    c0_p = -312.5*c
    roots_r = np.roots([c3, c2_p, c1_p, c0_p])
    res = []
    for r in roots_r:
        Y = (r - 1.0) / 4.0
        lv = (a*cmath.log(Y*Y+2*Y+2) + 0.5*c*cmath.log(4*Y+1) - cmath.log(Y-6)).real
        res.append((lv, Y))
    res.sort(key=lambda u: u[0])
    return res[0], res[-1]


# ==============================================================================
# PART 1: EXACT FIRST-ORDER DIRECTIONAL DERIVATIVE d(mu)/d(eps)|_{0^+} AT ZZ (b0=1200) & BAI (b0=5570)!
# ==============================================================================
# Check exact total d(mu)/d(eps) at ZZ (a0=800, c0=800, b0=1200; eps=1/1200)
# AND at Bai (a0=3714, c0=3714, b0=5570; eps=1/5570) across ALL (da, dc) in [-2..2] x [-4..4] (including da=dc)!
sc_zz, M_zz = exact_3fac_cartier(4, 4, 0, 6, 1)
(c1_z, Yin_z), (c2_z, Yout_z) = zz_saddles(2/3, 2/3)
c0_z = M_zz - sc_zz - (2/3 - 0.5)*math.log(2)
mu_zz = 1.0 - (c2_z + c0_z) / (c1_z + c0_z)
Az = -(c1_z + c0_z); Bz = c2_z + c0_z
wz1 = Bz/(Az*Az); wz2 = 1.0/Az; wz0 = (Az+Bz)/(Az*Az)

sc_bai, M_bai = exact_3fac_cartier(3714, 3714, 0, 5570, 1)
(c1_b, Yin_b), (c2_b, Yout_b) = zz_saddles(3714/5570, 3714/5570)
c0_b = M_bai - sc_bai - (3714/5570 - 0.5)*math.log(2)
mu_bai = 1.0 - (c2_b + c0_b) / (c1_b + c0_b)
Ab = -(c1_b + c0_b); Bb = c2_b + c0_b
wb1 = Bb/(Ab*Ab); wb2 = 1.0/Ab; wb0 = (Ab+Bb)/(Ab*Ab)

lP1_in = math.log(abs(poly_val_c([2, 2, 1], Yin_z)))
lP1_out = math.log(abs(poly_val_c([2, 2, 1], Yout_z)))
lP2_in = math.log(abs(poly_val_c([1, 4], Yin_z)))
lP2_out = math.log(abs(poly_val_c([1, 4], Yout_z)))

print("=" * 105, flush=True)
print("PART 1: EXACT DIRECTIONAL DERIVATIVE d(mu)/d(eps)|_{0^+} (INCLUDING EXACT CARTIER!) AT ZZ (b0=1200) & BAI (b0=5570)", flush=True)
print("=" * 105, flush=True)
print(f"  ZZ  = {mu_zz:.12f} (sc={sc_zz:.8f}) | Bai = {mu_bai:.12f} (sc={sc_bai:.8f})", flush=True)

# Precompute Cartier at b0=1200 (ZZ) and b0=5570 (Bai) for (da, dc) including phase-locked da=dc!
shifts = [(0, 0), (-1, 0), (0, -2), (-1, -2), (-2, -2), (1, 0), (0, 2), (2, 2), (-2, 0), (0, -4)]
cart_z = {(deg, da, dc): exact_3fac_cartier(800+da, 800+dc, 1, 1200, deg) for deg in [1,2,3,4] for da, dc in shifts}
cart_b = {(deg, da, dc): exact_3fac_cartier(3714+da, 3714+dc, 1, 5570, deg) for deg in [1,2,3,4] for da, dc in shifts}

# Check PURE (da, dc) WITHOUT Q (i.e. d0=0) at ZZ(1200) to understand the baseline slope!
print("\n  [Baseline ZZ(1200) pure (da, dc) shift slopes WITHOUT Q (showing why Bai moved along da=dc=+2)]:", flush=True)
for da, dc in [(-1,0), (0,-2), (1,0), (0,2), (2,2), (-2,-2)]:
    sc0, M0 = exact_3fac_cartier(800+da, 800+dc, 0, 1200, 1)
    dc1 = (da*lP1_in + 0.5*dc*lP2_in)/1200.0
    dc2 = (da*lP1_out + 0.5*dc*lP2_out)/1200.0
    v5 = max(0.0, 2*1200 - 2*(800+da) - (800+dc))/1200.0
    dc0 = (M0 - M_zz) - (sc0 - sc_zz) - (da/1200.0)*math.log(2) + v5*math.log(5)
    dmu = wz1*dc1 + wz2*dc2 + wz0*dc0
    print(f"    (da={da:+d}, dc={dc:+d}): dsc={sc0-sc_zz:+.7f}, dmu={dmu:+.7f} (dmu/eps={dmu*1200:+.4f})", flush=True)

# Evaluate ALL irreducible candidate polynomials (rich deg 1..4 dictionary!)
poly_dict = []
# Deg 1 (coprime, 1<=q1<=25, -25<=q0<=25)
for q1 in range(1, 26):
    for q0 in range(-25, 26):
        if math.gcd(abs(q0), q1) != 1 or 6*q1+q0 == 0 or [q0, q1] == [1, 4]: continue
        poly_dict.append([q0, q1])
# Deg 2 (primitive, 5|Q(6), 1<=q2<=18)
for q2 in range(1, 19):
    for q1 in range(-5, 3*q2+8):
        rem5 = (-(36*q2 + 6*q1)) % 5
        for q0 in range(-10 + ((rem5+10)%5), 3*q2+12, 5):
            if math.gcd(math.gcd(abs(q0), abs(q1)), q2) != 1 or 36*q2+6*q1+q0 == 0 or [q0, q1, q2] == [2, 2, 1]: continue
            # Skip reducible quadratics if discriminant is a perfect square!
            disc = q1*q1 - 4*q2*q0
            if disc >= 0 and math.isqrt(disc)**2 == disc: continue
            poly_dict.append([q0, q1, q2])
# Deg 3 (primitive, 25|Q(6), 1<=q3<=8, small at Yin)
for q3 in range(1, 9):
    for q2 in range(0, 4*q3+2):
        for q1 in range(0, 5*q3+4):
            rem25 = (-(216*q3 + 36*q2 + 6*q1)) % 25
            for q0 in range(-10 + ((rem25+10)%25), 4*q3+12, 25):
                if math.gcd(math.gcd(abs(q0), abs(q1)), math.gcd(abs(q2), q3)) != 1 or 216*q3+36*q2+6*q1+q0 == 0: continue
                pY = [q0, q1, q2, q3]
                if abs(poly_val_c(pY, Yin_z)) < 18.0: poly_dict.append(pY)
# Deg 4 (primitive, 25|Q(6), 1<=q4<=4, small at Yin)
for q4 in range(1, 5):
    for q3 in range(1, 5*q4+2):
        for q2 in range(1, 8*q4+2):
            for q1 in range(0, 8*q4+2):
                rem25 = (-(1296*q4 + 216*q3 + 36*q2 + 6*q1)) % 25
                for q0 in range(-5 + ((rem25+5)%25), 5*q4+10, 25):
                    if math.gcd(math.gcd(abs(q0), abs(q1)), math.gcd(abs(q2), math.gcd(abs(q3), q4))) != 1: continue
                    if 1296*q4+216*q3+36*q2+6*q1+q0 == 0: continue
                    pY = [q0, q1, q2, q3, q4]
                    if abs(poly_val_c(pY, Yin_z)) < 10.0: poly_dict.append(pY)

def score_poly(pY, b0, a_base, c_base, M_base, sc_base, cart_tab, w1, w2, w0):
    deg = len(pY) - 1
    M5, L2, q6 = poly_M5_L2(pY)
    v_in = abs(poly_val_c(pY, Yin_z)); v_out = abs(poly_val_c(pY, Yout_z))
    if v_in < 1e-12 or v_out < 1e-12: return 1e9, None
    lQi, lQo = math.log(v_in), math.log(v_out)
    best = (1e9, None)
    for da, dc in shifts:
        sc_n, M_n = cart_tab[(deg, da, dc)]
        dc1 = (da*lP1_in + 0.5*dc*lP2_in + lQi) / b0
        dc2 = (da*lP1_out + 0.5*dc*lP2_out + lQo) / b0
        v5 = max(0.0, 2*b0 - 2*(a_base+da) - (c_base+dc) - M5) / b0
        dc0 = (M_n - M_base) - (sc_n - sc_base) - ((da + L2)/b0)*math.log(2) + v5*math.log(5)
        slope = (w1*dc1 + w2*dc2 + w0*dc0) * b0  # d(mu)/d(eps)!
        if slope < best[0]:
            best = (slope, (da, dc, M5, L2, q6, (sc_n - sc_base)*b0))
    return best

res_zz = []
res_bai = []
for pY in poly_dict:
    sz, dz = score_poly(pY, 1200.0, 800, 800, M_zz, sc_zz, cart_z, wz1, wz2, wz0)
    sb, db = score_poly(pY, 5570.0, 3714, 3714, M_bai, sc_bai, cart_b, wb1, wb2, wb0)
    res_zz.append((sz, len(pY)-1, pY, dz))
    res_bai.append((sb, len(pY)-1, pY, db))

res_zz.sort(key=lambda r: r[0])
res_bai.sort(key=lambda r: r[0])

print(f"\n  Evaluated {len(poly_dict)} irreducible/primitive deg 1-4 polynomials!", flush=True)
print("  TOP 15 AT ZZ (b0=1200) BY TRUE d(mu)/d(eps) [NEGATIVE = BEATS ZZ!]:", flush=True)
for i, (sl, deg, pY, dd) in enumerate(res_zz[:15]):
    da, dc, M5, L2, q6, dsc_e = dd
    rs = np.roots(pY[::-1])
    rstr = ", ".join(f"{z.real:+.2f}{z.imag:+.2f}i" for z in rs[:2])
    print(f"    #{i+1:2d} deg={deg} pY={str(pY):20s} | dmu/deps={sl:+9.4f} | (da,dc)=({da:+d},{dc:+d}) M5={M5} L2={L2:.1f} Q(6)={q6:5d} dsc/deps={dsc_e:+.3f} | {rstr}", flush=True)

print("\n  TOP 15 AT BAI (b0=5570) BY TRUE d(mu)/d(eps) [NEGATIVE = BEATS BAI!]:", flush=True)
for i, (sl, deg, pY, dd) in enumerate(res_bai[:15]):
    da, dc, M5, L2, q6, dsc_e = dd
    rs = np.roots(pY[::-1])
    rstr = ", ".join(f"{z.real:+.2f}{z.imag:+.2f}i" for z in rs[:2])
    print(f"    #{i+1:2d} deg={deg} pY={str(pY):20s} | dmu/deps={sl:+9.4f} | (da,dc)=({da:+d},{dc:+d}) M5={M5} L2={L2:.1f} Q(6)={q6:5d} dsc/deps={dsc_e:+.3f} | {rstr}", flush=True)


# ==============================================================================
# PART 2: EXACT FINITE-n RATIONAL EVALUATION & PRIME AUDIT (n = 1..8) ON TOP 3 WINNERS!
# ==============================================================================
print("\n" + "=" * 105, flush=True)
print("PART 2: EXACT FINITE-n (n = 1..8) PRIME VALUATION AUDIT v_2, v_5, v_p (FP = 0 CHECK!)", flush=True)
print("=" * 105, flush=True)

def poly_Y_to_y(pY):
    Yy = [6, -5, 1]; res = [0]; Yp = [1]
    for c in pY:
        if c:
            if len(res) < len(Yp): res += [0]*(len(Yp)-len(res))
            for idx, val in enumerate(Yp): res[idx] += c*val
        Yp = poly_mul(Yp, Yy)
    return res

def exact_eval_Q(a, k, d, b, pY_Q):
    """Exact Fraction evaluation of J = -i * int_{2-i}^{2+i} (Y^2+2Y+2)^a (4Y+1)^k Q(Y)^d / (Y-6)^(b+1) dy = A + B*pi."""
    facs = [[2, 2, 1], [1, 4], pY_Q]
    exps = [a, k, d]
    nY = [1]; num_y = [1]
    for pY, e in zip(facs, exps):
        if e > 0:
            nY = poly_mul(nY, poly_pow(pY, e))
            py = poly_Y_to_y(pY)
            num_y = poly_mul(num_y, poly_pow(py, e, deg_limit=b), deg_limit=b)
    if len(num_y) < b + 1: num_y += [0]*(b + 1 - len(num_y))
    sign_den = -1 if ((b + 1) % 2 == 1) else 1
    alphas = [Fraction(0)] * (b + 2)
    for r in range(b + 1):
        s = 0
        for j in range(r + 1):
            if num_y[r - j]:
                s += num_y[r - j] * math.comb(b + j, j) * (5 ** (b - j))
        alphas[b + 1 - r] = Fraction(sign_den * s, 5 ** (2*b + 1))
    B = alphas[1] / 2
    A_polar = Fraction(0)
    z1_re, z1_im, z2_re, z2_im, p5, p10 = 1, 0, 1, 0, 1, 1
    for m in range(2, b + 2):
        z1_re, z1_im = 2*z1_re - z1_im, z1_re + 2*z1_im
        z2_re, z2_im = -3*z2_re - z2_im, z2_re - 3*z2_im
        p5 *= 5; p10 *= 10
        sgn = -1 if (m % 2 == 1) else 1
        A_polar += alphas[m] * Fraction(2, m - 1) * (Fraction(z1_im, p5) + sgn * Fraction(z2_im, p10))

    deg_num_Y = len(nY) - 1; deg_den_Y = b + 1
    A_poly = Fraction(0)
    if deg_num_Y >= deg_den_Y:
        dY = poly_pow([-6, 1], b + 1)
        rem = list(nY); q_deg = deg_num_Y - deg_den_Y; quot = [0]*(q_deg + 1)
        for i in range(q_deg, -1, -1):
            coeff = rem[i + deg_den_Y]; quot[i] = coeff
            if coeff:
                for j in range(deg_den_Y + 1): rem[i + j] -= coeff * dY[j]
        poly_w = [0]*(q_deg + 1); wm1_pow = [1]; pow4 = 4**q_deg
        for j in range(q_deg + 1):
            if quot[j]:
                mult = quot[j] * pow4
                for r, c_r in enumerate(wm1_pow): poly_w[r] += mult * c_r
            pow4 //= 4
            if j < q_deg: wm1_pow = poly_mul(wm1_pow, [-1, 1])
        scale4 = 4**q_deg; u_re, u_im = -1, 2
        for r in range(q_deg + 1):
            if poly_w[r]: A_poly += Fraction(poly_w[r] * u_im, scale4 * (2*r + 1))
            u_re, u_im = -3*u_re + 4*u_im, -4*u_re - 3*u_im
    return A_polar + A_poly, B

# Audit TOP 3 distinct irreducible winners (plus ZZ reference!) for n = 1..8 at small scale (a=3n, k=1n, d=1n, b=6n)!
audit_list = [
    ("ZZ baseline (d=0)", [1], 4, 2, 0, 6),
    ("Winner 1: 7Y+8", [8, 7], 3, 2, 1, 6),
    ("Winner 2: 13Y^2+24Y+13", [13, 24, 13], 3, 1, 1, 6),
    ("Winner 3: 5Y^2+7Y+3", [3, 7, 5], 3, 2, 1, 6),
]
for name, pYQ, a1, k1, d1, b1 in audit_list:
    degQ = len(pYQ) - 1 if d1 > 0 else 0
    M5, L2, q6 = poly_M5_L2(pYQ) if d1 > 0 else (0, 0.0, 1)
    c1_int = 2 * k1
    print(f"\n  [Audit {name}] (a,k,d;b)=({a1},{k1},{d1};{b1})*n | degQ={degQ}, M5={M5}, L2={L2:.1f}", flush=True)
    tot_cart_hits = 0; tot_cart_fp = 0
    for n in range(1, 9):
        a, k, d, b = a1*n, k1*n, d1*n, b1*n
        A, B = exact_eval_Q(a, k, d, b, pYQ)
        v2m = min(vp_frac(A, 2), vp_frac(B, 2))
        v5m = min(vp_frac(A, 5), vp_frac(B, 5))
        # Audit Cartier predicted saved primes p > max(5, sqrt(M_max)):
        M_max = max(b, 4*a + 2*k + 2*degQ*d - 2*b)
        p_cut = max(7, int(math.isqrt(max(2*b, M_max))) + 1)
        hits_n = 0; fp_n = 0; extra_n = 0
        for p in primes_up_to(M_max):
            if p < p_cut: continue
            w = (n / p) % 1.0
            fa = (a1 * w) % 1.0; fc = (c1_int * w) % 1.0; fd = (d1 * w) % 1.0; fb = (b1 * w) % 1.0
            c_odd = (int(math.floor(c1_int * w)) & 1) == 1
            du = 4.0*fa + fc + 2.0*degQ*fd
            pred_save = (du <= 2.0*fb + 1e-12) if c_odd else (2.0*fb - du >= 1.0 - 1e-12)
            vo = min(vp_frac(A, p), vp_frac(B, p))
            if pred_save:
                hits_n += 1
                if vo < 0: fp_n += 1
            else:
                if vo >= 0 and p <= M_max: extra_n += 1
        tot_cart_hits += hits_n; tot_cart_fp += fp_n
        if n in (1, 2, 4, 6, 8):
            print(
                f"    n={n}: v2_min={v2m:+3d} (pred>={int(math.floor(a + L2*d - 0.5*b)):+3d}), "
                f"v5_min={v5m:+3d} (pred>={min(0, 2*a + 2*k + M5*d - 2*b):+3d}) | "
                f"Cartier hits={hits_n:2d}, FP={fp_n}, extra_saved={extra_n}",
                flush=True,
            )
    print(f"    TOTAL n=1..8 Cartier predictions: {tot_cart_hits} hits, FP = {tot_cart_fp} (0 = 100% SOUND!)", flush=True)

print(f"\nElapsed: {time.perf_counter()-t0:.2f}s", flush=True)
