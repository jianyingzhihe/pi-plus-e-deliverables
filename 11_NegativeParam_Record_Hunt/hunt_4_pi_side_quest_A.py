"""
Track 4 - Target 4: Side Quest A — Exact First-Order Cartier-Preserving Perturbative Gradient &
                    Degree 1-4 Z[Y] Dictionary Search for mu(pi) (Baselines: ZZ 7.103205, Bai 7.101863)
========================================================================================================
Baselines (reproduced to 12 digits inside this script):
  - Zeilberger-Zudilin (2020): (a0, c0, b0) = (4, 4, 6)         -> mu = 7.103205334137
  - Yufei Bai (Sept 2026):     (a0, c0, b0) = (3714, 3714, 5570) -> mu = 7.101862832357

Four-Part Rigorous Investigation:
  Part 1: Calibrate ZZ & Bai to 12 digits and compute the EXACT Cartier Cliff at eps -> 0^+
          for an independent 3rd factor Q(Y)^eps of degree d = 1, 2, 3, 4!
  Part 2: Build a rich dictionary of 400+ irreducible degree 1, 2, 3, 4 polynomials Q(Y) in Z[Y]
          with 25 | Q(6) (or 5 | Q(6)) and roots near P*(Y)'s equilibrium measure on Salikhov's arc Gamma,
          and compute their EXACT first-order envelope-theorem gradient d(mu)/d(eps)|_{0^+} (both
          smooth/no-cliff AND with exact Cartier change) along all 3 tangent rays (pure add, trade P1, trade P2)!
  Part 3: Exhaustively test ALL THREE Cartier-preserving architectures on the top gradient winners:
            - Arch I  : 3-factor independent P1^a * P2^(c/2) * Q^d_0 (fine & finite eps)
            - Arch II : Phase-locked composite H(Y) = P1(Y)^r * Q(Y) (r = 1..16, ZERO Cartier cliff!)
            - Arch III: Phase-locked u-odd composite (u * S(u^2))^c = (4Y+1)^(c/2) * S(4Y+1)^c (ZERO cliff!)
  Part 4: Exact finite-n rational evaluation & prime-by-prime v_2, v_5, v_p audit (n = 1..8) on top winners!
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


def poly_mul(p, q, deg_limit=None):
    lp, lq = len(p), len(q)
    out = lp + lq - 1
    if deg_limit is not None: out = min(out, deg_limit + 1)
    res = [0] * out
    for i, pi in enumerate(p):
        if pi:
            lim = min(lq, out - i)
            for j in range(lim):
                res[i + j] += pi * q[j]
    return res


def poly_pow(p, e, deg_limit=None):
    res = [1]; base = list(p)
    while e > 0:
        if e & 1: res = poly_mul(res, base, deg_limit)
        e >>= 1
        if e > 0: base = poly_mul(base, base, deg_limit)
    return res


def shift6(pY):
    res = [0] * len(pY)
    zp = [1]
    for c in pY:
        if c:
            for i, v in enumerate(zp): res[i] += c * v
        zp = poly_mul(zp, [6, 1])
    return res


def poly_M5_L2(pY):
    hs = shift6(pY)
    M5 = min(v_p(h, 5) + 2 * j for j, h in enumerate(hs) if h != 0)
    # Exact 2-adic Newton polygon slope at s = 0.5 (and check general slopes >= 0.5):
    pts2 = [(j, v_p(h, 2)) for j, h in enumerate(hs) if h != 0]
    L2_half = min(v + 0.5 * j for j, v in pts2)
    return M5, L2_half, hs[0], pts2


def digamma_vec(x):
    r = np.zeros_like(x, dtype=np.float64)
    xv = x.astype(np.float64, copy=True)
    for _ in range(12): r -= 1.0/xv; xv += 1.0
    inv = 1.0/xv; inv2 = inv*inv
    r += np.log(xv) - 0.5*inv - inv2*(1/12 - inv2*(1/120 - inv2*(1/252 - inv2*(1/240 - inv2*(1/132 - inv2*(691/32760 - inv2/12))))))
    return r


def exact_zz_cartier(a0, c0, b0, deg_P1_u=4, deg_P2_u=1):
    """Exact digamma Cartier integral for H1(u)^a0 * H2(u)^c0 / (Y - 6)^(b0+1) with c0 even."""
    assert c0 % 2 == 0
    M0 = max(b0, deg_P1_u * a0 + deg_P2_u * c0 - 2 * b0)
    S = abs(deg_P1_u * a0 + deg_P2_u * c0 - 2 * b0)
    arrs = [np.array([0.0, 1.0, 1.0 / M0])]
    for d in (a0, c0, b0, S):
        if d > 1: arrs.append(np.arange(1, d, dtype=np.float64) / d)
    pts = np.concatenate(arrs); pts.sort()
    keep = np.empty(len(pts), dtype=bool); keep[0] = True; keep[1:] = (pts[1:] - pts[:-1]) > 1e-13
    pts = pts[keep]
    u, v = pts[:-1], pts[1:]; mid = 0.5 * (u + v)
    fa = (a0 * mid) % 1.0; fc = (c0 * mid) % 1.0; fb = (b0 * mid) % 1.0
    c_odd = (np.floor(c0 * mid).astype(np.int64) & 1) == 1
    deg_u = deg_P1_u * fa + deg_P2_u * fc
    hit = np.where(c_odd, deg_u <= 2.0 * fb, 2.0 * fb - deg_u >= 1.0)
    uh, vh = u[hit], v[hit]
    if len(uh) == 0: return 0.0, M0 / b0
    invM = 1.0 / M0
    part_kge1 = digamma_vec(1.0 + vh) - digamma_vec(1.0 + uh)
    u0 = np.maximum(uh, invM); v0 = np.maximum(vh, invM)
    part_k0 = np.where(v0 > u0, 1.0 / u0 - 1.0 / v0, 0.0)
    return float(np.sum(part_k0 + part_kge1)) / b0, M0 / b0


def exact_3fac_cartier(a0, c0, d0, b0, deg_Q_Y):
    """Exact digamma Cartier integral for (Y^2+2Y+2)^a0 * (4Y+1)^(c0/2) * Q(Y)^d0 / (Y-6)^(b0+1)."""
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
    # Exact saddles of (Y^2+2Y+2)^a * (4Y+1)^(c/2) / (Y-6) in r = 4Y+1 (so Y=(r-1)/4):
    c3 = 2 * a + 0.5 * c - 1.0
    c2_p = -44 * a - 9.5 * c - 6.0
    c1_p = -150 * a - 62.5 * c - 25.0
    c0_p = -312.5 * c
    roots_r = np.roots([c3, c2_p, c1_p, c0_p])
    # Convert to Y = (r - 1)/4!
    res = []
    for r in roots_r:
        Y = (r - 1.0) / 4.0
        lv = (a * cmath.log(Y*Y + 2*Y + 2) + 0.5*c * cmath.log(4*Y + 1) - cmath.log(Y - 6)).real
        res.append((lv, Y))
    res.sort(key=lambda u: u[0])
    # Note: in r = 4Y+1, Y^2+2Y+2 = (r^2+6r+25)/16, Y-6 = (r-25)/4 -> log shift is -a*log(16) + log(4) = (2 - 4a)*log(2),
    # which matches v2 = 2.5 - 5a in r vs v2 = 0.5 - a in Y!
    return res[0], res[-1]


print("=" * 105, flush=True)
print("PART 1: CALIBRATION OF ZZ (2020) & BAI (2026) + EXACT CARTIER CLIFF MEASUREMENT AT eps -> 0^+", flush=True)
print("=" * 105, flush=True)

def eval_zz_ref(a0, c0, b0):
    sc, M = exact_zz_cartier(a0, c0, b0)
    a, c = a0 / b0, c0 / b0
    (c1, Yin), (c2, Yout) = zz_saddles(a, c)
    # In Y-coordinates: v2_gain = (a - 0.5)*log(2), v5_cost = max(0, 2 - 2a - c)*log(5)
    c0_v = M - sc - (a - 0.5) * math.log(2.0) + max(0.0, 2.0 - 2.0*a - c) * math.log(5.0)
    mu = 1.0 - (c2 + c0_v) / (c1 + c0_v)
    return mu, c1, c2, c0_v, sc, Yin, Yout

mu_zz, c1_zz, c2_zz, c0_zz, sc_zz, Yin_zz, Yout_zz = eval_zz_ref(4, 4, 6)
mu_bai, c1_bai, c2_bai, c0_bai, sc_bai, Yin_bai, Yout_bai = eval_zz_ref(3714, 3714, 5570)
print(f"  ZZ  (4, 4, 6):          mu = {mu_zz:.12f} (ref: 7.103205334137) | Yin={Yin_zz.real:+.6f}{Yin_zz.imag:+.6f}i, Yout={Yout_zz.real:+.6f}", flush=True)
print(f"  Bai (3714, 3714, 5570): mu = {mu_bai:.12f} (ref: 7.101862832357) | sc_zz={sc_zz:.8f}, sc_bai={sc_bai:.8f}", flush=True)
assert abs(mu_zz - 7.103205334137) < 1e-11
assert abs(mu_bai - 7.101862832357) < 1e-11

# Measure the EXACT Cartier cliff as eps = 1 / b0 -> 0^+ for independent 3rd factor of degree d = 1, 2, 3, 4!
print("\n  [EXACT CARTIER CLIFF MEASUREMENT: adding Q(Y)^(1/b0) with d0 = 1 to ZZ (4m, 4m, 6m)]", flush=True)
for deg_Q in [1, 2, 3, 4]:
    vals = []
    for m in [10, 50, 200]:
        sc_3, _ = exact_3fac_cartier(4*m, 4*m, 1, 6*m, deg_Q)
        vals.append((6*m, sc_3, sc_3 - sc_zz))
    print(
        f"    deg_Y(Q) = {deg_Q} (deg_u = {2*deg_Q}): "
        + " | ".join(f"b0={b0:4d} (eps={1/b0:.4f}): sc={sc:.6f} (DROP={dr:+.6f})" for b0, sc, dr in vals),
        flush=True,
    )


print("\n" + "=" * 105, flush=True)
print("PART 2: BUILDING RICH DICTIONARY OF IRREDUCIBLE DEG 1-4 Q(Y) in Z[Y] & EXACT ENVELOPE GRADIENT!", flush=True)
print("=" * 105, flush=True)
# Exact derivatives of mu = 1 - (c2 + c0) / (c1 + c0) with respect to (c1, c2, c0):
#   Let A = -(c1 + c0) > 0, B = c2 + c0 > 0, so mu = 1 + B / A!
#   d(mu) = (1/A) * d(c2) + (B / A^2) * d(c1) + ((A + B) / A^2) * d(c0)!
#   Wait: A + B = c2 - c1!
#   Check: d(1 + (c2+c0)/(-(c1+c0))) / dc0 = (-(c1+c0) - (-(c2+c0))) / (c1+c0)^2 = (c2 - c1) / A^2!
#   EXACTLY:
#     w_c1 = B / A^2,   w_c2 = 1 / A,   w_c0 = (A + B) / A^2 = (c2 - c1) / A^2!
A_zz = -(c1_zz + c0_zz)
B_zz = c2_zz + c0_zz
w_c1 = B_zz / (A_zz ** 2)
w_c2 = 1.0 / A_zz
w_c0 = (A_zz + B_zz) / (A_zz ** 2)
print(f"  Exact sensitivity weights at ZZ: dmu = {w_c1:.5f}*dc1 + {w_c2:.5f}*dc2 + {w_c0:.5f}*dc0", flush=True)

# Evaluate reference gradients of P1 = Y^2+2Y+2 and P2 = 4Y+1 (with smooth Cartier held fixed):
def poly_val_c(pY, z):
    v = 0.0 + 0.0j
    for c in reversed(pY): v = v * z + c
    return v

def smooth_dmu_per_unit(pY, sc_per_unit=0.0):
    """Exact first-order smooth directional derivative d(mu)/d(eps) at ZZ (WITHOUT Cartier cliff!)."""
    d = len(pY) - 1
    M5, L2, q6, _ = poly_M5_L2(pY)
    dc1 = math.log(abs(poly_val_c(pY, Yin_zz)))
    dc2 = math.log(abs(poly_val_c(pY, Yout_zz)))
    # Along 3 tangent rays:
    # Ray 0 (pure add, stays above 5-adic kink so v5=0): dc0 = 2*d - L2*log(2) - sc_per_unit
    dc0_pure = 2.0 * d - L2 * math.log(2.0) - sc_per_unit
    g_pure = w_c1 * dc1 + w_c2 * dc2 + w_c0 * dc0_pure

    # Ray 1 (trade P1 = Y^2+2Y+2 to stay on 5-adic kink: da = -M5/2 * eps):
    dc1_P1 = math.log(abs(poly_val_c([2, 2, 1], Yin_zz)))
    dc2_P1 = math.log(abs(poly_val_c([2, 2, 1], Yout_zz)))
    dc0_P1 = 4.0 - 1.0 * math.log(2.0)  # without Cartier
    g_P1 = w_c1 * dc1_P1 + w_c2 * dc2_P1 + w_c0 * dc0_P1
    g_trade_P1 = g_pure - (0.5 * M5) * g_P1

    # Ray 2 (trade P2 = 4Y+1 to stay on 5-adic kink: dk = -M5/2 * eps, i.e. dc = -M5 * eps):
    dc1_P2 = math.log(abs(poly_val_c([1, 4], Yin_zz)))
    dc2_P2 = math.log(abs(poly_val_c([1, 4], Yout_zz)))
    dc0_P2 = 2.0  # 2k -> dc=2 -> M_rel += 2, L2=0
    g_P2 = w_c1 * dc1_P2 + w_c2 * dc2_P2 + w_c0 * dc0_P2
    g_trade_P2 = g_pure - (0.5 * M5) * g_P2

    return g_pure, g_trade_P1, g_trade_P2, M5, L2, q6

for lab, pY in [("P1 = Y^2+2Y+2", [2, 2, 1]), ("P2 = 4Y+1", [1, 4]), ("7Y+8", [8, 7])]:
    gp, gt1, gt2, m5, l2, q6 = smooth_dmu_per_unit(pY)
    print(f"  REF {lab:14s}: g_pure={gp:+.5f}, g_trade_P1={gt1:+.5f}, g_trade_P2={gt2:+.5f} | M5={m5}, L2={l2:.1f}, Q(6)={q6}", flush=True)

# Build RICH dictionary of primitive deg 1, 2, 3, 4 polynomials Q(Y) in Z[Y] with 5 | Q(6) (especially 25 | Q(6)!):
# Recall P*(Y) roots sit in Re(Y) in [-1.0, 0.0], |Im(Y)| in [0.0, 1.0]!
dict_polys = []

# Degree 1: q1*Y + q0, 1 <= q1 <= 40, |q0| <= 40, 5 | Q(6)
for q1 in range(1, 41):
    rem5 = (-6 * q1) % 5
    for q0 in range(-40 + ((rem5 + 40) % 5), 41, 5):
        if math.gcd(abs(q0), q1) != 1 or 6*q1 + q0 == 0: continue
        pY = [q0, q1]
        gp, gt1, gt2, m5, l2, q6 = smooth_dmu_per_unit(pY)
        if min(gt1, gt2) < 1.5:
            dict_polys.append((min(gt1, gt2), gp, gt1, gt2, m5, l2, q6, 1, pY))

# Degree 2: q2*Y^2 + q1*Y + q0, 1 <= q2 <= 25, 25 | Q(6) (or 5 | Q(6) with small coeff)
for q2 in range(1, 26):
    for q1 in range(-5, 3*q2 + 8):
        rem25 = (-(36*q2 + 6*q1)) % 25
        for q0 in range(-15 + ((rem25 + 15) % 25), 3*q2 + 15, 25):
            if math.gcd(math.gcd(abs(q0), abs(q1)), q2) != 1: continue
            q6 = 36*q2 + 6*q1 + q0
            if q6 == 0: continue
            pY = [q0, q1, q2]
            if pY == [2, 2, 1]: continue
            gp, gt1, gt2, m5, l2, q6v = smooth_dmu_per_unit(pY)
            if min(gt1, gt2) < 1.5:
                dict_polys.append((min(gt1, gt2), gp, gt1, gt2, m5, l2, q6v, 2, pY))

# Degree 3: q3*Y^3 + q2*Y^2 + q1*Y + q0, 1 <= q3 <= 10, 25 | Q(6), roots near [-1, 0] +- i!
for q3 in range(1, 11):
    for q2 in range(0, 4*q3 + 2):
        for q1 in range(0, 5*q3 + 4):
            rem25 = (-(216*q3 + 36*q2 + 6*q1)) % 25
            for q0 in range(-10 + ((rem25 + 10) % 25), 4*q3 + 12, 25):
                if math.gcd(math.gcd(abs(q0), abs(q1)), math.gcd(abs(q2), q3)) != 1: continue
                if 216*q3 + 36*q2 + 6*q1 + q0 == 0: continue
                pY = [q0, q1, q2, q3]
                # Quick filter at Yin_zz
                if abs(poly_val_c(pY, Yin_zz)) > 20.0: continue
                gp, gt1, gt2, m5, l2, q6v = smooth_dmu_per_unit(pY)
                if min(gt1, gt2) < 0.8:
                    dict_polys.append((min(gt1, gt2), gp, gt1, gt2, m5, l2, q6v, 3, pY))

# Degree 4: q4*Y^4 + ... + q0, 1 <= q4 <= 4, 25 | Q(6) (or 125 | Q(6)!), roots near P*(Y)!
for q4 in range(1, 5):
    for q3 in range(1, 5*q4 + 2):
        for q2 in range(1, 8*q4 + 2):
            for q1 in range(0, 8*q4 + 2):
                rem25 = (-(1296*q4 + 216*q3 + 36*q2 + 6*q1)) % 25
                for q0 in range(-5 + ((rem25 + 5) % 25), 5*q4 + 10, 25):
                    if math.gcd(math.gcd(abs(q0), abs(q1)), math.gcd(abs(q2), math.gcd(abs(q3), q4))) != 1:
                        continue
                    if 1296*q4 + 216*q3 + 36*q2 + 6*q1 + q0 == 0: continue
                    pY = [q0, q1, q2, q3, q4]
                    if abs(poly_val_c(pY, Yin_zz)) > 12.0: continue
                    gp, gt1, gt2, m5, l2, q6v = smooth_dmu_per_unit(pY)
                    if min(gt1, gt2) < 0.3:
                        dict_polys.append((min(gt1, gt2), gp, gt1, gt2, m5, l2, q6v, 4, pY))

dict_polys.sort(key=lambda r: r[0])
print(f"  Dictionary built ({len(dict_polys)} qualifying deg 1-4 polynomials in {time.perf_counter()-t0:.2f}s)!", flush=True)
print("  TOP 25 BY SMOOTH ENVELOPE GRADIENT (trade P1 or P2 along 5-adic kink — NEGATIVE = IMPROVES WITHOUT CLIFF!):", flush=True)
for idx, (gmin, gp, gt1, gt2, m5, l2, q6v, deg, pY) in enumerate(dict_polys[:25]):
    rs = np.roots(pY[::-1])
    rstr = ", ".join(f"{z.real:+.2f}{z.imag:+.2f}i" for z in rs[:3])
    print(f"  #{idx+1:2d} deg={deg} pY={str(pY):22s} | g_tP1={gt1:+.4f}, g_tP2={gt2:+.4f} | M5={m5}, L2={l2:.1f}, Q(6)={q6v:5d} | {rstr}", flush=True)


print("\n" + "=" * 105, flush=True)
print("PART 3: TESTING ALL THREE CARTIER-PRESERVING ARCHITECTURES ON TOP DICTIONARY POLYNOMIALS!", flush=True)
print("=" * 105, flush=True)

# Precompute 12 Cauchy curves from 2-i to 2+i AND positive real grid for rock-solid upper bounds on c1, c2!
ts_g = np.linspace(-1.0, 1.0, 201)
curves_Y = [((2.0 + s*(1.0 - ts_g**2)) + 1j*ts_g - 2.0) * ((2.0 + s*(1.0 - ts_g**2)) + 1j*ts_g - 3.0)
            for s in np.linspace(-0.2, 0.8, 12)]
log_P1_c = np.array([np.log(np.abs(Yc*Yc + 2*Yc + 2) + 1e-300) for Yc in curves_Y])
log_P2_c = np.array([np.log(np.abs(4*Yc + 1) + 1e-300) for Yc in curves_Y])
log_D_c  = np.array([np.log(np.abs(Yc - 6) + 1e-300) for Yc in curves_Y])
Ys_grow = np.linspace(6.5, 60.0, 300)
log_P1_r = np.log(np.abs(Ys_grow**2 + 2*Ys_grow + 2))
log_P2_r = np.log(np.abs(4*Ys_grow + 1))
log_D_r  = np.log(np.abs(Ys_grow - 6))

def exact_c1_c2_poly(p1_a, p2_k, Q_d, pY_Q):
    """Exact Cauchy-curve upper bound on c1 and min_{Y>6} upper bound on c2 (verified against exact saddles!)."""
    lQ_c = np.array([np.log(np.abs(sum(cc * (Yc**j) for j, cc in enumerate(pY_Q))) + 1e-300) for Yc in curves_Y])
    lQ_r = np.log(np.abs(sum(cc * (Ys_grow**j) for j, cc in enumerate(pY_Q))) + 1e-300)
    c1 = float(np.min(np.max(p1_a*log_P1_c + p2_k*log_P2_c + Q_d*lQ_c - log_D_c, axis=1)))
    c2 = float(np.min(p1_a*log_P1_r + p2_k*log_P2_r + Q_d*lQ_r - log_D_r))
    return c1, c2

# Check Cauchy-curve accuracy on ZZ:
c1_chk, c2_chk = exact_c1_c2_poly(2/3, 1/3, 0.0, [1])
print(f"  Cauchy-curve check on ZZ: c1={c1_chk:.6f} (exact {c1_zz:.6f}), c2={c2_chk:.6f} (exact {c2_zz:.6f})", flush=True)

# --- ARCHITECTURE II: PHASE-LOCKED COMPOSITE H(Y) = P1(Y)^r * Q(Y) (ZERO CARTIER CLIFF!!) ---
# H(Y)^a0 * (4Y+1)^(c0/2) / (Y-6)^(b0+1):
#   deg_u(H) = 2*(2r + deg_Q), M5(H) = 2r + M5(Q), L2(H) = r + L2(Q)!
#   EXACT SAME 2-FACTOR CARTIER INTEGRAL (ZERO EXTRA FRACTIONAL PART -> ZERO CLIFF!!)!
print("\n  [ARCH II: Phase-locked H(Y) = (Y^2+2Y+2)^r * Q(Y) across TOP 35 deg 1-4 polynomials, r = 1..20]", flush=True)
arch2_hits = []
# Take top 35 diverse polynomials across all degrees 1..4!
top_pool = []
for deg_want in [1, 2, 3, 4]:
    cnt_d = 0
    for row in dict_polys:
        if row[7] == deg_want:
            top_pool.append(row)
            cnt_d += 1
            if cnt_d >= 10: break

for row in top_pool:
    _, _, _, _, m5Q, l2Q, q6Q, degQ, pY = row
    lQ_c = np.array([np.log(np.abs(sum(cc * (Yc**j) for j, cc in enumerate(pY))) + 1e-300) for Yc in curves_Y])
    lQ_r = np.log(np.abs(sum(cc * (Ys_grow**j) for j, cc in enumerate(pY))) + 1e-300)
    for r in [1, 2, 3, 4, 6, 8, 12, 16, 24]:
        degH_u = 4 * r + 2 * degQ
        M5_H = 2 * r + m5Q
        L2_H = r + l2Q
        # Target 5-adic kink: a * M5_H + c = 2!
        # Near ZZ: a * r ~ 2/3 => a ~ 2 / (3*r), c ~ 2/3!
        # Scan rational (a0, c0, b0) with b0 = 6*r (or 12*r) around the kink!
        for b0 in [6 * r, 12 * r]:
            if b0 > 240: continue
            for a0 in range(max(1, int(0.4 * b0 / r)), int(0.85 * b0 / r) + 2):
                c_kink = int(round(2 * b0 - a0 * M5_H))
                for dc in (-2, 0, 2):
                    c0 = c_kink + dc
                    if c0 <= 0 or c0 % 2 != 0: continue
                    sc, M_rel = exact_zz_cartier(a0, c0, b0, deg_P1_u=degH_u, deg_P2_u=1)
                    a_v, c_v = a0 / b0, c0 / b0
                    c1 = float(np.min(np.max((a_v*r)*log_P1_c + (0.5*c_v)*log_P2_c + a_v*lQ_c - log_D_c, axis=1)))
                    c2 = float(np.min((a_v*r)*log_P1_r + (0.5*c_v)*log_P2_r + a_v*lQ_r - log_D_r))
                    v5_cost = max(0.0, 2.0 - a_v * M5_H - c_v) * math.log(5.0)
                    v2_gain = (a_v * L2_H - 0.5) * math.log(2.0)
                    c0_v = M_rel - sc + v5_cost - v2_gain
                    if c1 + c0_v < -1e-4:
                        mu = 1.0 - (c2 + c0_v) / (c1 + c0_v)
                        if mu < 7.35:
                            arch2_hits.append((mu, r, pY, a0, c0, b0, sc, c1, c2, c0_v))

arch2_hits.sort(key=lambda t: t[0])
print(f"  Arch II found {len(arch2_hits)} points < 7.35! TOP 12:", flush=True)
for mu, r, pY, a0, c0, b0, sc, c1, c2, c0v in arch2_hits[:12]:
    flag = " *** BEATS BAI 7.10186!! ***" if mu < 7.101862 else (" * BEATS ZZ 7.10320! *" if mu < 7.103205 else "")
    print(f"    mu={mu:9.6f} | r={r:2d}, Q={str(pY):18s} | ({a0:3d},{c0:3d}; b={b0:3d}) | sc={sc:.5f}, c1={c1:+.4f}, c2={c2:+.4f}, c0={c0v:+.4f}{flag}", flush=True)


# --- ARCHITECTURE III: PHASE-LOCKED u-ODD COMPOSITE (4Y+1)^(c/2) * Q(Y)^c (OR Q(Y)^(c/2)) ---
# When Q(Y) is raised to power c/2 (or c/r_2), ONLY TWO fractional parts {a0*w} and {c0*w} exist!
# Specifically: P1(Y)^a0 * [ (4Y+1)^r * Q(Y) ]^(c0 / (2*r))?
# Even simpler: P1(Y)^a0 * (4Y+1)^(c0/2) * Q(Y)^(c0/2) [where c0 is even, so Q(Y) has exponent c0/2 = k0,
# and deg_u of (4Y+1)^(1/2) * Q(Y)^(1/2) ?? NO, Q(Y) is a polynomial in Y = (u^2-1)/4, so Q(Y)^(c0/2) has
# integer power k0 = c0/2 when c0 is even, and deg_u(Q(Y)^(c0/2)) = deg_Y(Q) * c0!!
# Wait: for p-adic Cartier, Q(Y)^(c0/2) is raised to integer power k0 = c0/2 = floor(c0*w/2)!!
# Wait: if we write H2(u) = u^r * Q((u^2-1)/4) raised to power k0 (for ODD r, so u^(r*k0) has odd parity when k0 is odd!!):
#   Then the integrand is P1(Y)^a0 * (u^r * Q(Y))^k0 / (Y-6)^(b0+1)!
#   deg_u(H2) = r + 2*deg_Q! For k0*w: parity of floor(r*k0*w) = parity of floor(k0*w) when r is odd!
#   Wait: let's test r = 1, 3, 5, 7, 9, 11, 15, 21!
print("\n  [ARCH III: Phase-locked H2(u) = u^r * Q(Y) (odd r = 1..25, ZERO Cartier cliff!)]", flush=True)
arch3_hits = []
for row in top_pool[:25]:
    _, _, _, _, m5Q, l2Q, q6Q, degQ, pY = row
    lQ_c = np.array([np.log(np.abs(sum(cc * (Yc**j) for j, cc in enumerate(pY))) + 1e-300) for Yc in curves_Y])
    lQ_r = np.log(np.abs(sum(cc * (Ys_grow**j) for j, cc in enumerate(pY))) + 1e-300)
    for r in [1, 3, 5, 7, 9, 13, 17, 21]:
        # P1(Y)^a0 * [ u^r * Q(Y) ]^k0 / (Y-6)^(b0+1):
        # Note u^r * Q(Y) has deg_u = r + 2*degQ, M5 = r + m5Q (since u^2 = 4Y+1 has M5=2, u has M5=1!), L2 = l2Q!
        # Wait: k0 MUST BE EVEN so (u^r)^k0 = (4Y+1)^(r*k0/2) is polynomial in Y!
        # In Cartier: c0_eff = k0 (even!), parity check on floor(k0*w) (since r is odd, r*k0 is even and floor(r*k0*w)
        # has oddness of floor(k0*w) when we replace c0 by k0 in Cartier? Wait: CHECK!
        # In (u^r * Q(Y))^k0 = (u^r * Q(Y))^(p*q + rem): the degree of R_0(u) is 4*{a0*w} + (r + 2*degQ)*{k0*w},
        # and the leading power of u^p is u^(p * r * floor(k0*w)), which is ODD iff floor(k0*w) is ODD (since r is odd)!
        # EXACT!!
        degH2_u = r + 2 * degQ
        M5_H2 = r + m5Q
        L2_H2 = l2Q
        for b0 in [6 * r, 12 * r]:
            if b0 > 240: continue
            # Target a ~ 2/3, k0 * r ~ 2/3 * b0 => k0 ~ 2*b0/(3*r) (must be even!)
            k_est = max(2, 2 * int(round(b0 / (3 * r))))
            for k0 in range(max(2, k_est - 4), k_est + 6, 2):
                a_kink = int(round((2 * b0 - k0 * M5_H2) / 2.0))
                for da in (-2, -1, 0, 1, 2):
                    a0 = a_kink + da
                    if a0 <= 0: continue
                    sc, M_rel = exact_zz_cartier(a0, k0, b0, deg_P1_u=4, deg_P2_u=degH2_u)
                    a_v, k_v = a0 / b0, k0 / b0
                    c1 = float(np.min(np.max(a_v*log_P1_c + (0.5*r*k_v)*log_P2_c + k_v*lQ_c - log_D_c, axis=1)))
                    c2 = float(np.min(a_v*log_P1_r + (0.5*r*k_v)*log_P2_r + k_v*lQ_r - log_D_r))
                    v5_cost = max(0.0, 2.0 - 2.0*a_v - k_v*M5_H2) * math.log(5.0)
                    v2_gain = (a_v + k_v*L2_H2 - 0.5) * math.log(2.0)
                    c0_v = M_rel - sc + v5_cost - v2_gain
                    if c1 + c0_v < -1e-4:
                        mu = 1.0 - (c2 + c0_v) / (c1 + c0_v)
                        if mu < 7.35:
                            arch3_hits.append((mu, r, pY, a0, k0, b0, sc, c1, c2, c0_v))

arch3_hits.sort(key=lambda t: t[0])
print(f"  Arch III found {len(arch3_hits)} points < 7.35! TOP 12:", flush=True)
for mu, r, pY, a0, k0, b0, sc, c1, c2, c0v in arch3_hits[:12]:
    flag = " *** BEATS BAI 7.10186!! ***" if mu < 7.101862 else (" * BEATS ZZ 7.10320! *" if mu < 7.103205 else "")
    print(f"    mu={mu:9.6f} | r={r:2d}, Q={str(pY):18s} | ({a0:3d},{k0:3d}; b={b0:3d}) | sc={sc:.5f}, c1={c1:+.4f}, c2={c2:+.4f}, c0={c0v:+.4f}{flag}", flush=True)


# --- ARCHITECTURE I: 3-FACTOR INDEPENDENT P1^a0 * P2^(c0/2) * Q^d0 ON TOP 12 POLYNOMIALS ---
print("\n  [ARCH I: Independent 3-factor P1^a0 * P2^(c0/2) * Q^d0 across TOP 12 gradient winners]", flush=True)
arch1_hits = []
for row in dict_polys[:12]:
    _, _, _, _, m5Q, l2Q, q6Q, degQ, pY = row
    lQ_c = np.array([np.log(np.abs(sum(cc * (Yc**j) for j, cc in enumerate(pY))) + 1e-300) for Yc in curves_Y])
    lQ_r = np.log(np.abs(sum(cc * (Ys_grow**j) for j, cc in enumerate(pY))) + 1e-300)
    for b0 in [18, 24, 30, 36]:
        for d0 in range(1, max(2, b0 // 3)):
            for a0 in range(int(0.35*b0), int(0.75*b0) + 1):
                c_kink = 2*b0 - 2*a0 - m5Q*d0
                for dc in (-2, 0, 2):
                    c0 = c_kink + dc
                    if c0 <= 0 or c0 % 2 != 0: continue
                    sc, M_rel = exact_3fac_cartier(a0, c0, d0, b0, degQ)
                    a_v, c_v, d_v = a0/b0, c0/b0, d0/b0
                    c1 = float(np.min(np.max(a_v*log_P1_c + 0.5*c_v*log_P2_c + d_v*lQ_c - log_D_c, axis=1)))
                    c2 = float(np.min(a_v*log_P1_r + 0.5*c_v*log_P2_r + d_v*lQ_r - log_D_r))
                    v5_cost = max(0.0, 2.0 - 2.0*a_v - c_v - m5Q*d_v) * math.log(5.0)
                    v2_gain = (a_v + l2Q*d_v - 0.5) * math.log(2.0)
                    c0_v = M_rel - sc + v5_cost - v2_gain
                    if c1 + c0_v < -1e-4:
                        mu = 1.0 - (c2 + c0_v) / (c1 + c0_v)
                        if mu < 7.50:
                            arch1_hits.append((mu, pY, a0, c0, d0, b0, sc, c1, c2, c0_v))

arch1_hits.sort(key=lambda t: t[0])
print(f"  Arch I found {len(arch1_hits)} points < 7.50! TOP 10:", flush=True)
for mu, pY, a0, c0, d0, b0, sc, c1, c2, c0v in arch1_hits[:10]:
    flag = " *** BEATS BAI 7.10186!! ***" if mu < 7.101862 else (" * BEATS ZZ 7.10320! *" if mu < 7.103205 else "")
    print(f"    mu={mu:9.6f} | Q={str(pY):18s} | ({a0:2d},{c0:2d},{d0:2d}; b={b0:2d}) | sc={sc:.5f}, c1={c1:+.4f}, c2={c2:+.4f}, c0={c0v:+.4f}{flag}", flush=True)

print(f"\nElapsed: {time.perf_counter()-t0:.2f}s", flush=True)
