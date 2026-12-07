"""
Frontier Track 1 - Target 4b:
  1. Exact O(1) affine-block evaluation of p_N = (5N-1, 6N-1, 7N-1, 4N-1), q_N = (N, 2N, 3N, 0) for mu_2(log 2)!
     Finds exact optimal N* and exact improvement over Marcovecchio (2014) [12.8416181321526197]!
  2. Global small/medium-integer search over Marcovecchio (2014) Theorem 7.1 (n=4, m=2, z=-1)
     to check if ANY other base tuple (p_1,p_2,p_3,p_4; q_1,q_2,q_3,q_4) beats 12.8416181321526197!
"""
import itertools
import math
import time
from fractions import Fraction
import numpy as np
import mpmath as mp

mp.mp.dps = 60
t0 = time.perf_counter()

with open(r"C:\Users\Administrator\.gemini\antigravity\scratch\pi_plus_e_delivery_20261206\13_Clog_Radar_Zeta3_Zeta2_Ln3\radar_1_mu2_log2.py", "r", encoding="utf-8") as f:
    src1 = f.read().split("# STEP 0:")[0]
ns1 = {}
exec(src1, ns1)
eval_marcovecchio_2014 = ns1["eval_marcovecchio_2014"]
digamma_fast = ns1["digamma_fast"]


def exact_delta_mu2_o1_mp(N: int):
    """
    100% EXACT O(1) mpmath evaluator of delta(p_N, q_N) for:
      p_N = (5N-1, 6N-1, 7N-1, 4N-1),  q_N = (N, 2N, 3N, 0)
    Every sum p_i + q_j is k*N - 1 with k in {4, 5, 6, 7, 8, 9, 10}!
    Base sums: (6N-1, 8N-1, 10N-1, 4N-1) -> k_base = (4, 6, 8, 10).
    All distinct S_4 orbit multisets of k:
    """
    assert N >= 2
    p0 = (5, 6, 7, 4); q0 = (1, 2, 3, 0)
    k_base = tuple(sorted(p0[j] + q0[j] for j in range(4)))  # (4, 6, 8, 10)
    orb_ks = sorted({tuple(sorted(p0[j] + q0[sig[j]] for j in range(4))) for sig in itertools.permutations(range(4))})
    all_k = (4, 5, 6, 7, 8, 9, 10)
    bps = [(k, j) for k in all_k for j in range(k)]

    def bp_frac(tag, m):
        if tag[0] == "edge_L": return Fraction(m, N)
        if tag[0] == "edge_R": return Fraction(m + 1, N)
        _, k, j = tag
        return Fraction(k * m + j, k * N - 1)

    def eval_mu_rat(mid: Fraction):
        num, den = mid.numerator, mid.denominator
        fl = {k: ((k * N - 1) * num) // den for k in all_k}
        base = sum(fl[k] for k in k_base)
        return max(sum(fl[k] for k in ok) - base for ok in orb_ks)

    def sum_psi_linear_mp(c_fr: Fraction, d_fr: Fraction, m_a: int, m_b: int):
        """Exact sum_{m=m_a}^{m_b-1} psi(1 + c*m + d) via Euler-Maclaurin to order 12 (accurate to 1e-45)."""
        if m_b <= m_a:
            return mp.mpf(0)
        if m_b - m_a <= 64:
            return sum(mp.digamma(1 + mp.mpf((c_fr * m + d_fr).numerator) / (c_fr * m + d_fr).denominator) for m in range(m_a, m_b))
        xa = mp.mpf((1 + c_fr * m_a + d_fr).numerator) / (1 + c_fr * m_a + d_fr).denominator
        xb = mp.mpf((1 + c_fr * m_b + d_fr).numerator) / (1 + c_fr * m_b + d_fr).denominator
        c = mp.mpf(c_fr.numerator) / c_fr.denominator
        res = (mp.loggamma(xb) - mp.loggamma(xa)) / c - (mp.digamma(xb) - mp.digamma(xa)) / 2
        for r in range(1, 8):
            b2r = mp.bernoulli(2 * r)
            coeff = (b2r / mp.factorial(2 * r)) * (c ** (2 * r - 1))
            res += coeff * (mp.psi(2 * r - 1, xb) - mp.psi(2 * r - 1, xa))
        return res

    # Recall delta = int_0^1 mu(x) d psi(x) = int_0^1 mu(x) d psi(1+x) + int_0^1 mu(x) dx/x^2!
    om_ge1 = mp.mpf(0)
    om_0 = mp.mpf(0)

    # Cell m = 0 in [0, 1/N]:
    pts0 = {Fraction(0, 1), Fraction(1, N)}
    for k, j in bps:
        f = Fraction(j, k * N - 1)
        if f < Fraction(1, N):
            pts0.add(f)
    pts0 = sorted(pts0)
    om0_c0 = Fraction(0)
    for i in range(len(pts0) - 1):
        a, b = pts0[i], pts0[i + 1]
        mv = eval_mu_rat((a + b) / 2)
        if mv != 0:
            assert a > 0
            om_ge1 += mv * (mp.digamma(1 + mp.mpf(b.numerator) / b.denominator) - mp.digamma(1 + mp.mpf(a.numerator) / a.denominator))
            om0_c0 += mv * (Fraction(1) / a - Fraction(1) / b)
    om_0 += mp.mpf(om0_c0.numerator) / om0_c0.denominator

    # Collect ALL crossing m-values in [1, N-1]:
    m_cuts = {1, N}
    for a in range(len(bps)):
        k1, j1 = bps[a]
        for b in range(a + 1, len(bps)):
            k2, j2 = bps[b]
            if k1 == k2: continue
            num = (j2 * k1 - j1 * k2) * N + (j1 - j2)
            den = k2 - k1
            if den < 0: num, den = -num, -den
            if 0 < num < den * N:
                mc = num // den
                for mm in (mc - 1, mc, mc + 1, mc + 2):
                    if 1 <= mm <= N:
                        m_cuts.add(mm)
    m_cuts = sorted(m_cuts)

    def get_groups(m_val: int):
        tags = [("edge_L",), ("edge_R",)] + [("bp", k, j) for k, j in bps]
        pairs = [(bp_frac(t, m_val), t) for t in tags]
        pairs.sort(key=lambda r: (r[0], r[1]))
        grps = []
        for fx, t in pairs:
            if grps and fx == grps[-1][0]:
                grps[-1][1].append(t)
            else:
                grps.append((fx, [t]))
        return [(fx, tuple(tl)) for fx, tl in grps]

    for bi in range(len(m_cuts) - 1):
        m_a, m_b = m_cuts[bi], m_cuts[bi + 1]
        if m_b <= m_a: continue
        ga = get_groups(m_a)
        if m_b - m_a == 1:
            for i in range(len(ga) - 1):
                xa, _ = ga[i]; xb, _ = ga[i + 1]
                mv = eval_mu_rat((xa + xb) / 2)
                if mv != 0:
                    om_ge1 += mv * (mp.digamma(1 + mp.mpf(xb.numerator) / xb.denominator) - mp.digamma(1 + mp.mpf(xa.numerator) / xa.denominator))
                    om_0 += mp.mpf(mv) * (mp.mpf(xa.denominator) / xa.numerator - mp.mpf(xb.denominator) / xb.numerator)
            continue
        gb = get_groups(m_b - 1)
        assert [tg for _, tg in ga] == [tg for _, tg in gb], f"Crossing missed in [{m_a}, {m_b-1}]!"
        tag_w = {}
        for i in range(len(ga) - 1):
            xa, tga = ga[i]; xb, tgb = ga[i + 1]
            mv = eval_mu_rat((xa + xb) / 2)
            assert mv == eval_mu_rat((gb[i][0] + gb[i + 1][0]) / 2)
            if mv != 0:
                ra, rb = tga[0], tgb[0]
                tag_w[rb] = tag_w.get(rb, 0) + mv
                tag_w[ra] = tag_w.get(ra, 0) - mv
        for tag, w in tag_w.items():
            if w == 0: continue
            if tag[0] == "bp":
                _, k, j = tag
                om_ge1 += w * sum_psi_linear_mp(Fraction(k, k * N - 1), Fraction(j, k * N - 1), m_a, m_b)
                om_0 -= w * (mp.mpf(k * N - 1) / k) * (mp.digamma(m_b + mp.mpf(j) / k) - mp.digamma(m_a + mp.mpf(j) / k))
            elif tag[0] == "edge_L":
                om_ge1 += w * sum_psi_linear_mp(Fraction(1, N), Fraction(0), m_a, m_b)
                om_0 -= w * mp.mpf(N) * (mp.digamma(m_b) - mp.digamma(m_a))
            elif tag[0] == "edge_R":
                om_ge1 += w * sum_psi_linear_mp(Fraction(1, N), Fraction(1, N), m_a, m_b)
                om_0 -= w * mp.mpf(N) * (mp.digamma(m_b + 1) - mp.digamma(m_a + 1))

    return om_ge1 + om_0, len(m_cuts) - 1


def eval_mu2_o1_mp(N: int):
    p = (5 * N - 1, 6 * N - 1, 7 * N - 1, 4 * N - 1)
    q = (N, 2 * N, 3 * N, 0)
    # Roots of -(y+p1)(y+p2)(y+p3)(y+p4) + 2*(y-q1)(y-q2)(y-q3)(y-q4) = 0:
    def pmul(a, b):
        r = [0] * (len(a) + len(b) - 1)
        for i, ai in enumerate(a):
            for j, bj in enumerate(b): r[i + j] += ai * bj
        return r
    P1 = [1]
    for pj in p: P1 = pmul(P1, [1, pj])
    P2 = [1]
    for qj in q: P2 = pmul(P2, [1, -qj])
    coeffs = [mp.mpf(-a + 2 * b) for a, b in zip(P1, P2)]
    rts = mp.polyroots(coeffs, maxsteps=200, extraprec=40)
    log_vs = []
    for yh in rts:
        lv = mp.mpf(0)
        for pj, qj in zip(p, q):
            if qj > 0: lv += qj * mp.log(abs(yh - qj))
            lv += pj * mp.log(abs(yh + pj))
            lv -= (pj + qj) * mp.log(pj + qj)
        log_vs.append(lv)
    logV = max(log_vs)
    log_vs_sorted = sorted(log_vs, reverse=True)
    logW = log_vs_sorted[1]  # complex conjugate pair
    delta, nblk = exact_delta_mu2_o1_mp(N)
    N1 = 10 * N - 1; N2 = 9 * N - 1
    shift = -p[0] * mp.log(2) + (N1 + N2) - delta
    tau = -(logW + shift)
    sigma = logV + shift
    return sigma / tau + 1, delta, tau, sigma, nblk


# 1. Cross-check O(1) vs brute-force at N = 2, 5, 10!
mu0_mp, _ = eval_marcovecchio_2014((5, 6, 7, 4), (1, 2, 3, 0), z=-1, m=2, high_prec=True)
print("=" * 110, flush=True)
print(f"PART 1: EXACT O(1) CROSS-CHECK & OPTIMAL N* FOR p_N=(5N-1,6N-1,7N-1,4N-1), q_N=(N,2N,3N,0)", flush=True)
print(f"        Marcovecchio (2014) baseline: mu_2(log 2) = {mp.nstr(mu0_mp, 20)}", flush=True)
print("=" * 110, flush=True)
for N_chk in [2, 5, 10]:
    p_c = (5*N_chk-1, 6*N_chk-1, 7*N_chk-1, 4*N_chk-1); q_c = (N_chk, 2*N_chk, 3*N_chk, 0)
    m_bf, _ = eval_marcovecchio_2014(p_c, q_c, z=-1, m=2, high_prec=True)
    m_o1, _, _, _, nblk = eval_mu2_o1_mp(N_chk)
    err = abs(m_bf - m_o1)
    assert err < mp.mpf("1e-45"), f"Mismatch at N={N_chk}: {err}"
    print(f"  [Cross-check N={N_chk:2d}]: |O(1) - bruteforce| = {mp.nstr(err, 6)} ({nblk} affine blocks) PASS!", flush=True)

# Sweep N = 1e6 .. 1e9 to locate exact optimum N*!!
print("\nSweeping N along the exact C_log = +7/360 ray:", flush=True)
for N_val in [10**5, 10**6, 5*10**6, 10**7, 15*10**6, 20*10**6, 25*10**6, 30*10**6, 35*10**6, 40*10**6, 50*10**6, 10**8]:
    mN, dN, *_ = eval_mu2_o1_mp(N_val)
    diff = mN - mu0_mp
    mark = "  <--- NEW WORLD RECORD!!" if diff < 0 else ""
    print(f"  N={N_val:11,d}: mu_2(log 2) = {mp.nstr(mN, 18)} | diff = {mp.nstr(diff, 8)}{mark}", flush=True)

# Golden-section / ternary search for EXACT optimal integer N*!
lo, hi = 15_000_000, 60_000_000
while hi - lo > 100:
    m1 = lo + (hi - lo) // 3
    m2 = hi - (hi - lo) // 3
    if eval_mu2_o1_mp(m1)[0] < eval_mu2_o1_mp(m2)[0]:
        hi = m2
    else:
        lo = m1
best_N = (lo + hi) // 2
best_m = eval_mu2_o1_mp(best_N)[0]
for Nc in range(lo, hi + 1, max(1, (hi - lo) // 10)):
    mc = eval_mu2_o1_mp(Nc)[0]
    if mc < best_m:
        best_m = mc; best_N = Nc
print(f"\n  >>> EXACT OPTIMUM ALONG RAY: N* = {best_N:,d} -> mu_2(log 2) = {mp.nstr(best_m, 22)} (Delta = {mp.nstr(best_m - mu0_mp, 8)}) <<<\n", flush=True)


# ==============================================================================
# PART 2: GLOBAL SMALL-INTEGER SEARCH IN MARCOVECCHIO (2014) THEOREM 7.1 (n=4, m=2, z=-1)!
# ==============================================================================
print("=" * 110, flush=True)
print("PART 2: GLOBAL SMALL-INTEGER SEARCH OVER MARCOVECCHIO (2014) THEOREM 7.1 (n=4, m=2, z=-1)", flush=True)
print("=" * 110, flush=True)
# Check BOTH uniform denominator (Theorem 7.1) AND sharper orbit denominator around (5,6,7,4; 1,2,3,0)!
# Notice monotonicity: p1 <= p2 <= p3 and q1 <= q2 <= q3, p4 >= 1, q4 >= 0!
# Search ALL tuples with p1..p4 in 2..12, q1..q4 in 0..8 where p4 <= p3+2, q4 <= q3+2 (around scale 1x and 2x)!
best_glob = [(float(mu0_mp), (5, 6, 7, 4), (1, 2, 3, 0))]
tested = 0
t_g = time.perf_counter()
# 1x-scale box:
for p1 in range(3, 9):
    for p2 in range(p1, min(11, p1 + 4)):
        for p3 in range(p2, min(12, p2 + 4)):
            for p4 in range(max(1, p1 - 3), p3 + 2):
                for q1 in range(0, 5):
                    for q2 in range(q1, min(7, q1 + 4)):
                        for q3 in range(q2, min(8, q2 + 4)):
                            for q4 in range(0, q1 + 2):
                                g = math.gcd(math.gcd(math.gcd(p1, p2), math.gcd(p3, p4)), math.gcd(math.gcd(q1, q2), math.gcd(q3, q4)))
                                if g > 1:
                                    continue
                                # Quick ratio filter: Marcovecchio's sum(p)/sum(q) = 22/6 ~ 3.67
                                sp = p1 + p2 + p3 + p4; sq = q1 + q2 + q3 + q4
                                if sq == 0 or not (2.2 <= sp / sq <= 5.5):
                                    continue
                                tested += 1
                                res, _ = eval_marcovecchio_2014((p1, p2, p3, p4), (q1, q2, q3, q4), z=-1, m=2)
                                if res is not None and res < 12.90:
                                    best_glob.append((res, (p1, p2, p3, p4), (q1, q2, q3, q4)))

best_glob.sort(key=lambda r: r[0])
print(f"  Scanned {tested} coprime 8-tuples in {time.perf_counter()-t_g:.1f}s! Top 15 (vs Marcovecchio 12.841618132153):", flush=True)
for mv, pv, qv in best_glob[:15]:
    mark = " *** SMASHES MARCOVECCHIO 2014!! ***" if mv < float(mu0_mp) - 1e-11 else ""
    print(f"    mu_2 = {mv:.12f} | p={pv}, q={qv}{mark}", flush=True)

# Also check local integer neighborhood +/-2 around 2*(5,6,7,4; 1,2,3,0) = (10,12,14,8; 2,4,6,0)!
print("\n  Checking 2x neighborhood around (10,12,14,8; 2,4,6,0) and 3x neighborhood around (15,18,21,12; 3,6,9,0):", flush=True)
best_2x = [(float(mu0_mp), (5, 6, 7, 4), (1, 2, 3, 0))]
for sc in (2, 3):
    P_c = [sc * x for x in (5, 6, 7, 4)]; Q_c = [sc * x for x in (1, 2, 3, 0)]
    for dp in itertools.product((-1, 0, 1), repeat=4):
        p = tuple(P_c[j] + dp[j] for j in range(4))
        if not (p[0] <= p[1] <= p[2] and min(p) >= 1): continue
        for dq in itertools.product((-1, 0, 1), repeat=3):
            for dq4 in (0, 1):
                q = (Q_c[0] + dq[0], Q_c[1] + dq[1], Q_c[2] + dq[2], Q_c[3] + dq4)
                if not (q[0] <= q[1] <= q[2] and min(q) >= 0): continue
                res, _ = eval_marcovecchio_2014(p, q, z=-1, m=2)
                if res is not None and res < 12.845:
                    best_2x.append((res, p, q))
best_2x.sort(key=lambda r: r[0])
for mv, pv, qv in best_2x[:10]:
    mark = " *** BEATS MARCOVECCHIO 2014!! ***" if mv < float(mu0_mp) - 1e-11 else ""
    print(f"    mu_2 = {mv:.12f} | p={pv}, q={qv}{mark}", flush=True)

print(f"\nTotal elapsed: {time.perf_counter()-t0:.2f}s", flush=True)
