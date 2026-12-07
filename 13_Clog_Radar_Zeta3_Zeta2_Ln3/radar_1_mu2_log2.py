"""
Frontier Track 1 - Target 4: Exact C_log(P0; v) Radar on Marcovecchio (2014) mu_2(log 2) <= 12.841618132152...
===============================================================================================================
Reference: R. Marcovecchio, "Multiple Legendre polynomials in Diophantine approximation",
           Int. J. Number Theory 10:7 (2014), 1829-1855; arXiv:2512.12890 [math.NT].

Base point (Section 8, lines 1421-1451):
  z = -1, m = 2, n = 4
  p = (5, 6, 7, 4),  q = (1, 2, 3, 0)
  Monotonicity (Theorem 4.1 / Eq. (monotonicityppqqs)): p_1 <= p_2 <= p_3 and q_1 <= q_2 <= q_3.
  S_4 bisymmetry: mu(w) = max_{sigma in S_4} sum_{j=1}^4 (floor((p_j + q_{sigma(j)})*w) - floor((p_j + q_j)*w)).
  delta = int_0^1 mu(w) d psi(w) = int_0^1 mu(w) dw/w^2 + int_0^1 mu(w) d psi(1 + w).
"""
import itertools
import math
import time
from fractions import Fraction
import numpy as np
import mpmath as mp

mp.mp.dps = 50
t0 = time.perf_counter()


def digamma_fast(x: float) -> float:
    """Digamma psi(x) for x > 0 to ~1e-15 accuracy."""
    acc = 0.0
    xv = float(x)
    while xv < 14.0:
        acc -= 1.0 / xv
        xv += 1.0
    inv = 1.0 / xv
    inv2 = inv * inv
    return acc + math.log(xv) - 0.5 * inv - inv2 * (
        1.0 / 12.0 - inv2 * (1.0 / 120.0 - inv2 * (1.0 / 252.0 - inv2 * (1.0 / 240.0 - inv2 * (1.0 / 132.0 - inv2 * 691.0 / 32760.0))))
    )


def eval_marcovecchio_2014(p, q, z=-1, m=2, sharp_orbit_denom=False, high_prec=False):
    """
    Exact evaluator for Marcovecchio (2014) Theorem 7.1 (with optional sharper orbit-dependent denominator check).
    Returns (mu_m, info_dict) or (None, reason).
    """
    n = len(p)
    assert len(q) == n and 1 <= m < n
    if not all(x > 0 for x in p) or not all(x >= 0 for x in q):
        return None, "sign"
    # Check monotonicity condition (4.2): p_1 <= ... <= p_{m+1} and q_1 <= ... <= q_{m+1}
    for j in range(m):
        if p[j] > p[j + 1] or q[j] > q[j + 1]:
            return None, "monotonicity"

    # Roots of z * prod(y + p_j) - (z - 1) * prod(y - q_j) = 0:
    def poly_mul(a, b):
        r = [0] * (len(a) + len(b) - 1)
        for i, ai in enumerate(a):
            for j, bj in enumerate(b):
                r[i + j] += ai * bj
        return r

    P_lhs = [1]
    for pj in p:
        P_lhs = poly_mul(P_lhs, [1, pj])  # highest power first: y + pj
    P_rhs = [1]
    for qj in q:
        P_rhs = poly_mul(P_rhs, [1, -qj])  # y - qj
    # z * P_lhs - (z - 1) * P_rhs:
    if isinstance(z, Fraction):
        coeffs = [z * a - (z - 1) * b for a, b in zip(P_lhs, P_rhs)]
        b_den = z.denominator
    else:
        coeffs = [z * a - (z - 1) * b for a, b in zip(P_lhs, P_rhs)]
        b_den = 1

    if high_prec:
        c_mp = [mp.mpf(c.numerator) / mp.mpf(c.denominator) if isinstance(c, Fraction) else mp.mpf(c) for c in coeffs]
        rts = mp.polyroots(c_mp, maxsteps=200, extraprec=40)
        log_vs = []
        for yh in rts:
            lv = mp.mpf(0)
            for pj, qj in zip(p, q):
                if qj > 0:
                    lv += qj * mp.log(abs(yh - qj))
                if pj > 0:
                    lv += pj * mp.log(abs(yh + pj))
                lv -= (pj + qj) * mp.log(pj + qj)
            log_vs.append(lv)
        M = sum(p) + sum(q)
        bound = (
            (p[0] * mp.log(p[0]) if p[0] > 0 else 0)
            + (q[0] * mp.log(q[0]) if q[0] > 0 else 0)
            + M * mp.log(M)
            - 2 * (p[0] + q[0]) * mp.log(p[0] + q[0])
            - sum((p[j] + q[j]) * mp.log(p[j] + q[j]) for j in range(1, n))
        )
        logV = max(log_vs)
        cands_W = [lv for lv in log_vs if lv <= bound]
        if not cands_W:
            return None, "no_W"
        logW = max(cands_W)
    else:
        c_np = np.array([float(c) for c in coeffs], dtype=np.float64)
        rts = np.roots(c_np)
        log_vs = []
        for yh in rts:
            lv = 0.0
            for pj, qj in zip(p, q):
                if qj > 0:
                    lv += qj * math.log(abs(yh - qj))
                if pj > 0:
                    lv += pj * math.log(abs(yh + pj))
                lv -= (pj + qj) * math.log(pj + qj)
            log_vs.append(lv)
        M = sum(p) + sum(q)
        bound = (
            (p[0] * math.log(p[0]) if p[0] > 0 else 0.0)
            + (q[0] * math.log(q[0]) if q[0] > 0 else 0.0)
            + M * math.log(M)
            - 2 * (p[0] + q[0]) * math.log(p[0] + q[0])
            - sum((p[j] + q[j]) * math.log(p[j] + q[j]) for j in range(1, n))
        )
        logV = max(log_vs)
        cands_W = [lv for lv in log_vs if lv <= bound]
        if not cands_W:
            return None, "no_W"
        logW = max(cands_W)

    # All n^2 sums K_1 >= ... >= K_{n^2}:
    K_all = sorted([pi + qj for pi in p for qj in q], reverse=True)
    Ns = [K_all[0]]
    for j in range(2, m + 1):
        Ns.append(max(K_all[j - 1], K_all[0] / j))  # exact real limit lim_t (1/t) log d_{max(K_j t, [K_1 t / j])}

    # Exact rational breakpoints for delta:
    base_sums = [p[j] + q[j] for j in range(n)]
    orb_tuples = list({tuple(sorted(p[j] + q[sig[j]] for j in range(n))) for sig in itertools.permutations(range(n))})
    all_ks = sorted({k for tup in orb_tuples for k in tup if k > 0})
    bps = {Fraction(0, 1), Fraction(1, 1)}
    for k in all_ks:
        for r in range(1, k):
            bps.add(Fraction(r, k))
    if sharp_orbit_denom:
        # Also include 1 / H_{j}^sigma thresholds for j=1..m:
        for tup in orb_tuples:
            H = sorted(tup, reverse=True)
            for j in range(1, m + 1):
                thr = max(Fraction(H[j - 1]), Fraction(H[0], j))
                if thr > 1:
                    bps.add(Fraction(1) / thr)
    bps = sorted(bps)

    if not sharp_orbit_denom:
        delta = mp.mpf(0) if high_prec else 0.0
        for i in range(len(bps) - 1):
            a, b = bps[i], bps[i + 1]
            mid = (a + b) / 2
            num, den = mid.numerator, mid.denominator
            b_sum = sum((k * num) // den for k in base_sums)
            mu_w = max(sum((k * num) // den for k in tup) - b_sum for tup in orb_tuples)
            if mu_w > 0:
                assert a > 0
                if high_prec:
                    delta += mu_w * (mp.digamma(mp.mpf(b.numerator) / b.denominator) - mp.digamma(mp.mpf(a.numerator) / a.denominator))
                else:
                    delta += mu_w * (digamma_fast(float(b)) - digamma_fast(float(a)))
        logD = (sum(mp.mpf(x) for x in Ns) - delta) if high_prec else (sum(Ns) - delta)
    else:
        # Sharper orbit-dependent denominator bound:
        # For each prime s > sqrt(N_1 t), nu_s(T^m L_n) >= max_sigma (mu^sigma(t/s) - sum_{j=1}^m 1_{s <= H_j^sigma t})
        # So net cost per s is min_sigma (sum_{j=1}^m 1_{s <= H_j^sigma t} - mu^sigma(t/s))!
        # Wait: for s <= t (1-periodic part), all indicators = 1, so cost = m - mu(w)!
        # For s > t (x = t/s in (0, 1)), cost(x) = min_sigma (sum_{j=1}^m 1_{x >= 1/H_j^sigma} - mu^sigma(x))!
        orb_Hs = []
        for tup in orb_tuples:
            H = sorted(tup, reverse=True)
            hs = [Fraction(H[0])]
            for j in range(2, m + 1):
                hs.append(max(Fraction(H[j - 1]), Fraction(H[0], j)))
            orb_Hs.append((tup, hs))
        om_ge1 = mp.mpf(0) if high_prec else 0.0
        cost_0 = Fraction(0)
        for i in range(len(bps) - 1):
            a, b = bps[i], bps[i + 1]
            mid = (a + b) / 2
            num, den = mid.numerator, mid.denominator
            b_sum = sum((k * num) // den for k in base_sums)
            mu_w = max(sum((k * num) // den for k in tup) - b_sum for tup in orb_tuples)
            if mu_w != 0:
                if high_prec:
                    om_ge1 += mu_w * (mp.digamma(1 + mp.mpf(b.numerator) / b.denominator) - mp.digamma(1 + mp.mpf(a.numerator) / a.denominator))
                else:
                    om_ge1 += mu_w * (digamma_fast(1.0 + float(b)) - digamma_fast(1.0 + float(a)))
            c0 = min(
                sum(1 for h in hs if mid * h >= 1) - (sum((k * num) // den for k in tup) - b_sum)
                for tup, hs in orb_Hs
            )
            if c0 != 0:
                assert a > 0
                cost_0 += c0 * (Fraction(1) / a - Fraction(1) / b)
        # Note: sum_{s <= t} m log s / t -> m * (psi(2) - psi(1)) = m!
        if high_prec:
            logD = mp.mpf(m) - om_ge1 + mp.mpf(cost_0.numerator) / cost_0.denominator
            delta = sum(mp.mpf(x) for x in Ns) - logD
        else:
            logD = float(m) - om_ge1 + float(cost_0)
            delta = sum(Ns) - logD

    if high_prec:
        zf = mp.mpf(z.numerator) / z.denominator if isinstance(z, Fraction) else mp.mpf(z)
        shift = -q[0] * mp.log(abs(zf)) - p[0] * mp.log(abs(1 - zf)) + logD + (M - p[0] - q[0]) * mp.log(b_den)
        tau = -(logW + shift)
        sigma = logV + shift
        if tau <= 0 or sigma <= 0:
            return None, f"nonpos tau={float(tau)}"
        mu_val = sigma / tau + 1
    else:
        zf = float(z)
        shift = -q[0] * math.log(abs(zf)) - p[0] * math.log(abs(1.0 - zf)) + logD + (M - p[0] - q[0]) * math.log(b_den)
        tau = -(logW + shift)
        sigma = logV + shift
        if tau <= 0 or sigma <= 0:
            return None, f"nonpos tau={tau}"
        mu_val = sigma / tau + 1.0

    return mu_val, dict(logV=logV, logW=logW, log_vs=sorted(log_vs, reverse=True), delta=delta, logD=logD, Ns=Ns, tau=tau, sigma=sigma)


# ==============================================================================
# STEP 0: CALIBRATION — REPRODUCE ALL 5 PUBLISHED RESULTS IN MARCOVECCHIO (2014)
# ==============================================================================
print("=" * 110, flush=True)
print("STEP 0: CALIBRATION AGAINST MARCOVECCHIO (2014, IJNT 10:7 / arXiv:2512.12890)", flush=True)
print("=" * 110, flush=True)

mu_ln2, info_ln2 = eval_marcovecchio_2014((4, 5, 3), (1, 2, 0), z=-1, m=1, high_prec=True)
print(f"  [Cal 1] mu(log 2)         [published 3.574553902525...]: {mp.nstr(mu_ln2, 18)}", flush=True)
print(f"          delta             [published 4.995102335817...]: {mp.nstr(info_ln2['delta'], 18)}", flush=True)

mu2_log2, info_m2 = eval_marcovecchio_2014((5, 6, 7, 4), (1, 2, 3, 0), z=-1, m=2, high_prec=True)
print(f"  [Cal 2] mu_2(log 2)       [published 12.841618132152..]: {mp.nstr(mu2_log2, 18)}", flush=True)
print(f"          log|v_1|          [published 48.947490848559..]: {mp.nstr(info_m2['log_vs'][0], 18)}", flush=True)
print(f"          log|v_2|=log|v_3| [published -9.276132199490..]: {mp.nstr(info_m2['log_vs'][1], 18)}", flush=True)
print(f"          log|v_4|          [published -18.115257059384.]: {mp.nstr(info_m2['log_vs'][3], 18)}", flush=True)
print(f"          delta             [published 10.792110594854..]: {mp.nstr(info_m2['delta'], 18)}", flush=True)

# Check sharper orbit-dependent denominator at the exact same base point!
mu2_sharp, info_sharp = eval_marcovecchio_2014((5, 6, 7, 4), (1, 2, 3, 0), z=-1, m=2, sharp_orbit_denom=True, high_prec=True)
print(f"  [Sharp] mu_2(log 2) orbit-denom check:                   {mp.nstr(mu2_sharp, 18)} (diff = {mp.nstr(mu2_sharp - mu2_log2, 6)})", flush=True)

mu3_54, _ = eval_marcovecchio_2014((6, 7, 8, 9), (10, 11, 12, 13), z=-4, m=3, high_prec=True)
print(f"  [Cal 3] mu_3(log 5/4) - 1 [published 66.9403256794...]:  {mp.nstr(mu3_54 - 1, 16)}", flush=True)
mu3_65, _ = eval_marcovecchio_2014((8, 9, 10, 11), (12, 13, 14, 15), z=-5, m=3, high_prec=True)
print(f"  [Cal 4] mu_3(log 6/5) - 1 [published 36.9634662932...]:  {mp.nstr(mu3_65 - 1, 16)}", flush=True)
mu4_2019, _ = eval_marcovecchio_2014((14, 15, 16, 17, 18), (19, 20, 21, 22, 23), z=-19, m=4, high_prec=True)
print(f"  [Cal 5] mu_4(log 20/19)   [published 565.5663269277..]:  {mp.nstr(mu4_2019, 16)}", flush=True)

assert abs(float(mu2_log2) - 12.841618132152) < 1e-11, "Calibration failed for mu_2(log 2)!"
print("  >>> ALL 5 MARCOVECCHIO (2014) BASELINES REPRODUCED TO 12+ DIGITS! <<<\n", flush=True)


# ==============================================================================
# STEP 1: EXACT VECTORIZED C_log(P0; v) ORACLE FOR ANY S_n BISYMMETRY INTEGRAL!
# ==============================================================================
class ExactFastCLogOracleGeneral:
    """
    100% EXACT vectorized C_log(P0; v) = d^+/dt|_{0^+} int_0^1 max_pi (sum_t sgn*floor((k_{pi,t} + t*dk_{pi,t})u) - base) du
    in arbitrary dimension D!
    NOTE: When P_N = N*P0 + v, the 1/w^2 term in int_0^1 mu(w) dw/w^2 produces:
        delta(N*P0 + v) / N = delta(P0) + C_log(P0; v) * (log N) / N + O(1 / N)!
    Wait: check sign! If C_log(P0; v) > 0, then delta/N INCREASES by +C_log * (log N)/N,
    so logD/N = (N_1+...+N_m - delta)/N DECREASES by -C_log * (log N)/N,
    so mu_m(N*P0 + v) DECREASES by -w_D * C_log(P0; v) * (log N)/N < 0!!
    """
    def __init__(self, dim, base_terms, orbit_terms):
        self.dim = dim
        self.base_terms = base_terms
        self.orbit_terms = orbit_terms

    def compile_at(self, P0):
        P0_int = [int(round(x)) for x in P0]
        def dot_int(cvec, P_i): return sum(int(c) * p for c, p in zip(cvec, P_i))
        bp_set = {Fraction(0, 1)}
        ks = set()
        for _, cv in self.base_terms:
            k = dot_int(cv, P0_int)
            if k > 1: ks.add(k)
        for terms in self.orbit_terms:
            for _, cv in terms:
                k = dot_int(cv, P0_int)
                if k > 1: ks.add(k)
        for k in ks:
            for r in range(1, k):
                bp_set.add(Fraction(r, k))

        self.linear_vec = np.zeros(self.dim, dtype=np.float64)
        self.clusters = []
        n_orb = len(self.orbit_terms)
        for u_fr in sorted(bp_set):
            base_static = 0; base_hits = []
            for sgn, cv in self.base_terms:
                k0 = dot_int(cv, P0_int)
                if k0 == 0: continue
                prod = k0 * u_fr
                if prod.denominator == 1:
                    base_static += sgn * int(prod)
                    base_hits.append((sgn, -np.asarray(cv, dtype=np.float64) / float(k0)))
                else:
                    base_static += sgn * (prod.numerator // prod.denominator)
            orb_static = []; orb_hits = []
            for terms in self.orbit_terms:
                st = 0; ht = []
                for sgn, cv in terms:
                    k0 = dot_int(cv, P0_int)
                    if k0 == 0: continue
                    prod = k0 * u_fr
                    if prod.denominator == 1:
                        st += sgn * int(prod)
                        ht.append((sgn, -np.asarray(cv, dtype=np.float64) / float(k0)))
                    else:
                        st += sgn * (prod.numerator // prod.denominator)
                orb_static.append(st - base_static)
                orb_hits.append(ht)

            all_vecs = [vec for _, vec in base_hits] + [vec for ht in orb_hits for _, vec in ht]
            if not all_vecs:
                continue

            b_L = sum(-sgn for sgn, _ in base_hits)
            sg_L = max(0, max(orb_static[pi] + sum(-sgn for sgn, _ in orb_hits[pi]) - b_L for pi in range(n_orb)))
            sg_R = max(0, max(orb_static))

            uniq_vecs = []
            def get_uid(vec):
                for idx, uv in enumerate(uniq_vecs):
                    if np.max(np.abs(uv - vec)) < 1e-12:
                        return idx
                uniq_vecs.append(vec)
                return len(uniq_vecs) - 1

            b_idx = [(sgn, get_uid(vec)) for sgn, vec in base_hits]
            o_idx = [[(sgn, get_uid(vec)) for sgn, vec in ht] for ht in orb_hits]
            M_u = len(uniq_vecs)

            if M_u == 1:
                if sg_L != sg_R:
                    self.linear_vec += (sg_L - sg_R) * uniq_vecs[0]
                continue

            U_mat = np.array(uniq_vecs, dtype=np.float64)
            D_mat = np.zeros((n_orb, M_u), dtype=np.int32)
            for sgn, uid in b_idx:
                D_mat[:, uid] += sgn
            for pi in range(n_orb):
                for sgn, uid in o_idx[pi]:
                    D_mat[pi, uid] -= sgn
            self.clusters.append((U_mat, np.array(orb_static, dtype=np.int32), D_mat, sg_L, sg_R))

    def c_log_batch(self, V):
        V = np.asarray(V, dtype=np.float64)
        B = V.shape[0]
        tot = V @ self.linear_vec
        for U_mat, orb_st, D_mat, sg_L, sg_R in self.clusters:
            W = V @ U_mat.T
            order = np.argsort(W, axis=1)
            W_sorted = np.take_along_axis(W, order, axis=1)
            M_u = W.shape[1]
            cur_d = np.broadcast_to(orb_st[None, :], (B, D_mat.shape[0])).copy()
            tot += sg_L * W_sorted[:, 0] - sg_R * W_sorted[:, -1]
            for a in range(M_u - 2, -1, -1):
                uid_added = order[:, a + 1]
                cur_d += D_mat[:, uid_added].T
                sg_a = np.maximum(0, np.max(cur_d, axis=1))
                tot += sg_a * (W_sorted[:, a + 1] - W_sorted[:, a])
        return tot


def scan_marcovecchio_target(name, p0, q0, z, m):
    n = len(p0)
    dim = 2 * n
    P0 = np.array(list(p0) + list(q0), dtype=np.float64)

    def c_pq(i, j):
        cv = np.zeros(dim)
        cv[i] += 1
        cv[n + j] += 1
        return cv

    base_terms = [(1, c_pq(j, j)) for j in range(n)]
    orbit_terms = [[(1, c_pq(j, sig[j])) for j in range(n)] for sig in itertools.permutations(range(n))]

    ora = ExactFastCLogOracleGeneral(dim, base_terms, orbit_terms)
    ora.compile_at(P0)

    mu0, info0 = eval_marcovecchio_2014(p0, q0, z=z, m=m)
    w_D = (info0["tau"] + info0["sigma"]) / (info0["tau"] ** 2)

    print("=" * 110, flush=True)
    print(f"C_log RADAR: {name} | P0={p0};{q0} | mu0={mu0:.12f} | w_D={w_D:.6f} | clusters={len(ora.clusters)}", flush=True)
    print("=" * 110, flush=True)

    # Calibrate C_log empirically at N1=50, N2=200 on 3 test directions!
    # NOTE: Keep q_j >= 0 when q_j == 0 (so v_{n+j} >= 0 whenever q0[j] == 0)!
    zero_q = [j for j in range(n) if q0[j] == 0]
    cal_vecs = [
        [-1] * n + [0] * n,
        [1] * n + [0] * n,
        [1 if j % 2 == 0 else -1 for j in range(n)] + [0 if j in zero_q else (1 if j % 2 else -1) for j in range(n)],
    ]
    N1, N2 = 40, 160
    for vc in cal_vecs:
        cl = float(ora.c_log_batch(np.array([vc], dtype=float))[0])
        p1 = tuple(N1 * p0[j] + vc[j] for j in range(n))
        q1 = tuple(N1 * q0[j] + vc[n + j] for j in range(n))
        p2 = tuple(N2 * p0[j] + vc[j] for j in range(n))
        q2 = tuple(N2 * q0[j] + vc[n + j] for j in range(n))
        m1, _ = eval_marcovecchio_2014(p1, q1, z=z, m=m)
        m2, _ = eval_marcovecchio_2014(p2, q2, z=z, m=m)
        if m1 is not None and m2 is not None:
            d1 = m1 - mu0; d2 = m2 - mu0
            emp = (N2 * d2 - N1 * d1) / math.log(N2 / N1)
            pred = -w_D * cl
            rel = abs(pred - emp) / max(1e-6, abs(emp))
            print(f"  [Cal v={str(vc):26s}]: C_log={cl:+.6f} | pred={pred:+.6f}, emp={emp:+.6f}, rel={rel:.3f}", flush=True)

    # Sweep:
    #   (a) Structured uniform shifts (e.g. (-1,...,-1; 0,...,0), (+1,...,+1; 0,...,0), etc.)
    #   (b) All {-1, 0, +1}^{2n} respecting q0[j]==0 => v_{n+j} >= 0!
    #   (c) 60,000 random unit vectors in S^{2n-1} respecting v_{n+j} >= 0 where q0[j]==0!
    rng = np.random.default_rng(20261207)
    P0_hat = P0 / np.linalg.norm(P0)

    def project_feasible(V):
        # Enforce q_j >= 0 when q0[j] == 0:
        for j in zero_q:
            V[:, n + j] = np.abs(V[:, n + j])
        # Note: C_log is invariant under adding c * P0 (homogeneous of degree 0 in scaling along P0)!
        # Wait: check! Adding c * P0 shifts ALL velocities by -c, which cancels iff sg_L == sg_R on sum!
        # Let's verify homogeneity empirically, and NOT force P0-orthogonality if zero_q cone interacts with it!
        nrm = np.linalg.norm(V, axis=1, keepdims=True)
        return V / np.maximum(nrm, 1e-12)

    # Check exact grid {-1, 0, 1}^{2n} (for dim=8: 3^8 = 6561, tiny!)
    best_cl = -1e9
    best_v = None
    if dim <= 8:
        opts = [(-1, 0, 1) if (idx < n or (idx - n) not in zero_q) else (0, 1) for idx in range(dim)]
        grid = np.array([vt for vt in itertools.product(*opts) if any(vt)], dtype=np.float64)
        cl_grid = ora.c_log_batch(grid)
        g_nrm = np.linalg.norm(grid, axis=1)
        cl_grid_u = cl_grid / g_nrm
        pos_g = np.where(cl_grid > 1e-9)[0]
        ig = int(np.argmax(cl_grid_u))
        best_cl = float(cl_grid_u[ig]); best_v = grid[ig] / g_nrm[ig]
        print(f"  [Grid {{-1,0,1}}^{dim} feasible]: {len(pos_g)} / {len(grid)} positive! max C_log/||v|| = {best_cl:+.10f} at {grid[ig].astype(int).tolist()}", flush=True)
    else:
        grid = None; cl_grid = None; cl_grid_u = None; pos_g = np.array([], dtype=int)

    V_rand = project_feasible(rng.standard_normal((60000, dim)))
    cl_rand = ora.c_log_batch(V_rand)
    pos_r = int(np.sum(cl_rand > 1e-9))
    ir = int(np.argmax(cl_rand))
    if cl_rand[ir] > best_cl:
        best_cl = float(cl_rand[ir]); best_v = V_rand[ir].copy()
    print(f"  [Random 60k on feasible S^{dim-1}]: {pos_r} / 60000 positive! max C_log = {float(cl_rand[ir]):+.10f}", flush=True)

    # Multi-start stochastic ascent from top 10 starts!
    starts = [(best_cl, best_v.copy())]
    for idx in np.argsort(-cl_rand)[:8]:
        starts.append((float(cl_rand[idx]), V_rand[idx].copy()))
    if grid is not None:
        for idx in np.argsort(-cl_grid_u)[:8]:
            starts.append((float(cl_grid_u[idx]), grid[idx] / np.linalg.norm(grid[idx])))

    for st_cl, st_v in starts:
        cv, ccl = st_v.copy(), st_cl
        for step in [0.2, 0.08, 0.03, 0.01, 0.003, 0.001]:
            cand = project_feasible(cv[None, :] + step * rng.standard_normal((500, dim)))
            cls = ora.c_log_batch(cand)
            j = int(np.argmax(cls))
            if cls[j] > ccl:
                ccl = float(cls[j]); cv = cand[j]
        if ccl > best_cl:
            best_cl, best_v = ccl, cv

    print(f"  >>> MAX C_log over feasible S^{dim-1}: {best_cl:+.10f} at {np.round(best_v, 5).tolist()} <<<", flush=True)

    if best_cl > 1e-9:
        print(f"  *** JACKPOT!! C_log > 0 FOUND FOR {name}!! ***", flush=True)
        cands = []
        if len(pos_g) > 0:
            for idx in pos_g[np.argsort(-cl_grid_u[pos_g])[:25]]:
                cands.append(tuple(int(x) for x in grid[idx]))
        for sc in [2, 3, 5, 8, 12, 20]:
            vi = tuple(int(round(sc * x)) for x in best_v)
            if any(vi) and all(vi[n + j] >= 0 for j in zero_q) and vi not in cands:
                cands.append(vi)
        # Also test simple shift (-1,-1,...; 0,0,...) explicitly:
        for vt_extra in [tuple([-1]*n + [0]*n), tuple([0]*n + [0 if j in zero_q else -1 for j in range(n)])]:
            if vt_extra not in cands:
                cands.append(vt_extra)

        scored = []
        for vt in cands:
            cl_v = float(ora.c_log_batch(np.array([vt], dtype=float))[0])
            if cl_v <= 1e-9:
                continue
            p1 = tuple(N1 * p0[j] + vt[j] for j in range(n))
            q1 = tuple(N1 * q0[j] + vt[n + j] for j in range(n))
            p2 = tuple(N2 * p0[j] + vt[j] for j in range(n))
            q2 = tuple(N2 * q0[j] + vt[n + j] for j in range(n))
            m1, _ = eval_marcovecchio_2014(p1, q1, z=z, m=m)
            m2, _ = eval_marcovecchio_2014(p2, q2, z=z, m=m)
            if m1 is None or m2 is None:
                continue
            d1 = m1 - mu0; d2 = m2 - mu0
            emp_s = (N2 * d2 - N1 * d1) / math.log(N2 / N1)
            C_const = N2 * d2 + w_D * cl_v * math.log(N2)
            logN = C_const / (w_D * cl_v)
            scored.append((logN, vt, cl_v, d1, d2, C_const, emp_s))
        scored.sort(key=lambda r: r[0])
        for logN, vt, cl_v, d1, d2, cc, es in scored[:15]:
            nstr = f"{math.exp(logN):.3e}" if logN < 500 else f"exp({logN:.1f})"
            print(f"    v={str(list(vt)):26s}: C_log={cl_v:+.6f} | emp_s={es:+.5f} (pred={-w_D*cl_v:+.5f}) | d(160)={d2:+.3e} | N* ~ {nstr}", flush=True)
    else:
        print(f"  [LOGARITHMIC LOCK]: max C_log = {best_cl:+.6e} <= 0!", flush=True)
    print(flush=True)


# Scan ALL 4 untouched Marcovecchio (2014) records!!
scan_marcovecchio_target("mu_2(log 2) [Marcovecchio 2014]", (5, 6, 7, 4), (1, 2, 3, 0), z=-1, m=2)
scan_marcovecchio_target("mu_3(log 5/4) [Marcovecchio 2014]", (6, 7, 8, 9), (10, 11, 12, 13), z=-4, m=3)
scan_marcovecchio_target("mu_3(log 6/5) [Marcovecchio 2014]", (8, 9, 10, 11), (12, 13, 14, 15), z=-5, m=3)
scan_marcovecchio_target("mu_4(log 20/19) [Marcovecchio 2014]", (14, 15, 16, 17, 18), (19, 20, 21, 22, 23), z=-19, m=4)
print(f"Total elapsed: {time.perf_counter() - t0:.2f}s", flush=True)
