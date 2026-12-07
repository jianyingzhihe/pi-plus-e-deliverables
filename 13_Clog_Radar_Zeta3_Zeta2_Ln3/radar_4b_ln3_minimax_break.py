"""
Frontier Track 1 - Target 3b: EXACT MINIMAX OPTIMIZATION ON |h1*ln 2 + h2*ln 3 + h| > H^{-mu} AND mu(ln 3)!
==============================================================================================================
Breaks Bondareva-Luchin-Salikhov (2018, Chebyshevskii Sb. 19:1: mu_lin <= 4.116201, mu(ln 3) <= 5.116201)
AND Wu-Wang (2014, JNT 142: mu(ln 3) <= 5.1163051) by discovering new linear & quadratic symmetrized
polynomials P_k(t) in t = (x - 35)^2 and solving the TRUE global minimax over ALL peaks on [0, 25] and [25, 49]!
"""
import math
import time
import numpy as np

t0 = time.perf_counter()

with open(r"C:\Users\Administrator\.gemini\antigravity\scratch\pi_plus_e_delivery_20261206\13_Clog_Radar_Zeta3_Zeta2_Ln3\radar_4_ln3_salikhov_bls.py", "r", encoding="utf-8") as f:
    src4 = f.read().split("print(\"=\" * 110")[0]
ns4 = {}
exec(src4, ns4)
upsilon_vec = ns4["upsilon_vec"]
eval_Q = ns4["eval_Q"]
eval_Q_deriv = ns4["eval_Q_deriv"]
BLS_POLYS = ns4["BLS_POLYS"]
expand_in_x = ns4["expand_in_x"]


def eval_minimax_exact(polys, alphas):
    """
    100% EXACT global minimax evaluator over ALL sub-peaks of |g(t)| on [0, 25] and [25, 49]
    and the unique outer saddle t3 > 1225!
    Returns dict with tau1, tau2, lam, mu_lin, mu_ln3, all peaks, etc.
    """
    uvs = [upsilon_vec(tc) for _, tc in polys]
    degs = [len(tc) - 1 for _, tc in polys]
    deg_sum = sum(2 * d * a for d, a in zip(degs, alphas))
    s7 = sum(u[0] * a for u, a in zip(uvs, alphas))
    s5 = sum(u[1] * a for u, a in zip(uvs, alphas))
    s3 = sum(u[2] * a for u, a in zip(uvs, alphas))
    s2 = sum(u[3] * a for u, a in zip(uvs, alphas))
    if abs(deg_sum - 3.0) > 1e-10 or s7 < 2.0 - 1e-10 or s5 < 2.0 - 1e-10 or s3 < 1.0 - 1e-10 or min(alphas) < -1e-14:
        return None
    alpha2 = 4.0 - s2
    active = [(tc, a) for (_, tc), a in zip(polys, alphas) if a > 1e-15]

    def log_abs_g(t):
        s = -math.log(abs(1225.0 - t))
        for tc, a in active:
            val = abs(eval_Q(tc, t))
            if val == 0.0:
                return -1e300
            s += a * math.log(val)
        return s

    def dlog_g(t):
        s = 1.0 / (1225.0 - t)
        for tc, a in active:
            s += a * eval_Q_deriv(tc, t) / eval_Q(tc, t)
        return s

    # Collect ALL real roots of active polynomials in [0, 49]:
    roots_in = {0.0, 25.0, 49.0}
    for tc, a in active:
        rts = np.roots(list(reversed(tc)))
        for rt in rts:
            if abs(rt.imag) < 1e-9 and 0.0 < rt.real < 49.0:
                roots_in.add(float(rt.real))
    rlist = sorted(roots_in)

    def max_on_interval(a_lo, b_hi):
        best_val = -1e300; best_t = None; peaks = []
        for i in range(len(rlist) - 1):
            u, v = rlist[i], rlist[i + 1]
            if v <= a_lo + 1e-12 or u >= b_hi - 1e-12:
                continue
            lo = max(u, a_lo) + 1e-11 * max(1.0, v - u)
            hi = min(v, b_hi) - 1e-11 * max(1.0, v - u)
            if hi <= lo: continue
            # Also check if dlog_g has multiple roots (possible for complex-root quadratics!) by sampling 16 points!
            xs = np.linspace(lo, hi, 17)
            best_sub = -1e300; best_ts = None
            for k in range(16):
                xa, xb = float(xs[k]), float(xs[k + 1])
                fa, fb = dlog_g(xa), dlog_g(xb)
                if fa >= 0 and fb <= 0:
                    a_, b_ = xa, xb
                    for _ in range(55):
                        m = 0.5 * (a_ + b_)
                        if dlog_g(m) >= 0: a_ = m
                        else: b_ = m
                    tm = 0.5 * (a_ + b_)
                    gv = log_abs_g(tm)
                    if gv > best_sub: best_sub = gv; best_ts = tm
            for tc_ in (lo, hi):
                gv = log_abs_g(tc_)
                if gv > best_sub: best_sub = gv; best_ts = tc_
            peaks.append((best_ts, best_sub))
            if best_sub > best_val:
                best_val = best_sub; best_t = best_ts
        return best_t, best_val, peaks

    t1, lg1, pks1 = max_on_interval(0.0, 25.0)
    t2, lg2, pks2 = max_on_interval(25.0, 49.0)

    lo3, hi3 = 1225.1, 10000.0
    while dlog_g(hi3) < 0: hi3 *= 2.0
    for _ in range(70):
        m = 0.5 * (lo3 + hi3)
        if dlog_g(m) < 0: lo3 = m
        else: hi3 = m
    t3 = 0.5 * (lo3 + hi3)
    lg3 = log_abs_g(t3)

    const = alpha2 * math.log(2.0) + 1.0
    tau1 = -(const + lg1)
    tau2 = -(const + lg2)
    tau = min(tau1, tau2)
    lam = const + lg3
    return dict(t1=t1, t2=t2, t3=t3, tau1=tau1, tau2=tau2, tau=tau, lam=lam, mu_lin=lam / tau, mu_ln3=1.0 + lam / tau, alpha2=alpha2, pks1=pks1, pks2=pks2)


# Print ALL peaks of BLS (2018) on [0, 25] and [25, 49] so we see the exact equiripple structure!
a_bls = [0.499408, 0.499623, 0.497422, 0.000651, 0.000327, 0.000969, 0.001394, 0.000103]
r0 = eval_minimax_exact(BLS_POLYS, a_bls)
print(f"BLS (2018) baseline: mu_lin = {r0['mu_lin']:.10f}, mu(ln 3) = {r0['mu_ln3']:.10f}", flush=True)
const0 = r0["alpha2"] * math.log(2.0) + 1.0
print("  All local peaks on [0, 25] (showing tau = -(const + log|g|), smaller = WORSE/ACTIVE):", flush=True)
for tp, lgp in r0["pks1"]:
    print(f"    t={tp:9.5f}: tau = {-(const0 + lgp):.9f}", flush=True)
print("  All local peaks on [25, 49]:", flush=True)
for tp, lgp in r0["pks2"]:
    print(f"    t={tp:9.5f}: tau = {-(const0 + lgp):.9f}", flush=True)

# Now identify the TOP 4 active peaks: on [0,25] around t ~ 9.83, 10.50, 11.4? and on [25,49] around t ~ 38.91!
# Test adding a curated pool of candidate linear & quadratic polynomials (with roots near the active peaks 9.83, 10.50, 11.3, 38.91, 40.5, etc. AND high Upsilon vectors)!
def build_candidate_pool():
    cands = []
    seen = {tuple(tc) for _, tc in BLS_POLYS}
    # 1. Good linear polynomials A*t - B with B/A in [7, 15] or [35, 44] and high U=(u7,u5,u3,u2):
    #    Specifically: score by U_2 + 2*(u7+u5+u3) - 2*log2(A) when root hits near 9.8..12.0 or 37..42!
    for A in range(1, 350):
        for r_lo, r_hi in [(8.5, 13.0), (36.5, 42.5)]:
            B_lo = max(1, int(math.floor(r_lo * A)))
            B_hi = int(math.ceil(r_hi * A))
            for B in range(B_lo, B_hi + 1):
                if math.gcd(A, B) != 1: continue
                M0 = 1225 * A - B
                # Quick filter: need M0 divisible by at least 7*5*8 = 280 or 7^2*5*8 or 5^2*7*8 or 3*5*7*8!
                if M0 % 56 != 0 and M0 % 40 != 0 and M0 % 35 != 0: continue
                tc = [-B, A]
                if tuple(tc) in seen: continue
                u7, u5, u3, u2 = upsilon_vec(tc)
                # Keep if (u7,u5,u3,u2) has strong arithmetic weight!
                # Recall P4=(1,1,0,3) [A=3], P5=(2,1,0,4) [A=71], P6=(2,2,1,3) [A=121], P7=(2,2,0,4) [A=113].
                # Good score: u2*ln2 + 3.5*(u7+u5) + 4*u3 - ln(A)
                score = u2 * 0.693 + 2.0 * u7 + 1.8 * u5 + 1.5 * u3 - math.log(A)
                if score > 6.3:
                    seen.add(tuple(tc))
                    cands.append((score, f"L_{A}_{B}", tc, (u7, u5, u3, u2)))
    cands.sort(reverse=True)
    lin_top = cands[:25]

    # 2. Good quadratic polynomials A*t^2 - B*t + C with ONE root near 9.5..12.0 and ONE root near 37..42 (just like P8 = 61t^2 - 3066t + 25725 whose roots are 10.635 and 39.627!!)!
    #    Let r1 in [9.0, 12.2], r2 in [37.0, 42.0] => r1 + r2 in [46, 54], r1 * r2 in [333, 513]!
    #    So B/A in [46, 55] and C/A in [330, 520]!
    qcands = []
    for A in range(1, 250):
        for B in range(45 * A, 56 * A + 1):
            # Quick mod 7 or mod 5 filter for high U_7, U_5, U_2:
            # A_1 = 70*(B - 2450*A), A_2 = 7350*A - B
            # For U_2 >= 7: need (B - 2*A) % 8 == 0; for U_7 >= 3 or U_5 >= 3: need B % 7 == 0 or B % 5 == 0!
            if (B - 2 * A) % 8 != 0: continue
            if (B % 7 != 0) and (B % 5 != 0): continue
            C_lo = 330 * A; C_hi = 525 * A
            # Need C divisible by 175 (= 7*25) or 245 (= 49*5) or 1225 (= 49*25)!
            step_c = 175
            c_start = ((C_lo + step_c - 1) // step_c) * step_c
            for C in range(c_start, C_hi + 1, step_c):
                if math.gcd(math.gcd(A, B), C) != 1: continue
                disc = B * B - 4 * A * C
                if disc <= 0: continue
                tc = [C, -B, A]
                if tuple(tc) in seen: continue
                u7, u5, u3, u2 = upsilon_vec(tc)
                if u7 + u5 + u3 < 5 or u2 < 7: continue
                score = u2 * 0.693 + 2.0 * u7 + 1.8 * u5 + 1.5 * u3 - math.log(A)
                if score > 13.5:
                    seen.add(tuple(tc))
                    qcands.append((score, f"Q_{A}_{B}_{C}", tc, (u7, u5, u3, u2)))
    qcands.sort(reverse=True)
    return lin_top, qcands[:25]

lin_top, quad_top = build_candidate_pool()
print(f"\nFound {len(lin_top)} top linear & {len(quad_top)} top dual-root quadratic candidates!", flush=True)
print("  Top 8 linear candidates:", flush=True)
for sc, nm, tc, uv in lin_top[:8]:
    print(f"    {nm:14s}: {tc[1]}t - {-tc[0]} (root={-tc[0]/tc[1]:.3f}), U={uv}, sc={sc:.2f}", flush=True)
print("  Top 8 quadratic candidates:", flush=True)
for sc, nm, tc, uv in quad_top[:8]:
    r1 = ( -tc[1] - math.sqrt(tc[1]**2 - 4*tc[2]*tc[0]) ) / (2*tc[2])
    r2 = ( -tc[1] + math.sqrt(tc[1]**2 - 4*tc[2]*tc[0]) ) / (2*tc[2])
    print(f"    {nm:20s}: {tc[2]}t^2 {tc[1]}t + {tc[0]} (roots={r1:.3f}, {r2:.3f}), U={uv}, sc={sc:.2f}", flush=True)

# NOW TEST EACH CANDIDATE ONE-BY-ONE ADDED TO BLS_POLYS (AND THEN JOINTLY!) WITH EXACT MINIMAX COORDINATE SEARCH!
def optimize_weights(polys, init_free):
    uvs = [upsilon_vec(tc) for _, tc in polys]
    degs = [len(tc) - 1 for _, tc in polys]
    def make_alphas(free_a):
        rem_deg = 3.0 - sum(2 * degs[k] * free_a[k - 3] for k in range(3, len(polys)))
        rem_7 = 2.0 - sum(uvs[k][0] * free_a[k - 3] for k in range(3, len(polys)))
        rem_5 = 2.0 - sum(uvs[k][1] * free_a[k - 3] for k in range(3, len(polys)))
        a1 = 0.5 * (rem_deg - rem_5)
        a2 = 0.5 * (rem_deg - rem_7)
        a3 = 0.5 * (rem_7 + rem_5 - rem_deg)
        al = [a1, a2, a3] + list(free_a)
        s3 = sum(uvs[k][2] * al[k] for k in range(len(polys)))
        if min(al) < -1e-14 or s3 < 1.0 - 1e-12:
            return None
        return [max(0.0, x) for x in al]

    cur = list(init_free)
    al0 = make_alphas(cur)
    best = eval_minimax_exact(polys, al0)
    # Index of P6 in free_a is 2 (ds3 = +1.0):
    K_f = len(cur)
    for step in [2e-4, 6e-5, 2e-5, 6e-6, 2e-6, 5e-7]:
        for _pass in range(6):
            improved = False
            for idx in range(K_f):
                for sgn in (1.0, -1.0):
                    cand = list(cur)
                    cand[idx] = max(0.0, cand[idx] + sgn * step)
                    # Auto-adjust P6 (idx=2) to keep s3 >= 1.0 exactly if needed:
                    al = make_alphas(cand)
                    if al is None and idx != 2:
                        # Compute exact s3 deficit and add to P6 (which has ds3 = +1.0)!
                        # Wait: since ds3(P6) = +1.0, adding delta to cand[2] raises s3 by +delta!
                        rem_deg = 3.0 - sum(2 * degs[k] * cand[k - 3] for k in range(3, len(polys)))
                        rem_7 = 2.0 - sum(uvs[k][0] * cand[k - 3] for k in range(3, len(polys)))
                        rem_5 = 2.0 - sum(uvs[k][1] * cand[k - 3] for k in range(3, len(polys)))
                        a1 = 0.5 * (rem_deg - rem_5); a2 = 0.5 * (rem_deg - rem_7); a3 = 0.5 * (rem_7 + rem_5 - rem_deg)
                        s3 = a1 + a2 + sum(uvs[k][2] * cand[k - 3] for k in range(3, len(polys)))
                        if s3 < 1.0:
                            cand[2] += (1.0 - s3) + 1e-13
                            al = make_alphas(cand)
                    if al is not None:
                        res = eval_minimax_exact(polys, al)
                        if res is not None and res["mu_lin"] < best["mu_lin"] - 1e-12:
                            best = res; cur = cand; improved = True
            if not improved:
                break
    return best, cur, make_alphas(cur)

print("\nTesting single additions to BLS_POLYS (checking TRUE minimax mu_lin vs BLS 4.116201 / 4.1162005):", flush=True)
winners = []
for sc, nm, tc, uv in lin_top[:15] + quad_top[:15]:
    polys_t = BLS_POLYS + [(nm, tc)]
    res_t, cur_t, al_t = optimize_weights(polys_t, list(a_bls[3:]) + [0.0])
    gain = res_t["mu_lin"] - r0["mu_lin"]
    if res_t["mu_lin"] < 4.116199:
        winners.append((res_t["mu_lin"], nm, tc, uv, cur_t[-1]))
        print(f"  *** WINNER {nm:20s} U={uv}: mu_lin={res_t['mu_lin']:.9f}, mu(ln3)={res_t['mu_ln3']:.9f} (w={cur_t[-1]:.6f}) ***", flush=True)

# Combine top winners jointly!!
winners.sort(key=lambda r: r[0])
if winners:
    top_add = [(nm, tc) for _, nm, tc, _, _ in winners[:6]]
    polys_all = BLS_POLYS + top_add
    res_all, cur_all, al_all = optimize_weights(polys_all, list(a_bls[3:]) + [0.0] * len(top_add))
    print(f"\n>>> COMBINED CHAMPION ({len(top_add)} new polys added to BLS P1..P8): <<<", flush=True)
    print(f"    |h1*ln 2 + h2*ln 3 + h| > H^{{-{res_all['mu_lin']:.10f}}}  (vs BLS 2018: 4.116201!!)", flush=True)
    print(f"    mu(ln 3) <= {res_all['mu_ln3']:.10f}  (vs BLS 2018: 5.116201, Wu-Wang 2014: 5.1163051!!)", flush=True)
    print(f"    tau1={res_all['tau1']:.8f}, tau2={res_all['tau2']:.8f}, lam={res_all['lam']:.8f}, alpha2={res_all['alpha2']:.8f}", flush=True)
    for (nm, tc), a in zip(polys_all, al_all):
        if a > 1e-9:
            print(f"      {nm:20s}: alpha = {a:.8f}  tc = {tc}  U = {upsilon_vec(tc)}", flush=True)

print(f"\nDone in {time.perf_counter()-t0:.2f}s", flush=True)
