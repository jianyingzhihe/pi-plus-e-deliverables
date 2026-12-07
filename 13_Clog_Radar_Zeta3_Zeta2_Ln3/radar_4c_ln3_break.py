"""
Frontier Track 1 - Target 3c: Fixed Threshold Dual-Root Quadratic & Linear Polynomial Hunt for |h1*ln 2 + h2*ln 3 + h| & mu(ln 3)!
Targets the EXACT 4 active equiripple peaks of Bondareva-Luchin-Salikhov (2018):
  t ~ 9.828,  t ~ 10.504,  t ~ 11.190,  t ~ 38.913!
"""
import math
import time
import numpy as np

t0 = time.perf_counter()

with open(r"C:\Users\Administrator\.gemini\antigravity\scratch\pi_plus_e_delivery_20261206\13_Clog_Radar_Zeta3_Zeta2_Ln3\radar_4b_ln3_minimax_break.py", "r", encoding="utf-8") as f:
    src = f.read().split("# Print ALL peaks")[0]
ns = {}
exec(src, ns)
eval_minimax_exact = ns["eval_minimax_exact"]
upsilon_vec = ns["upsilon_vec"]
BLS_POLYS = ns["BLS_POLYS"]
eval_Q = ns["eval_Q"]

a_bls = [0.499408, 0.499623, 0.497422, 0.000651, 0.000327, 0.000969, 0.001394, 0.000103]
r0 = eval_minimax_exact(BLS_POLYS, a_bls)
print(f"BLS (2018) baseline: mu_lin = {r0['mu_lin']:.10f}, mu(ln 3) = {r0['mu_ln3']:.10f}", flush=True)
# Score of BLS's own polynomials for calibration:
for nm, tc in BLS_POLYS[3:]:
    u7, u5, u3, u2 = upsilon_vec(tc)
    sc = u2 * 0.693 + 2.0 * u7 + 1.8 * u5 + 1.5 * u3 - math.log(tc[-1])
    print(f"  [BLS ref] {nm}: deg={len(tc)-1}, U={(u7,u5,u3,u2)}, sc={sc:.2f}", flush=True)

# Use exact 4-peak minimax linearized score at the 4 active peaks t_p = (9.8279, 10.5042, 11.1900, 38.9133) & t3 = 3625.44!
PEAKS = [9.82790357, 10.50416113, 11.18997, 38.91332112]
T3 = 3625.441321
MU0 = r0["mu_lin"]
LN2 = math.log(2.0)

def poly_4peak_score(tc):
    """Exact change in lam + MU0 * max_p log|g(t_p)| normalized by (P1,P2,P3,P6): lower (more negative) = BETTER!"""
    D = len(tc) - 1
    u7, u5, u3, u2 = upsilon_vec(tc)
    a1 = 0.5 * (u5 - 2 * D)
    a2 = 0.5 * (u7 - 2 * D)
    a6 = 2 * D - u3 - 0.5 * (u7 + u5)
    a3 = u3 - D
    d_a2 = -(u2 + 3 * a1 + 4 * a2 + 3 * a6)
    def dl(t):
        v = abs(eval_Q(tc, t))
        if v < 1e-12: return -30.0
        return (math.log(v) + a1 * math.log(abs(t - 49.0)) + a2 * math.log(abs(t - 25.0))
                + a3 * math.log(abs(t)) + a6 * math.log(abs(121.0 * t - 1225.0)))
    d_lam = d_a2 * LN2 + dl(T3)
    d_pks = [d_a2 * LN2 + dl(tp) for tp in PEAKS]
    # Note: adding eps of P changes tau_p by -eps * d_pks[p], so mu_p changes by eps * (d_lam + MU0 * d_pks[p]) / tau!
    # Look at the MIN over peaks (if it crushes AT LEAST ONE active peak strongly, it helps in a minimax combination!)
    # AND look at the AVERAGE across the 4 active peaks!
    vals = [d_lam + MU0 * dp for dp in d_pks]
    return min(vals), sum(vals) / 4.0, max(vals), (u7, u5, u3, u2)

print("\nCalibration of 4-peak score on BLS P4..P8 (min, avg, max):", flush=True)
for nm, tc in BLS_POLYS[3:]:
    mn, av, mx, uv = poly_4peak_score(tc)
    print(f"  {nm}: min={mn:+.3f}, avg={av:+.3f}, max={mx:+.3f}, U={uv}", flush=True)

seen = {tuple(tc) for _, tc in BLS_POLYS}
# 1. Scan linear polynomials A*t - B with root near any of the 4 peaks (9.3..11.8 or 37.5..40.5)!
lin_cands = []
for A in range(1, 300):
    for r_lo, r_hi in [(9.3, 11.7), (37.5, 40.5)]:
        for B in range(max(1, int(math.floor(r_lo * A))), int(math.ceil(r_hi * A)) + 1):
            if math.gcd(A, B) != 1: continue
            M0 = 1225 * A - B
            if M0 % 28 != 0 and M0 % 20 != 0 and M0 % 35 != 0: continue
            tc = [-B, A]
            if tuple(tc) in seen: continue
            mn, av, mx, uv = poly_4peak_score(tc)
            if av < 2.0 or mn < -4.0:
                seen.add(tuple(tc))
                lin_cands.append((av, mn, f"L_{A}_{B}", tc, uv))
lin_cands.sort(key=lambda r: r[0])

# 2. Scan quadratic polynomials A*t^2 - B*t + C with roots near (9.4..11.6) and (37.5..40.5)!
quad_cands = []
for A in range(1, 180):
    # B/A in [47, 53], C/A in [355, 465]!
    for B in range(47 * A, 53 * A + 1):
        if (B - 2 * A) % 4 != 0: continue
        if (B % 7 != 0) and (B % 5 != 0): continue
        step_c = 175 if (B % 7 == 0) else 25
        c_lo = 355 * A; c_hi = 465 * A
        c_start = ((c_lo + step_c - 1) // step_c) * step_c
        for C in range(c_start, c_hi + 1, step_c):
            if math.gcd(math.gcd(A, B), C) != 1: continue
            if B * B - 4 * A * C <= 0: continue
            tc = [C, -B, A]
            if tuple(tc) in seen: continue
            u7, u5, u3, u2 = upsilon_vec(tc)
            if u2 < 6 or (u7 + u5) < 4: continue
            mn, av, mx, uv = poly_4peak_score(tc)
            if av < 2.0 or mn < -5.0:
                seen.add(tuple(tc))
                quad_cands.append((av, mn, f"Q_{A}_{B}_{C}", tc, uv))
quad_cands.sort(key=lambda r: r[0])

print(f"\nFound {len(lin_cands)} strong linear & {len(quad_cands)} strong dual-root quadratic candidates!", flush=True)
for av, mn, nm, tc, uv in lin_cands[:10]:
    print(f"  [LIN]  {nm:14s}: root={-tc[0]/tc[1]:6.3f}, U={uv}, avg={av:+.3f}, min={mn:+.3f}", flush=True)
for av, mn, nm, tc, uv in quad_cands[:12]:
    r1 = (-tc[1] - math.sqrt(tc[1]**2 - 4*tc[2]*tc[0])) / (2*tc[2])
    r2 = (-tc[1] + math.sqrt(tc[1]**2 - 4*tc[2]*tc[0])) / (2*tc[2])
    print(f"  [QUAD] {nm:20s}: roots=({r1:.3f},{r2:.3f}), U={uv}, avg={av:+.3f}, min={mn:+.3f}", flush=True)

# NOW RUN TRUE JOINT MINIMAX OPTIMIZATION (Nelder-Mead / coordinate search on BLS P1..P8 + top candidates)!
def optimize_minimax(polys, init_free, steps=(2e-4, 6e-5, 2e-5, 6e-6, 2e-6, 5e-7, 1e-7)):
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
    best = eval_minimax_exact(polys, make_alphas(cur))
    K_f = len(cur)
    for step in steps:
        for _ in range(12):
            improved = False
            for idx in range(K_f):
                for sgn in (1.0, -1.0):
                    cand = list(cur)
                    cand[idx] = max(0.0, cand[idx] + sgn * step)
                    al = make_alphas(cand)
                    if al is None and idx != 2:
                        rem_deg = 3.0 - sum(2 * degs[k] * cand[k - 3] for k in range(3, len(polys)))
                        rem_7 = 2.0 - sum(uvs[k][0] * cand[k - 3] for k in range(3, len(polys)))
                        rem_5 = 2.0 - sum(uvs[k][1] * cand[k - 3] for k in range(3, len(polys)))
                        a1 = 0.5 * (rem_deg - rem_5); a2 = 0.5 * (rem_deg - rem_7)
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

# Test top 12 linear + top 12 quadratic added ONE BY ONE to BLS_POLYS!
pool = [(nm, tc, uv) for _, _, nm, tc, uv in lin_cands[:12]] + [(nm, tc, uv) for _, _, nm, tc, uv in quad_cands[:15]]
winners = []
print("\nSingle-addition minimax tests (beating re-optimized BLS 4.116200515):", flush=True)
for nm, tc, uv in pool:
    res_t, cur_t, _ = optimize_minimax(BLS_POLYS + [(nm, tc)], list(a_bls[3:]) + [0.0], steps=(1e-4, 3e-5, 1e-5, 3e-6))
    if res_t["mu_lin"] < 4.116195:
        winners.append((res_t["mu_lin"], nm, tc, uv, cur_t[-1]))
        print(f"  *** SMASHES BLS 2018! {nm:20s} U={uv}: mu_lin={res_t['mu_lin']:.9f}, mu(ln3)={res_t['mu_ln3']:.9f} (w={cur_t[-1]:.6f}) ***", flush=True)

winners.sort(key=lambda r: r[0])
if winners:
    top_add = [(nm, tc) for _, nm, tc, _, _ in winners[:8]]
    polys_all = BLS_POLYS + top_add
    res_all, cur_all, al_all = optimize_minimax(polys_all, list(a_bls[3:]) + [0.0] * len(top_add))
    print(f"\n>>> NEW ABSOLUTE WORLD RECORD ON |h1*ln 2 + h2*ln 3 + h| AND mu(ln 3)!! <<<", flush=True)
    print(f"    |h1*ln 2 + h2*ln 3 + h| > H^{{-{res_all['mu_lin']:.10f}}}  (vs BLS 2018: 4.116201!!)", flush=True)
    print(f"    mu(ln 3) <= {res_all['mu_ln3']:.10f}  (vs BLS 2018: 5.116201, Wu-Wang 2014: 5.1163051!!)", flush=True)
    print(f"    tau1={res_all['tau1']:.8f}, tau2={res_all['tau2']:.8f}, lam={res_all['lam']:.8f}, alpha2={res_all['alpha2']:.8f}", flush=True)
    for (nm, tc), a in zip(polys_all, al_all):
        if a > 1e-8:
            print(f"      {nm:20s}: alpha = {a:.8f}  tc = {tc}  U = {upsilon_vec(tc)}", flush=True)

print(f"\nDone in {time.perf_counter()-t0:.2f}s", flush=True)
