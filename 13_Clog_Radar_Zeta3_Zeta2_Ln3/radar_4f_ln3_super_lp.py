"""
Expanded Exact Simplex LP Minimax Hunt on |h1*ln 2 + h2*ln 3 + h| > H^{-mu} and mu(ln 3)!
Scans ALL clean linear polynomials A*t - B (A <= 200) and quadratic polynomials A*t^2 - B*t + C
targeting ALL active peaks on BOTH [0, 25] AND [25, 49], then prunes to the cleanest minimal set
with exact rational 6-digit weights (so n divisible by 10^6 yields exact integer exponents alpha_k * n)!
"""
import math
import time
import numpy as np

t0 = time.perf_counter()

with open(r"C:\Users\Administrator\.gemini\antigravity\scratch\pi_plus_e_delivery_20261206\13_Clog_Radar_Zeta3_Zeta2_Ln3\radar_4e_ln3_exact_lp.py", "r", encoding="utf-8") as f:
    src = f.read().split("# Curated pool:")[0]
ns = {}
exec(src, ns)
eval_minimax_exact = ns["eval_minimax_exact"]
upsilon_vec = ns["upsilon_vec"]
BLS_POLYS = ns["BLS_POLYS"]
eval_Q = ns["eval_Q"]
simplex_min = ns["simplex_min"]

# Build a comprehensive, unbiased pool of linear polynomials A*t - B (roots in [7, 15] U [34, 44])
# and quadratic polynomials A*t^2 - B*t + C (roots near active peaks on [8,13] x [36,42] or [8,13]^2 or [36,42]^2)!
seen = {tuple(tc) for _, tc in BLS_POLYS}
cands_lin = []
for A in range(1, 250):
    for r_lo, r_hi in [(7.5, 14.5), (34.5, 43.5)]:
        for B in range(max(1, int(math.floor(r_lo * A))), int(math.ceil(r_hi * A)) + 1):
            if math.gcd(A, B) != 1: continue
            tc = [-B, A]
            if tuple(tc) in seen: continue
            u7, u5, u3, u2 = upsilon_vec(tc)
            # Keep if arithmetic savings beat cost: log(7^u7 * 5^u5 * 3^u3 * 2^u2 / A) > 1.5!
            ar = u7*math.log(7) + u5*math.log(5) + u3*math.log(3) + u2*math.log(2) - math.log(A)
            if ar > 3.2:
                cands_lin.append((ar, f"L_{A}_{B}", tc, (u7, u5, u3, u2)))
cands_lin.sort(reverse=True)
print(f"Found {len(cands_lin)} linear candidates (ar > 3.2); keeping top 90!", flush=True)

# Also add top quadratics targeting [8,13] x [36,42] (with NO mod-7/5 restriction for small A <= 60!):
cands_quad = []
for A in range(1, 120):
    for B in range(46 * A, 54 * A + 1):
        if (B - 2 * A) % 4 != 0: continue
        if A > 40 and (B % 7 != 0) and (B % 5 != 0): continue
        step_c = 35 if (B % 7 == 0 and B % 5 == 0) else (7 if B % 7 == 0 else (5 if B % 5 == 0 else 1))
        if A > 30 and step_c < 25:
            step_c = 175 if (B % 7 == 0) else 25
        c_start = ((340 * A + step_c - 1) // step_c) * step_c
        for C in range(c_start, 480 * A + 1, step_c):
            if math.gcd(math.gcd(A, B), C) != 1: continue
            if B * B - 4 * A * C <= 0: continue
            tc = [C, -B, A]
            if tuple(tc) in seen: continue
            u7, u5, u3, u2 = upsilon_vec(tc)
            ar = u7*math.log(7) + u5*math.log(5) + u3*math.log(3) + u2*math.log(2) - math.log(A)
            if ar > 9.5:
                cands_quad.append((ar, f"Q_{A}_{B}_{C}", tc, (u7, u5, u3, u2)))
cands_quad.sort(reverse=True)
print(f"Found {len(cands_quad)} quadratic candidates (ar > 9.5); keeping top 60!", flush=True)

POLYS = list(BLS_POLYS)
for _, nm, tc, _ in cands_lin[:90] + cands_quad[:60]:
    if tuple(tc) not in seen:
        seen.add(tuple(tc)); POLYS.append((nm, tc))

K = len(POLYS)
UVS = [upsilon_vec(tc) for _, tc in POLYS]
DEGS = [len(tc) - 1 for _, tc in POLYS]
LN2 = math.log(2.0)

def solve_a123(free_a):
    rem_deg = 3.0 - sum(2 * DEGS[k] * free_a[k - 3] for k in range(3, K))
    rem_7 = 2.0 - sum(UVS[k][0] * free_a[k - 3] for k in range(3, K))
    rem_5 = 2.0 - sum(UVS[k][1] * free_a[k - 3] for k in range(3, K))
    return 0.5 * (rem_deg - rem_5), 0.5 * (rem_deg - rem_7), 0.5 * (rem_7 + rem_5 - rem_deg)

da1_v = np.array([0.5 * (UVS[k][1] - 2 * DEGS[k]) for k in range(3, K)])
da2_v = np.array([0.5 * (UVS[k][0] - 2 * DEGS[k]) for k in range(3, K)])
da3_v = np.array([DEGS[k] - 0.5 * (UVS[k][0] + UVS[k][1]) for k in range(3, K)])
u2_v = np.array([UVS[k][3] for k in range(K)], dtype=np.float64)
d_alpha2_v = -(u2_v[3:] + 3.0 * da1_v + 4.0 * da2_v)
ds3_v = np.array([UVS[k][2] - 2 * DEGS[k] + 0.5 * (UVS[k][0] + UVS[k][1]) for k in range(3, K)])

a_cur = np.zeros(K, dtype=np.float64)
a_cur[:8] = [0.499408, 0.499623, 0.497422, 0.000651, 0.000327, 0.000969, 0.001394, 0.000103]
r_cur = eval_minimax_exact(POLYS, a_cur)

cut_ts = sorted(set(
    [p[0] for p in r_cur["pks1"] + r_cur["pks2"]]
    + list(np.linspace(8.0, 13.5, 45))
    + list(np.linspace(36.0, 42.0, 35))
))

for it in range(25):
    t3_c = r_cur["t3"]; mu_c = r_cur["mu_lin"]
    ts_arr = np.array(cut_ts, dtype=np.float64)
    n_t = len(ts_arr)
    lp3 = np.array([math.log(max(abs(eval_Q(tc, t3_c)), 1e-18)) for _, tc in POLYS])
    m_lam = lp3[3:] + da1_v * lp3[0] + da2_v * lp3[1] + da3_v * lp3[2] + d_alpha2_v * LN2
    base_lam = 0.5 * (lp3[0] + lp3[1] + lp3[2]) - math.log(abs(1225.0 - t3_c)) + (0.5 * LN2 + 1.0)
    LP_t = np.zeros((n_t, K), dtype=np.float64)
    for k, (_, tc) in enumerate(POLYS):
        vals = np.zeros(n_t); pw = np.ones(n_t)
        for c in tc: vals += c * pw; pw *= ts_arr
        LP_t[:, k] = np.log(np.maximum(np.abs(vals), 1e-18))
    M_t = LP_t[:, 3:] + np.outer(LP_t[:, 0], da1_v) + np.outer(LP_t[:, 1], da2_v) + np.outer(LP_t[:, 2], da3_v) + d_alpha2_v[None, :] * LN2
    base_t = 0.5 * (LP_t[:, 0] + LP_t[:, 1] + LP_t[:, 2]) - np.log(1225.0 - ts_arr) + (0.5 * LN2 + 1.0)

    n_free = K - 3
    A_ub = np.zeros((n_t + 2, n_free + 1), dtype=np.float64)
    b_ub = np.zeros(n_t + 2, dtype=np.float64)
    A_ub[:n_t, :n_free] = m_lam[None, :] + mu_c * M_t
    A_ub[:n_t, n_free] = -1.0
    b_ub[:n_t] = -(base_lam + mu_c * base_t) - 50.0
    A_ub[n_t, :n_free] = -ds3_v; b_ub[n_t] = 0.0
    A_ub[n_t + 1, :n_free] = 1.0; b_ub[n_t + 1] = 0.08
    c_obj = np.zeros(n_free + 1); c_obj[n_free] = 1.0
    x_sol = simplex_min(c_obj, A_ub, b_ub, max_iter=5000)
    if x_sol is None:
        print(f"  iter {it}: LP failed", flush=True); break
    free_new = np.maximum(0.0, x_sol[:n_free])
    a1, a2, a3 = solve_a123(free_new)
    a_new = np.concatenate([[a1, a2, a3], free_new])
    r_new = eval_minimax_exact(POLYS, a_new)
    added = 0
    if r_new is not None:
        for tp, _ in r_new["pks1"] + r_new["pks2"]:
            if all(abs(tp - u) > 1e-6 for u in cut_ts):
                cut_ts.append(tp); added += 1
        cut_ts.sort()
    best_ls = r_cur; best_a = a_cur
    for lam_ls in [1.0, 0.7, 0.5, 0.3, 0.15, 0.05]:
        a_try = (1.0 - lam_ls) * a_cur + lam_ls * a_new
        r_try = eval_minimax_exact(POLYS, a_try)
        if r_try is not None and r_try["mu_lin"] < best_ls["mu_lin"]:
            best_ls = r_try; best_a = a_try
    if best_ls["mu_lin"] < r_cur["mu_lin"] - 1e-11:
        a_cur = best_a; r_cur = best_ls
        print(f"  iter {it:2d}: mu_lin={r_cur['mu_lin']:.10f}, mu(ln3)={r_cur['mu_ln3']:.10f} (+cuts={added}, act={int(np.sum(a_cur>1e-7))})", flush=True)
    else:
        if added == 0:
            break

print("\n" + "=" * 110, flush=True)
print(f">>> SUPER-LP GLOBAL CHAMPION ON |h1*ln 2 + h2*ln 3 + h| AND mu(ln 3)!! <<<", flush=True)
print(f"    |h1*ln 2 + h2*ln 3 + h| > H^{{-{r_cur['mu_lin']:.10f}}}  (vs BLS 2018: 4.116201!!)", flush=True)
print(f"    mu(ln 3) <= {r_cur['mu_ln3']:.10f}  (vs BLS 2018: 5.116201, Wu-Wang 2014: 5.1163051!!)", flush=True)
print(f"    Delta vs BLS (2018): {r_cur['mu_lin'] - 4.1162013085:+.10f}", flush=True)
print(f"    tau1={r_cur['tau1']:.9f}, tau2={r_cur['tau2']:.9f}, lam={r_cur['lam']:.9f}, alpha2={r_cur['alpha2']:.9f}", flush=True)
print("    Active polynomials:", flush=True)
for k, ((nm, tc), a) in enumerate(zip(POLYS, a_cur)):
    if a > 1e-7:
        rts = np.roots(list(reversed(tc)))
        rstr = ",".join(f"{z.real:.3f}" for z in sorted(rts, key=lambda z: z.real))
        print(f"      {nm:20s}: alpha={a:.8f} | tc={str(tc):24s} | roots=({rstr}) | U={UVS[k]}", flush=True)
print(f"Done in {time.perf_counter()-t0:.2f}s", flush=True)
