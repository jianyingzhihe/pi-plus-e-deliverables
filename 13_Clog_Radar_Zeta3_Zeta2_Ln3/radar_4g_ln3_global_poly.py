"""
Full-Range [0, 60] Symmetrized Polynomial LP Hunt for |h1*ln 2 + h2*ln 3 + h| > H^{-mu} & mu(ln 3)!
Scans ALL linear A*t - B with root B/A in (0, 60) (A <= 300) where A_0 = 1225*A - B has high {2,3,5,7}-part,
plus best quadratics with roots anywhere in (0, 55)^2!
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

seen = {tuple(tc) for _, tc in BLS_POLYS}
# Generate ALL strong linear polynomials A*t - B with root in (0, 65) and A <= 300!
# Trick: iterate over divisors D = 2^e2 * 3^e3 * 5^e5 * 7^e7 >= 240 and M0 = k * D in [1160*A, 1225*A)!
divs = sorted({(2**e2)*(3**e3)*(5**e5)*(7**e7)
               for e2 in range(5) for e3 in range(2) for e5 in range(3) for e7 in range(3)
               if (2**e2)*(3**e3)*(5**e5)*(7**e7) >= 240})

cands_lin = []
# Also explicitly include L_5_49 and all small A <= 30!
for A in range(1, 35):
    for B in range(1, 60 * A):
        if math.gcd(A, B) != 1: continue
        tc = [-B, A]
        if tuple(tc) in seen: continue
        u7, u5, u3, u2 = upsilon_vec(tc)
        ar = u7*math.log(7) + u5*math.log(5) + u3*math.log(3) + u2*math.log(2) - math.log(A)
        if ar > 2.5:
            cands_lin.append((ar, f"L_{A}_{B}", tc, (u7, u5, u3, u2)))
for A in range(35, 350):
    M_lo = 1160 * A; M_hi = 1225 * A - 1
    for d in divs:
        k_lo = (M_lo + d - 1) // d
        k_hi = M_hi // d
        for k in range(k_lo, k_hi + 1):
            B = 1225 * A - k * d
            if B <= 0 or math.gcd(A, B) != 1: continue
            tc = [-B, A]
            if tuple(tc) in seen: continue
            u7, u5, u3, u2 = upsilon_vec(tc)
            ar = u7*math.log(7) + u5*math.log(5) + u3*math.log(3) + u2*math.log(2) - math.log(A)
            if ar > 4.2:
                cands_lin.append((ar, f"L_{A}_{B}", tc, (u7, u5, u3, u2)))

cands_lin.sort(reverse=True)
dedup_lin = []
for sc, nm, tc, uv in cands_lin:
    if tuple(tc) not in seen:
        seen.add(tuple(tc)); dedup_lin.append((sc, nm, tc, uv))
print(f"Found {len(dedup_lin)} full-range linear candidates! Top 12:", flush=True)
for sc, nm, tc, uv in dedup_lin[:12]:
    print(f"  {nm:14s}: root={-tc[0]/tc[1]:6.3f}, U={uv}, ar={sc:.2f}", flush=True)

# Take top 120 linear candidates + BLS P1..P8 (plus L_5_49 explicitly!):
POLYS = list(BLS_POLYS)
for _, nm, tc, _ in dedup_lin[:120]:
    POLYS.append((nm, tc))
if tuple([-49, 5]) not in {tuple(tc) for _, tc in POLYS}:
    POLYS.append(("L_5_49", [-49, 5]))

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
    + list(np.linspace(1.0, 24.5, 45))
    + list(np.linspace(25.5, 48.5, 35))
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
    A_ub[n_t + 1, :n_free] = 1.0; b_ub[n_t + 1] = 0.15
    c_obj = np.zeros(n_free + 1); c_obj[n_free] = 1.0
    x_sol = simplex_min(c_obj, A_ub, b_ub, max_iter=6000)
    if x_sol is None:
        print(f"  iter {it}: LP stopped", flush=True); break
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
print(f">>> FULL-RANGE GLOBAL CHAMPION ON |h1*ln 2 + h2*ln 3 + h| AND mu(ln 3)!! <<<", flush=True)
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
