"""
Frontier Track 1 - Target 3e: Pure-NumPy Exact Simplex LP Minimax Optimizer on |h1*ln 2 + h2*ln 3 + h| & mu(ln 3)!
Solves the exact Chebyshev minimax LP over BLS (2018) P1..P8 + top newly discovered linear & quadratic
symmetrized polynomials!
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


def simplex_min(c, A_ub, b_ub, max_iter=2000, tol=1e-11):
    """
    Pure-NumPy Exact Two-Phase Revised/Tableau Simplex Solver for:
      minimize c^T x  subject to  A_ub x <= b_ub,  x >= 0!
    """
    m, n = A_ub.shape
    # Convert rows with b_ub < 0 by multiplying by -1 -> >= inequality -> artificial variable!
    # Standardize all rows as A x + s = b with b >= 0:
    #   If b_i >= 0: A_i x + s_i = b_i (s_i >= 0 is initial basic var!)
    #   If b_i < 0:  -A_i x - s_i + a_i = -b_i (a_i >= 0 is artificial basic var!)
    A = A_ub.copy().astype(np.float64)
    b = b_ub.copy().astype(np.float64)
    neg_rows = [i for i in range(m) if b[i] < -1e-15]
    n_art = len(neg_rows)
    # Columns: [x (n), s (m), art (n_art), rhs (1)]
    tot_vars = n + m + n_art
    T = np.zeros((m + 1, tot_vars + 1), dtype=np.float64)
    basis = [0] * m
    art_col = n + m
    for i in range(m):
        if b[i] >= -1e-15:
            T[i, :n] = A[i]
            T[i, n + i] = 1.0
            T[i, -1] = max(0.0, b[i])
            basis[i] = n + i
        else:
            T[i, :n] = -A[i]
            T[i, n + i] = -1.0
            T[i, art_col] = 1.0
            T[i, -1] = -b[i]
            basis[i] = art_col
            art_col += 1

    def run_simplex(T, basis, n_cols):
        for _ in range(max_iter):
            # Bland / most-negative reduced cost:
            rc = T[-1, :n_cols]
            j = int(np.argmin(rc))
            if rc[j] >= -tol:
                return True
            col = T[:m, j]
            mask = col > tol
            if not np.any(mask):
                return False  # unbounded
            ratios = np.where(mask, T[:m, -1] / np.where(mask, col, 1.0), np.inf)
            i = int(np.argmin(ratios))
            piv = T[i, j]
            T[i, :] /= piv
            # Vectorized pivot elimination:
            factors = T[:, j].copy()
            factors[i] = 0.0
            T -= np.outer(factors, T[i, :])
            basis[i] = j
        return False

    # Phase 1: minimize sum of artificial variables!
    if n_art > 0:
        T[-1, :] = 0.0
        for col_a in range(n + m, tot_vars):
            T[-1, col_a] = 1.0
        for i, bi in enumerate(basis):
            if bi >= n + m:
                T[-1, :] -= T[i, :]
        ok1 = run_simplex(T, basis, tot_vars)
        if not ok1 or T[-1, -1] < -1e-7:
            return None
        # Pivot out any remaining degenerate artificial basis vars:
        for i in range(m):
            if basis[i] >= n + m:
                for j in range(n + m):
                    if abs(T[i, j]) > 1e-9:
                        piv = T[i, j]
                        T[i, :] /= piv
                        factors = T[:, j].copy(); factors[i] = 0.0
                        T -= np.outer(factors, T[i, :])
                        basis[i] = j
                        break

    # Phase 2: minimize c^T x (drop artificial columns!):
    T2 = np.zeros((m + 1, n + m + 1), dtype=np.float64)
    T2[:m, :n + m] = T[:m, :n + m]
    T2[:m, -1] = T[:m, -1]
    T2[-1, :n] = c
    for i, bi in enumerate(basis):
        if bi < n + m and abs(T2[-1, bi]) > 0.0:
            T2[-1, :] -= T2[-1, bi] * T2[i, :]
    ok2 = run_simplex(T2, basis, n + m)
    if not ok2:
        return None
    x = np.zeros(n, dtype=np.float64)
    for i, bi in enumerate(basis):
        if bi < n:
            x[bi] = T2[i, -1]
    return x


# Curated pool: BLS P1..P8 + top linear & dual-root quadratic candidates from our scan (AND wider roots in [8..13] and [36..42])!
EXTRA_CANDS = [
    # Top linear candidates discovered in radar_4c:
    ("L_31_343",      [-343, 31]),
    ("L_83_875",      [-875, 83]),
    ("L_5_49",        [-49, 5]),
    ("L_109_1225",    [-1225, 109]),
    ("L_53_525",      [-525, 53]),
    ("L_197_2205",    [-2205, 197]),
    ("L_117_1225",    [-1225, 117]),
    ("L_13_133",      [-133, 13]),
    ("L_173_1925",    [-1925, 173]),
    ("L_51_539",      [-539, 51]),
    ("L_97_1225",     [-1225, 97]),
    ("L_33_1225",     [-1225, 33]),
    ("L_149_6125",    [-6125, 149]),
    ("L_31_1225",     [-1225, 31]),
    ("L_125_1225",    [-1225, 125]),  # wait gcd(125,1225)=25 -> 5t-49 already in!
    ("L_129_1225",    [-1225, 129]),
    ("L_105_1225",    [-1225, 105]),  # 3t-35 already in!
    ("L_101_1225",    [-1225, 101]),
    ("L_111_1225",    [-1225, 111]),
    ("L_115_1225",    [-1225, 115]),  # 23t-245
    ("L_23_245",      [-245, 23]),
    ("L_19_196",      [-196, 19]),
    ("L_29_294",      [-294, 29]),
    ("L_3_115",       [-115, 3]),     # root 38.33
    ("L_1_39",        [-39, 1]),      # root 39
    ("L_7_275",       [-275, 7]),
    ("L_16_625",      [-625, 16]),    # root 39.0625!
    ("L_31_1200",     [-1200, 31]),
    ("L_29_1127",     [-1127, 29]),
    # Top quadratic candidates discovered in radar_4c:
    ("Q_145_6986_60025",  [60025, -6986, 145]),
    ("Q_89_4610_40425",   [40425, -4610, 89]),
    ("Q_111_5450_42875",  [42875, -5450, 111]),
    ("Q_73_3690_30625",   [30625, -3690, 73]),
    ("Q_107_5030_42875",  [42875, -5030, 107]),
    ("Q_127_6110_47775",  [47775, -6110, 127]),
    ("Q_179_9226_77175",  [77175, -9226, 179]),
    ("Q_101_4910_40425",  [40425, -4910, 101]),
    ("Q_111_5710_47775",  [47775, -5710, 111]),
    ("Q_117_5810_48125",  [48125, -5810, 117]),
    ("Q_177_8498_69825",  [69825, -8498, 177]),
    ("Q_147_7230_56875",  [56875, -7230, 147]),
    ("Q_123_5558_42875",  [42875, -5558, 123]),
    ("Q_157_4186_25725",  [25725, -4186, 157]),
    ("Q_121_9282_79625",  [79625, -9282, 121]),
    ("Q_223_17038_145775",[145775, -17038, 223]),
    # Also try clean small-A quadratics with roots near (10.5, 38.9) & (9.83, 38.9) & (11.19, 38.9):
    ("Q_1_49_400",        [400, -49, 1]),
    ("Q_3_147_1225",      [1225, -147, 3]),
    ("Q_5_245_1960",      [1960, -245, 5]),
    ("Q_19_938_7350",     [7350, -938, 19]),
    ("Q_23_1134_8575",    [8575, -1134, 23]),
    ("Q_29_1442_12250",   [12250, -1442, 29]),
    ("Q_31_1526_12250",   [12250, -1526, 31]),
    ("Q_37_1834_14700",   [14700, -1834, 37]),
    ("Q_43_2142_17150",   [17150, -2142, 43]),
    ("Q_53_2646_22050",   [22050, -2646, 53]),
]

# Deduplicate (reduce by gcd!):
seen = {tuple(tc) for _, tc in BLS_POLYS}
POLYS = list(BLS_POLYS)
for nm, tc in EXTRA_CANDS:
    g = 0
    for c in tc: g = math.gcd(g, abs(c))
    tc_r = [c // g for c in tc]
    if tuple(tc_r) not in seen:
        seen.add(tuple(tc_r))
        POLYS.append((nm, tc_r))

K = len(POLYS)
UVS = [upsilon_vec(tc) for _, tc in POLYS]
DEGS = [len(tc) - 1 for _, tc in POLYS]
LN2 = math.log(2.0)

# Solve EXACT cutting-plane SLP minimax starting from BLS (2018)!
# Eliminate a_0, a_1, a_2 (P1, P2, P3) EXACTLY using deg=3, s7=2, s5=2!
# Free variables: y = [free_a[0..K-4] (>=0),  z_pos (>=0), z_neg (>=0)] where objective z = z_pos - z_neg!
# Wait: even simpler, shift z by +100 so z_shift = z + 100 >= 0!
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

# Start with initial cutting-plane set of t points (the 8 peaks of BLS + coarse grid of 50 points):
a_cur = np.zeros(K, dtype=np.float64)
a_cur[:8] = [0.499408, 0.499623, 0.497422, 0.000651, 0.000327, 0.000969, 0.001394, 0.000103]
r_cur = eval_minimax_exact(POLYS, a_cur)
print(f"Pool K={K} | BLS baseline: mu_lin = {r_cur['mu_lin']:.10f}, mu(ln 3) = {r_cur['mu_ln3']:.10f}", flush=True)

cut_ts = sorted(set(
    [p[0] for p in r_cur["pks1"] + r_cur["pks2"]]
    + list(np.linspace(8.8, 12.2, 35))
    + list(np.linspace(37.5, 40.5, 25))
))

for it in range(18):
    t3_c = r_cur["t3"]; mu_c = r_cur["mu_lin"]
    ts_arr = np.array(cut_ts, dtype=np.float64)
    n_t = len(ts_arr)
    # Build LP over variables x = [free_a (K-3), z_shift (1)] >= 0, with z = z_shift - 50!
    # Minimize z_shift s.t.:
    #   For each t_i: lam(free_a) + mu_c * (const(free_a) + log|g(t_i)|) - (z_shift - 50) <= 0
    #   And -ds3_v . free_a <= 0   (so s3 >= 1!)
    #   And a1, a2, a3 >= 0.05 (automatic near 0.5, add box free_a <= 0.05 to keep t3 close!)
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
    # Rows: n_t peak constraints + 1 s3 constraint + 1 total free_a cap (<= 0.05):
    A_ub = np.zeros((n_t + 2, n_free + 1), dtype=np.float64)
    b_ub = np.zeros(n_t + 2, dtype=np.float64)
    A_ub[:n_t, :n_free] = m_lam[None, :] + mu_c * M_t
    A_ub[:n_t, n_free] = -1.0
    b_ub[:n_t] = -(base_lam + mu_c * base_t) - 50.0  # wait: LHS - z_shift + 50 <= 0 => LHS - z_shift <= -50!
    # Wait: base_lam + mu_c * base_t is ~0 at BLS optimum, so z = LHS ~ 0 => z_shift = z + 50 ~ 50 >= 0!
    # Check: LHS - z_shift <= -50 <=> LHS <= z_shift - 50 = z! Wait: move base to RHS:
    #   (m_lam + mu_c*M_t).free - z_shift <= -(base_lam + mu_c*base_t) - 50!
    #   Since base ~ 0, RHS ~ -50, so at free=0, z_shift = 50 satisfies -50 <= -50! YES!
    A_ub[n_t, :n_free] = -ds3_v; b_ub[n_t] = 0.0
    A_ub[n_t + 1, :n_free] = 1.0; b_ub[n_t + 1] = 0.05

    c_obj = np.zeros(n_free + 1); c_obj[n_free] = 1.0
    x_sol = simplex_min(c_obj, A_ub, b_ub)
    if x_sol is None:
        print(f"  iter {it}: LP failed!", flush=True)
        break
    free_new = np.maximum(0.0, x_sol[:n_free])
    a1, a2, a3 = solve_a123(free_new)
    a_new = np.concatenate([[a1, a2, a3], free_new])
    r_new = eval_minimax_exact(POLYS, a_new)

    # Add ALL true peaks of a_new (and midpoint) to cut_ts!
    added = 0
    for r_chk in [r_new]:
        if r_chk is None: continue
        for tp, _ in r_chk["pks1"] + r_chk["pks2"]:
            if all(abs(tp - u) > 1e-6 for u in cut_ts):
                cut_ts.append(tp); added += 1
    cut_ts.sort()

    # Line search between a_cur and a_new to keep monotonic progress!
    best_ls = r_cur; best_a = a_cur
    for lam_ls in [1.0, 0.7, 0.5, 0.3, 0.15, 0.05]:
        a_try = (1.0 - lam_ls) * a_cur + lam_ls * a_new
        r_try = eval_minimax_exact(POLYS, a_try)
        if r_try is not None and r_try["mu_lin"] < best_ls["mu_lin"]:
            best_ls = r_try; best_a = a_try
    if best_ls["mu_lin"] < r_cur["mu_lin"] - 1e-11:
        a_cur = best_a; r_cur = best_ls
        print(f"  SLP iter {it:2d}: mu_lin = {r_cur['mu_lin']:.10f}, mu(ln 3) = {r_cur['mu_ln3']:.10f} (z_lp={x_sol[n_free]-50:+.3e}, +cuts={added}, active={int(np.sum(a_cur>1e-7))})", flush=True)
    else:
        print(f"  SLP iter {it:2d}: added {added} exact peak cuts (z_lp={x_sol[n_free]-50:+.3e}, r_new={r_new['mu_lin'] if r_new else None})", flush=True)
        if added == 0:
            break

print("\n" + "=" * 110, flush=True)
print(f">>> EXACT SLP MINIMAX CHAMPION ON |h1*ln 2 + h2*ln 3 + h| AND mu(ln 3)!! <<<", flush=True)
print(f"    |h1*ln 2 + h2*ln 3 + h| > H^{{-{r_cur['mu_lin']:.10f}}}  (vs BLS 2018: 4.116201!!)", flush=True)
print(f"    mu(ln 3) <= {r_cur['mu_ln3']:.10f}  (vs BLS 2018: 5.116201, Wu-Wang 2014: 5.1163051!!)", flush=True)
print(f"    Delta vs BLS (2018): {r_cur['mu_lin'] - 4.1162013085:+.10f}", flush=True)
print(f"    tau1={r_cur['tau1']:.9f}, tau2={r_cur['tau2']:.9f}, lam={r_cur['lam']:.9f}, alpha2={r_cur['alpha2']:.9f}", flush=True)
print("    Active polynomials:", flush=True)
for k, ((nm, tc), a) in enumerate(zip(POLYS, a_cur)):
    if a > 1e-8:
        print(f"      {nm:22s}: alpha = {a:.8f} | tc = {tc} | U = {UVS[k]}", flush=True)
print(f"Done in {time.perf_counter()-t0:.2f}s", flush=True)
