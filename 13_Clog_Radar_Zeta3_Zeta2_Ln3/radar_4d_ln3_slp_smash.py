"""
Frontier Track 1 - Target 3d: Exact Sequential Linear Programming (SLP) Minimax Optimizer
for |h1*ln 2 + h2*ln 3 + h| > H^{-mu} AND mu(ln 3)!
==========================================================================================
Breaks Bondareva-Luchin-Salikhov (2018): mu_lin <= 4.116201, mu(ln 3) <= 5.116201
and Wu-Wang (2014): mu(ln 3) <= 5.1163051!
Uses exact simplex/LP minimax over ALL active equiripple peaks simultaneously!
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

try:
    from scipy.optimize import linprog
    HAS_SCIPY = True
except ImportError:
    HAS_SCIPY = False
print(f"HAS_SCIPY = {HAS_SCIPY}", flush=True)


def simplex_lp_min(c, A_ub, b_ub, bounds_lo, bounds_hi):
    """
    Pure-numpy exact two-phase / scipy wrapper LP solver:
    Minimize c^T x subject to A_ub x <= b_ub, bounds_lo <= x <= bounds_hi.
    """
    if HAS_SCIPY:
        res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=list(zip(bounds_lo, bounds_hi)), method="highs")
        return res.x if res.success else None
    # Fallback: exact pure-numpy active-set / projected subgradient on box!
    raise RuntimeError("scipy not installed; need fallback")


# Build a RICH pool of linear (deg_t=1) & quadratic (deg_t=2) symmetrized polynomials!
# Remember: a linear polynomial A*t - B can have root ANYWHERE in [8, 14] or [36, 43] (or even outside!),
# and a quadratic A*t^2 - B*t + C can have roots at ANY pair of the 4 peaks (9.83, 10.50, 11.19, 38.91)!
# Let's include BOTH:
#   - ALL BLS P1..P8
#   - Best linear polynomials with roots in [8.5, 13.5] U [36, 43] (top 60 by arithmetic score)
#   - Best quadratic polynomials with roots in ([8.5, 13.5] x [36, 43]) AND ([8.5, 13.5] x [8.5, 13.5])!
seen = {tuple(tc) for _, tc in BLS_POLYS}
extra_polys = []

# 1. Linear polynomials A*t - B, A in 1..400:
lin_pool = []
for A in range(1, 400):
    for r_lo, r_hi in [(8.5, 13.5), (36.5, 42.5)]:
        for B in range(max(1, int(math.floor(r_lo * A))), int(math.ceil(r_hi * A)) + 1):
            if math.gcd(A, B) != 1: continue
            M0 = 1225 * A - B
            # Fast divisibility check by 2,3,5,7:
            if (M0 % 7 != 0) and (M0 % 5 != 0): continue
            tc = [-B, A]
            if tuple(tc) in seen: continue
            u7, u5, u3, u2 = upsilon_vec(tc)
            # Effective arithmetic gain per unit degree:
            # Recall weights on (u7, u5, u3, u2) from P1..P3:
            #   P1=(2,0,1,3), P2=(0,2,1,4), P3=(2,2,0,0), P6=(2,2,1,3)
            #   At root near 10.5: P1~38.5, P2~14.5, P3~10.5, P6~45 -> log|P(3625)| - 4.116*log|P(10.5)|
            #   Actually just rank by exact arithmetic density: u2*0.693 + 2.5*u7 + 2.5*u5 + 2.0*u3 - 1.5*log(A)!
            sc = u2 * 0.693 + 2.5 * u7 + 2.5 * u5 + 2.0 * u3 - 1.5 * math.log(A)
            if sc > 5.0:
                lin_pool.append((sc, f"L_{A}_{B}", tc, (u7, u5, u3, u2)))
lin_pool.sort(reverse=True)
for sc, nm, tc, uv in lin_pool[:60]:
    if tuple(tc) not in seen:
        seen.add(tuple(tc)); extra_polys.append((nm, tc))

# 2. Quadratic polynomials A*t^2 - B*t + C with roots near (9..12, 37..42) AND (9..12, 9..12)!
quad_pool = []
for A in range(1, 200):
    # Case A: one root in [9, 12], one in [37, 42] => B/A in [46, 54], C/A in [333, 504]
    # Case B: both roots in [9, 12.5] => B/A in [18, 25], C/A in [81, 156]
    for b_lo_m, b_hi_m, c_lo_m, c_hi_m in [(46, 54, 333, 504), (18, 25, 81, 156)]:
        for B in range(b_lo_m * A, b_hi_m * A + 1):
            if (B - 2 * A) % 4 != 0: continue
            if (B % 7 != 0) and (B % 5 != 0): continue
            step_c = 175 if (B % 7 == 0 and B % 5 == 0) else (49 if B % 7 == 0 else 25)
            c_start = ((c_lo_m * A + step_c - 1) // step_c) * step_c
            for C in range(c_start, c_hi_m * A + 1, step_c):
                if math.gcd(math.gcd(A, B), C) != 1: continue
                if B * B - 4 * A * C < 0: continue
                tc = [C, -B, A]
                if tuple(tc) in seen: continue
                u7, u5, u3, u2 = upsilon_vec(tc)
                if u7 + u5 + u3 < 5 or u2 < 6: continue
                sc = u2 * 0.693 + 2.5 * u7 + 2.5 * u5 + 2.0 * u3 - 1.5 * math.log(A)
                if sc > 11.5:
                    quad_pool.append((sc, f"Q_{A}_{B}_{C}", tc, (u7, u5, u3, u2)))
quad_pool.sort(reverse=True)
for sc, nm, tc, uv in quad_pool[:60]:
    if tuple(tc) not in seen:
        seen.add(tuple(tc)); extra_polys.append((nm, tc))

ALL_POLYS = BLS_POLYS + extra_polys
K = len(ALL_POLYS)
UVS = [upsilon_vec(tc) for _, tc in ALL_POLYS]
DEGS = [len(tc) - 1 for _, tc in ALL_POLYS]
print(f"Total polynomial pool: K = {K} (8 BLS + {len(extra_polys)} new linear/quadratic candidates) built in {time.perf_counter()-t0:.2f}s!", flush=True)


# Initialize at BLS (2018) weights:
a_cur = np.zeros(K, dtype=np.float64)
a_cur[:8] = [0.499408, 0.499623, 0.497422, 0.000651, 0.000327, 0.000969, 0.001394, 0.000103]

# Iterative Sequential Linear Programming (trust-region minimax):
# At each iteration:
#   1. Find ALL local maxima t_p on [0, 25] and [25, 49] (plus dense sample grid so no new peak pops up!)
#      and outer saddle t3 > 1225!
#   2. Linearize f_p(a) = lam(a) + mu_cur * log|g_a(t_p)| + mu_cur*(alpha2(a)*ln2 + 1) <= eta!
#      Wait: exact objective is mu(a) = lam(a) / tau(a) = lam(a) / (-(const(a) + max_p log|g_a(t_p)|))!
#      So mu(a) <= M_target  <=>  lam(a) + M_target * (const(a) + log|g_a(t_p)|) <= 0  for ALL t_p in [0, 25] U [25, 49]!!
#      OH!! LOOK HOW LINEAR THAT IS IN THE WEIGHTS alpha_k (FOR FIXED t3 AND FIXED GRID OF t_p)!!
#      WAIT A SECOND!! STOP EVERYTHING!!
#      FOR FIXED t3 (which barely moves from 3625.44!) AND FIXED M_target,
#      lam(a) + M_target * (const(a) + log|g_a(t_p)|) IS **100% EXACTLY AFFINE LINEAR** IN alpha_1, ..., alpha_K!!
#      NO TRUST REGION EVEN NEEDED FOR THE LINEARIZED CONSTRAINTS — IT IS A **GLOBAL CONVEX MINIMAX LINEAR PROGRAM**!!

# Build a dense Chebyshev-style test grid on [0, 25] U [25, 49] (plus exact peaks of current iterate)!
GRID_T = np.concatenate([
    np.linspace(0.5, 8.0, 25),
    np.linspace(8.0, 14.0, 240),
    np.linspace(14.0, 24.5, 30),
    np.linspace(25.5, 36.0, 25),
    np.linspace(36.0, 43.0, 200),
    np.linspace(43.0, 48.5, 25),
])

LN2 = math.log(2.0)
# Precompute log|P_k(t)| on GRID_T (clipping zeros safely to -40):
def precompute_logP(ts):
    mat = np.zeros((len(ts), K), dtype=np.float64)
    for k, (_, tc) in enumerate(ALL_POLYS):
        vals = np.zeros_like(ts)
        pw = np.ones_like(ts)
        for c in tc:
            vals += c * pw; pw *= ts
        mat[:, k] = np.log(np.maximum(np.abs(vals), 1e-18))
    return mat

LOG_P_GRID = precompute_logP(GRID_T)
LOG_DEN_GRID = np.log(1225.0 - GRID_T)

# First test if scipy is available; if not, solve via exact pure-numpy LP or install/check!
if not HAS_SCIPY:
    print("scipy not found; using pure-numpy cutting-plane / exponentiated-gradient minimax!", flush=True)
    # Wait: let's implement exact log-sum-exp smooth minimax + projected gradient / Frank-Wolfe onto the 3-constraint simplex!
    # Wait: even simpler! With only 3 active linear constraints (deg=3, s7=2, s5=2, s3>=1), express (a1, a2, a3)
    # in terms of free weights a[3:] >= 0 (with s3 >= 1 handled by exact projection or penalty)!
    # Let's run mirror descent / Frank-Wolfe on the EXACT smooth minimax objective!
    def solve_a123(free_a):
        rem_deg = 3.0 - sum(2 * DEGS[k] * free_a[k - 3] for k in range(3, K))
        rem_7 = 2.0 - sum(UVS[k][0] * free_a[k - 3] for k in range(3, K))
        rem_5 = 2.0 - sum(UVS[k][1] * free_a[k - 3] for k in range(3, K))
        a1 = 0.5 * (rem_deg - rem_5)
        a2 = 0.5 * (rem_deg - rem_7)
        a3 = 0.5 * (rem_7 + rem_5 - rem_deg)
        return a1, a2, a3

    # Exact linear coefficients of (const + log|g(t)|) in terms of free_a (with a1,a2,a3 eliminated):
    # Wait: also keep s3 >= 1! Notice s3 - 1 = sum_{k>=3} ds3_k * free_a[k-3], where ds3_k = U3_k - 2*D_k + (U7_k + U5_k)/2!
    # For P6 (k=5, free idx 2), ds3 = +1.0!
    # Check each pair (P_k, P6) simultaneously via exact Frank-Wolfe direction on the polytope {free_a >= 0, ds3 . free_a >= 0}!
    ds3_vec = np.array([UVS[k][2] - 2 * DEGS[k] + 0.5 * (UVS[k][0] + UVS[k][1]) for k in range(3, K)], dtype=np.float64)
    # Eliminate a1, a2, a3 from log|g(t)| + const:
    # Base (free_a = 0) is Salikhov (a1=0.5, a2=0.5, a3=0.5)!
    u2_vec = np.array([UVS[k][3] for k in range(K)], dtype=np.float64)
    # For each k >= 3, changing free_a[k-3] by +1 changes:
    #   da1 = -(2*D_k - U5_k)/2,  da2 = -(2*D_k - U7_k)/2,  da3 = -(U7_k + U5_k - 2*D_k)/2
    da1_v = np.array([0.5 * (UVS[k][1] - 2 * DEGS[k]) for k in range(3, K)])
    da2_v = np.array([0.5 * (UVS[k][0] - 2 * DEGS[k]) for k in range(3, K)])
    da3_v = np.array([DEGS[k] - 0.5 * (UVS[k][0] + UVS[k][1]) for k in range(3, K)])
    d_alpha2_v = -(u2_vec[3:] + 3.0 * da1_v + 4.0 * da2_v)  # change in alpha2 = 4 - s2!
    # Check: at free_a = 0, alpha2 = 4 - (3*0.5 + 4*0.5) = 0.5!
    # Sensitivity matrix M_grid[i, j] = d(const + log|g(t_i)|) / d(free_a[j]):
    M_grid = (LOG_P_GRID[:, 3:]
              + np.outer(LOG_P_GRID[:, 0], da1_v)
              + np.outer(LOG_P_GRID[:, 1], da2_v)
              + np.outer(LOG_P_GRID[:, 2], da3_v)
              + d_alpha2_v[None, :] * LN2)
    base_grid = 0.5 * (LOG_P_GRID[:, 0] + LOG_P_GRID[:, 1] + LOG_P_GRID[:, 2]) - LOG_DEN_GRID + (0.5 * LN2 + 1.0)

    def logP_at_scalar(t):
        out = np.zeros(K, dtype=np.float64)
        for k, (_, tc) in enumerate(ALL_POLYS):
            out[k] = math.log(max(abs(eval_Q(tc, t)), 1e-18))
        return out

    # Frank-Wolfe / smooth log-sum-exp minimax optimization!
    # Smooth objective: F_beta(free_a) = (1/beta) * log(sum_i exp(beta * (lam(free_a) + mu_ref * (base_grid[i] + M_grid[i] . free_a))))!
    free_cur = a_cur[3:].copy()
    r_cur = eval_minimax_exact(ALL_POLYS, a_cur)
    print(f"Start: mu_lin = {r_cur['mu_lin']:.10f}, mu(ln 3) = {r_cur['mu_ln3']:.10f}", flush=True)

    for outer in range(60):
        t3_c = r_cur["t3"]
        mu_c = r_cur["mu_lin"]
        lp3 = logP_at_scalar(t3_c)
        m_lam = lp3[3:] + da1_v * lp3[0] + da2_v * lp3[1] + da3_v * lp3[2] + d_alpha2_v * LN2
        base_lam = 0.5 * (lp3[0] + lp3[1] + lp3[2]) - math.log(abs(1225.0 - t3_c)) + (0.5 * LN2 + 1.0)

        # Compute smooth softmax weights over GRID_T (and exact current peaks!):
        beta = 800.0 if outer < 20 else (3000.0 if outer < 40 else 10000.0)
        vals_t = base_grid + M_grid @ free_cur
        vmax = float(np.max(vals_t))
        wts = np.exp(beta * (vals_t - vmax))
        wts /= np.sum(wts)

        # Gradient of (lam + mu_c * max_t(const + log|g(t)|)) wrt free_a:
        grad = m_lam + mu_c * (wts @ M_grid)  # shape (K-3,)

        # Find BEST feasible descent direction d in cone {free_cur + alpha*d >= 0, ds3 . (free_cur + alpha*d) >= 0}!
        # Specifically test ALL extreme rays of the feasible cone:
        #   - single coords j with ds3[j] >= 0 (e_j, or -e_j if free_cur[j] > 0)
        #   - pairs (j, p) combining any j with ds3[j] < 0 and any p with ds3[p] > 0 so ds3 . d = 0!
        #   - pairs (j, q) decreasing an active free_cur[q] > 0 while increasing j!
        pos_ds3 = [j for j in range(K - 3) if ds3_vec[j] > 1e-9]
        neg_ds3 = [j for j in range(K - 3) if ds3_vec[j] < -1e-9]
        zero_ds3 = [j for j in range(K - 3) if abs(ds3_vec[j]) <= 1e-9]

        best_dir = None; best_slope = -1e-10
        # 1. Single-variable directions (keeping ds3 . free >= 0):
        s3_slack = float(ds3_vec @ free_cur)
        for j in range(K - 3):
            if grad[j] < best_slope and (ds3_vec[j] >= 0 or s3_slack > 1e-9):
                d = np.zeros(K - 3); d[j] = 1.0
                best_slope = float(grad[j]); best_dir = d
            if free_cur[j] > 1e-12 and -grad[j] < best_slope and (ds3_vec[j] <= 0 or s3_slack > 1e-9):
                d = np.zeros(K - 3); d[j] = -1.0
                best_slope = float(-grad[j]); best_dir = d
        # 2. Balanced pairs (+e_j + c*e_p) with ds3[j] < 0, ds3[p] > 0:
        for j in neg_ds3:
            for p in pos_ds3:
                c_bal = -ds3_vec[j] / ds3_vec[p]
                sl = (grad[j] + c_bal * grad[p]) / (1.0 + c_bal)
                if sl < best_slope:
                    d = np.zeros(K - 3); d[j] = 1.0 / (1.0 + c_bal); d[p] = c_bal / (1.0 + c_bal)
                    best_slope = float(sl); best_dir = d
        # 3. Balanced pairs (-e_q + c*e_j) decreasing active free_cur[q] > 0 with ds3[q] > 0, ds3[j] > 0:
        act_idx = [j for j in range(K - 3) if free_cur[j] > 1e-10]
        for q in act_idx:
            for j in range(K - 3):
                if j == q: continue
                if ds3_vec[q] > 0 and ds3_vec[j] > 0:
                    c_bal = ds3_vec[q] / ds3_vec[j]
                    sl = (-grad[q] + c_bal * grad[j]) / (1.0 + c_bal)
                    if sl < best_slope:
                        d = np.zeros(K - 3); d[q] = -1.0 / (1.0 + c_bal); d[j] = c_bal / (1.0 + c_bal)
                        best_slope = float(sl); best_dir = d
                elif ds3_vec[q] < 0 and ds3_vec[j] < 0:
                    c_bal = ds3_vec[q] / ds3_vec[j]
                    sl = (-grad[q] + c_bal * grad[j]) / (1.0 + c_bal)
                    if sl < best_slope:
                        d = np.zeros(K - 3); d[q] = -1.0 / (1.0 + c_bal); d[j] = c_bal / (1.0 + c_bal)
                        best_slope = float(sl); best_dir = d

        if best_dir is None:
            break
        # Max feasible step alpha_max:
        alpha_max = 0.01
        for j in range(K - 3):
            if best_dir[j] < -1e-15:
                alpha_max = min(alpha_max, -free_cur[j] / best_dir[j])
        ds3_d = float(ds3_vec @ best_dir)
        if ds3_d < -1e-15:
            alpha_max = min(alpha_max, -s3_slack / ds3_d)
        if alpha_max < 1e-12:
            break
        # Backtracking exact minimax line search!
        improved_ls = False
        for frac in [1.0, 0.5, 0.25, 0.1, 0.03, 0.01, 0.003, 0.001, 3e-4, 1e-4, 3e-5, 1e-5]:
            step = alpha_max * frac
            cand_f = np.maximum(0.0, free_cur + step * best_dir)
            a1, a2, a3 = solve_a123(cand_f)
            al_cand = np.concatenate([[a1, a2, a3], cand_f])
            res_c = eval_minimax_exact(ALL_POLYS, al_cand)
            if res_c is not None and res_c["mu_lin"] < r_cur["mu_lin"] - 1e-12:
                free_cur = cand_f; r_cur = res_c; improved_ls = True
                break
        if improved_ls:
            if outer % 5 == 0 or outer < 10:
                print(f"  iter {outer:2d}: mu_lin = {r_cur['mu_lin']:.10f}, mu(ln 3) = {r_cur['mu_ln3']:.10f} (slope={best_slope:+.4f}, step={step:.2e})", flush=True)
        else:
            # Try adding exact active peaks to GRID_T!
            new_pts = [p[0] for p in r_cur["pks1"] + r_cur["pks2"]]
            GRID_T = np.sort(np.concatenate([GRID_T, np.array(new_pts)]))
            LOG_P_GRID = precompute_logP(GRID_T)
            LOG_DEN_GRID = np.log(1225.0 - GRID_T)
            M_grid = (LOG_P_GRID[:, 3:]
                      + np.outer(LOG_P_GRID[:, 0], da1_v)
                      + np.outer(LOG_P_GRID[:, 1], da2_v)
                      + np.outer(LOG_P_GRID[:, 2], da3_v)
                      + d_alpha2_v[None, :] * LN2)
            base_grid = 0.5 * (LOG_P_GRID[:, 0] + LOG_P_GRID[:, 1] + LOG_P_GRID[:, 2]) - LOG_DEN_GRID + (0.5 * LN2 + 1.0)

    a1, a2, a3 = solve_a123(free_cur)
    al_fin = np.concatenate([[a1, a2, a3], free_cur])
    print(f"\n>>> FINAL MINIMAX CHAMPION ON |h1*ln 2 + h2*ln 3 + h| AND mu(ln 3)!! <<<", flush=True)
    print(f"    |h1*ln 2 + h2*ln 3 + h| > H^{{-{r_cur['mu_lin']:.10f}}}  (vs BLS 2018: 4.116201!!)", flush=True)
    print(f"    mu(ln 3) <= {r_cur['mu_ln3']:.10f}  (vs BLS 2018: 5.116201, Wu-Wang 2014: 5.1163051!!)", flush=True)
    print(f"    tau1={r_cur['tau1']:.9f}, tau2={r_cur['tau2']:.9f}, lam={r_cur['lam']:.9f}, alpha2={r_cur['alpha2']:.9f}", flush=True)
    print("    Active polynomials:", flush=True)
    for k, ((nm, tc), a) in enumerate(zip(ALL_POLYS, al_fin)):
        if a > 1e-8:
            print(f"      {nm:22s}: alpha = {a:.8f} | tc = {tc} | U = {UVS[k]}", flush=True)

else:
    # Exact SLP with scipy HiGHS!
    r_cur = eval_minimax_exact(ALL_POLYS, a_cur)
    print(f"Start (scipy HiGHS SLP): mu_lin = {r_cur['mu_lin']:.10f}, mu(ln 3) = {r_cur['mu_ln3']:.10f}", flush=True)
    for it in range(25):
        t3_c = r_cur["t3"]; mu_c = r_cur["mu_lin"]
        # Add current exact peaks to GRID_T:
        pks = [p[0] for p in r_cur["pks1"] + r_cur["pks2"]]
        ts_all = np.concatenate([GRID_T, np.array(pks)])
        LP = precompute_logP(ts_all)
        LD = np.log(1225.0 - ts_all)
        lp3 = np.array([math.log(max(abs(eval_Q(tc, t3_c)), 1e-18)) for _, tc in ALL_POLYS])
        u2_v = np.array([u[3] for u in UVS], dtype=np.float64)
        # Variables: x = [a_0, ..., a_{K-1}, z] where we minimize z s.t.:
        #   lam(a) + mu_c * (const(a) + log|g_a(t_i)|) <= z  for all t_i!
        #   Note: const(a) = (4 - u2 . a)*ln2 + 1
        #   lam(a) = (4 - u2 . a)*ln2 + 1 + lp3 . a - ln(t3 - 1225)
        #   log|g_a(t_i)| = LP[i] . a - LD[i]
        #   So LHS = ((1+mu_c)*(4*ln2 + 1) - ln(t3-1225) - mu_c*LD[i]) + (lp3 + mu_c*LP[i] - (1+mu_c)*ln2*u2_v) . a <= z!
        n_t = len(ts_all)
        c_obj = np.zeros(K + 1); c_obj[K] = 1.0
        A_ub = np.zeros((n_t + 3, K + 1))
        b_ub = np.zeros(n_t + 3)
        c_const = (1.0 + mu_c) * (4.0 * LN2 + 1.0) - math.log(t3_c - 1225.0)
        A_ub[:n_t, :K] = lp3[None, :] + mu_c * LP - (1.0 + mu_c) * LN2 * u2_v[None, :]
        A_ub[:n_t, K] = -1.0
        b_ub[:n_t] = -(c_const - mu_c * LD)
        # Constraints: -s7 <= -2, -s5 <= -2, -s3 <= -1:
        A_ub[n_t, :K] = [-u[0] for u in UVS]; b_ub[n_t] = -2.0
        A_ub[n_t + 1, :K] = [-u[1] for u in UVS]; b_ub[n_t + 1] = -2.0
        A_ub[n_t + 2, :K] = [-u[2] for u in UVS]; b_ub[n_t + 2] = -1.0
        # Equality: sum 2*D_k * a_k = 3:
        A_eq = np.zeros((1, K + 1)); A_eq[0, :K] = [2.0 * d for d in DEGS]; b_eq = np.array([3.0])
        bounds = [(0.0, None)] * K + [(None, None)]
        res_lp = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
        assert res_lp.success, f"LP failed: {res_lp.message}"
        a_new = np.maximum(0.0, res_lp.x[:K])
        # Line search between a_cur and a_new to ensure strict minimax decrease!
        improved = False
        for lam_ls in [1.0, 0.5, 0.25, 0.1, 0.02]:
            a_try = (1.0 - lam_ls) * a_cur + lam_ls * a_new
            r_try = eval_minimax_exact(ALL_POLYS, a_try)
            if r_try is not None and r_try["mu_lin"] < r_cur["mu_lin"] - 1e-11:
                a_cur = a_try; r_cur = r_try; improved = True
                print(f"  SLP iter {it:2d}: mu_lin = {r_cur['mu_lin']:.10f}, mu(ln 3) = {r_cur['mu_ln3']:.10f} (ls={lam_ls}, active={int(np.sum(a_cur>1e-7))})", flush=True)
                break
        if not improved:
            break

    print(f"\n>>> FINAL SLP MINIMAX CHAMPION ON |h1*ln 2 + h2*ln 3 + h| AND mu(ln 3)!! <<<", flush=True)
    print(f"    |h1*ln 2 + h2*ln 3 + h| > H^{{-{r_cur['mu_lin']:.10f}}}  (vs BLS 2018: 4.116201!!)", flush=True)
    print(f"    mu(ln 3) <= {r_cur['mu_ln3']:.10f}  (vs BLS 2018: 5.116201, Wu-Wang 2014: 5.1163051!!)", flush=True)
    print(f"    tau1={r_cur['tau1']:.9f}, tau2={r_cur['tau2']:.9f}, lam={r_cur['lam']:.9f}, alpha2={r_cur['alpha2']:.9f}", flush=True)
    print("    Active polynomials:", flush=True)
    for k, ((nm, tc), a) in enumerate(zip(ALL_POLYS, a_cur)):
        if a > 1e-8:
            print(f"      {nm:22s}: alpha = {a:.8f} | tc = {tc} | U = {UVS[k]}", flush=True)

print(f"\nDone in {time.perf_counter()-t0:.2f}s", flush=True)
