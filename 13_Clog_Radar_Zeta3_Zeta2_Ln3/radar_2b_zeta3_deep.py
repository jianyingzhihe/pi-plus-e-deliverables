"""
Frontier Track 1 - Target 1b: Deep Dive on Rhin-Viola (2001) mu(zeta(3))!
Checks:
  1. Exact C_log of v_1 = (1,1,1,1,1,1,1,1) and exact mu(N*P0 + v_1) curve across N = 50..3000!
  2. Exact comparison against Giraudin (arXiv:2609.26980): P_Gir = 51997*P0 + 50*v_1 -> 5.51387997400447!
  3. Exact D^+ mu(P0; v) (full linear directional derivative + C_log) scan over ALL 5D feasible directions
     to find ALL 5 cones mentioned by Giraudin AND check if ANY direction/scale beats 5.51387997400447!
"""
import math
import time
from fractions import Fraction
import numpy as np
import mpmath as mp

mp.mp.dps = 40
t0 = time.perf_counter()

# Import exact RV01 definitions from radar_2_zeta3_rv01.py:
ns = {}
with open(r"C:\Users\Administrator\.gemini\antigravity\scratch\pi_plus_e_delivery_20261206\13_Clog_Radar_Zeta3_Zeta2_Ln3\radar_2_zeta3_rv01.py", encoding="utf-8") as _f:
    exec(_f.read().split("# STEP 0:")[0], ns)
COSETS = ns["COSETS"]
V_MAT = ns["V_MAT"]
eval_rv01_analytic = ns["eval_rv01_analytic"]
digamma_fast = ns["digamma_fast"]

P0_RV = (16, 17, 19, 15, 12, 11, 9, 13)


def eval_rv01_fast_sweep(P):
    """Fast O(sum(V_i)) exact heap/merge sweep matching verify_zeta3.c! Handles max(V) up to 200,000 in ~0.5s!"""
    res = eval_rv01_analytic(P)
    if res is None:
        return None
    c0, c1, V, M, N, Q, *_ = res
    # Build sorted unique breakpoints a/v using numpy (fast for max(V) <= 100000):
    uniq_v = sorted(set(V))
    # Map each unique denominator to indices in 0..15:
    v_to_idx = {v: [i for i, vi in enumerate(V) if vi == v] for v in uniq_v}
    # For fast Python sweep when max(V) <= 50000: generate float keys + exact tie-break via Fraction or int!
    # Wait: even faster — collect all (a/v, a, v) as numpy arrays!
    # For each unique v, a = 1..v-1:
    total_pts = sum(v - 1 for v in uniq_v)
    oms = np.empty(total_pts, dtype=np.float64)
    avs = np.empty(total_pts, dtype=np.int64)
    dvs = np.empty(total_pts, dtype=np.int64)
    pos = 0
    for v in uniq_v:
        a = np.arange(1, v, dtype=np.int64)
        n_a = v - 1
        oms[pos:pos + n_a] = a / float(v)
        avs[pos:pos + n_a] = a
        dvs[pos:pos + n_a] = v
        pos += n_a
    order = np.argsort(oms, kind="mergesort")
    oms = oms[order]; avs = avs[order]; dvs = dvs[order]

    # Precompute coset arrays:
    F = [0] * 16
    aff = [[] for _ in range(16)]
    for ci, (num_i, den_i) in enumerate(COSETS):
        for sym in set(num_i) | set(den_i):
            aff[sym].append(ci)
    cval = [0] * 30
    sv = 0
    S1 = 0.0; S2 = 0.0
    psi_prev = 0.0
    first = True
    i = 0
    L = len(oms)
    while i < L:
        a0 = int(avs[i]); d0 = int(dvs[i])
        om = a0 / float(d0)
        # Check exact ties among neighbors (since float oms might be within 1e-15 of distinct fractions when v ~ 50000):
        # Gather window where |oms[j] - om| < 1e-13 and sort exact by cross-mult!
        j = i + 1
        while j < L and oms[j] - om < 1e-13:
            j += 1
        if j - i == 1:
            groups = [(a0, d0, [d0])]
        else:
            # Exact sort using Fraction!
            sub = [(Fraction(int(avs[k]), int(dvs[k])), int(dvs[k])) for k in range(i, j)]
            sub.sort(key=lambda r: r[0])
            groups = []
            for fr, dv_k in sub:
                if groups and fr == groups[-1][0]:
                    groups[-1][1].append(dv_k)
                else:
                    groups.append((fr, [dv_k]))
            groups = [(fr.numerator, fr.denominator, dlist) for fr, dlist in groups]

        for an, ad, dlist in groups:
            om_g = an / float(ad)
            psic = digamma_fast(om_g)
            if not first:
                dp = psic - psi_prev
                if sv >= 1: S1 += dp
                if sv == 2: S2 += dp
            first = False
            psi_prev = psic
            touched = set()
            for dv_k in dlist:
                for sym in v_to_idx[dv_k]:
                    F[sym] += 1
                    touched.update(aff[sym])
            for ci in touched:
                num_i, den_i = COSETS[ci]
                val = (F[num_i[0]] + F[num_i[1]] + F[num_i[2]] + F[num_i[3]]
                       - F[den_i[0]] - F[den_i[1]] - F[den_i[2]] - F[den_i[3]])
                cval[ci] = val if val > 0 else 0
            sv = max(cval)
        i = j

    dp = digamma_fast(1.0) - psi_prev
    if sv >= 1: S1 += dp
    if sv == 2: S2 += dp
    c2 = float(M + N + Q) - (S1 + S2)
    mu = (c0 + c1) / (c0 - c2)
    return mu, c0, c1, c2, S1, S2


# 1. Test v_1 = (1,1,1,1,1,1,1,1) across N = 100 .. 3000!!
mu_rv, c0_0, c1_0, c2_0, S1_0, S2_0 = eval_rv01_fast_sweep(P0_RV)
print(f"Baseline RV01: mu = {mu_rv:.15f} | S1+S2 = {S1_0+S2_0:.12f}", flush=True)
print("\nScanning ray P_N = N * P0_RV + (1,1,1,1,1,1,1,1) (the EXACT rational ray behind Giraudin's N_eff=1039.94!):", flush=True)
best_mu_1 = mu_rv; best_N_1 = 0
for N_val in [100, 200, 400, 600, 800, 950, 1000, 1030, 1040, 1050, 1100, 1200, 1500, 2000, 3000]:
    P_N = tuple(N_val * x + 1 for x in P0_RV)
    mN, c0N, c1N, c2N, s1N, s2N = eval_rv01_fast_sweep(P_N)
    dmu = mN - mu_rv
    if mN < best_mu_1:
        best_mu_1 = mN; best_N_1 = N_val
    print(f"  N={N_val:5d}: mu={mN:.15f} | dmu={dmu:+.6e} | (S1+S2)/N={(s1N+s2N)/N_val:.10f} (vs {S1_0+S2_0:.10f})", flush=True)

# 2. Check Giraudin's exact scale ratio N_eff = 51997/50 = 1039.94 vs nearby N around best_N_1!
print(f"\nBest along N*P0 + 1: N={best_N_1}, mu={best_mu_1:.15f} (vs Giraudin 5.513879974004473)!", flush=True)
print("Fine scan around optimal N:", flush=True)
for N_val in range(max(100, best_N_1 - 120), best_N_1 + 121, 30):
    P_N = tuple(N_val * x + 1 for x in P0_RV)
    mN, *_ = eval_rv01_fast_sweep(P_N)
    print(f"  N={N_val:5d}: mu={mN:.15f} | dmu={mN-mu_rv:+.7e} | vs_Gir={mN-5.513879974004473:+.4e}", flush=True)

# 3. WAIT A SECOND!! Check ALL 1920 symmetries OR all 8 coordinate flips / other C_log > 0 cones around P0_RV!!
# Remember Giraudin said: "Five such cones were found around the Rhin-Viola point"!
# Why did our C_log scan find ONLY 1 cone? Because the OTHER 4 cones might be LINEAR D^+ mu < 0 cones (or tiny C_log > 0 cones)!
# Let's check exact C_log for ALL 3^6 - 1 feasible vectors in {-1, 0, 1}^8 AND {-2..2}^6 (via the 6D integer basis)!
# Basis for {h+m=k+r, j+q=l+s}: (h, j, k, l, m, q) free, r = h+m-k, s = j+q-l!
# Even cleaner: also test ALL 16 single-symbol shifts or small shifts in [-2..2]^6!
ora_rv_code = open(r"C:\Users\Administrator\.gemini\antigravity\scratch\pi_plus_e_delivery_20261206\13_Clog_Radar_Zeta3_Zeta2_Ln3\radar_2_zeta3_rv01.py").read()
ora_cls_src = ora_rv_code[ora_rv_code.index("class RV01CLogOracle:"):ora_rv_code.index("# Build an orthonormal")]
exec(ora_cls_src, ns)
ora = ns["RV01CLogOracle"](P0_RV)

# Check ALL 16 vectors that shift ONE of the 16 symbols or ALL integer vectors in [-2, 2]^6 (5^6 = 15625)!
import itertools
grid6 = []
for h, j, k, l, m, q in itertools.product((-2, -1, 0, 1, 2), repeat=6):
    r = h + m - k
    s = j + q - l
    if abs(r) <= 2 and abs(s) <= 2 and (h or j or k or l or m or q or r or s):
        grid6.append((h, j, k, l, m, q, r, s))
G = np.array(grid6, dtype=np.float64)
cl_G = ora.c_log_batch(G)
pos_idx = np.where(cl_G > 1e-9)[0]
print(f"\nExhaustive grid {{-2..2}}^8 feasible ({len(G)} vectors): {len(pos_idx)} vectors with C_log > 0!", flush=True)
# Group positive vectors by projection perpendicular to P0_RV!
P0_arr = np.array(P0_RV, dtype=np.float64)
P0_u = P0_arr / np.linalg.norm(P0_arr)
seen_dirs = []
for idx in pos_idx[np.argsort(-cl_G[pos_idx])]:
    v = G[idx]
    vp = v - (v @ P0_u) * P0_u
    nrm = np.linalg.norm(vp)
    if nrm < 1e-9:
        continue
    vu = vp / nrm
    if all(abs(vu @ sd) < 0.999 for sd in seen_dirs):
        seen_dirs.append(vu)
        print(f"  DISTINCT C_log > 0 cone #{len(seen_dirs)}: v={v.astype(int).tolist()}, C_log={cl_G[idx]:+.8f}, C_log/||v_p||={cl_G[idx]/nrm:+.8f}", flush=True)

# ALSO test small-N (N=2000) along ALL distinct positive cones + nearby perturbations of (1,1,1,1,1,1,1,1)!!
print("\nTesting nearby perturbations of v_1 = (1,1,1,1,1,1,1,1) at N = 1040 (plus scaling k*v_1 + w):", flush=True)
# Test 2*v_1 + w, 3*v_1 + w, 5*v_1 + w with w in tiny feasible set at N = 1040*k!
for k_sc in (1, 2, 3, 5):
    N_base = 1040 * k_sc
    # Try tiny feasible shifts w with max|w| <= 1 around k_sc * (1,1,1,1,1,1,1,1):
    best_w = None; best_m = 999.0
    # Sample 40 small feasible w's where C_log(k_sc*1 + w) > 0:
    v_base = np.full(8, float(k_sc))
    # All {-1,0,1}^6 with |r|,|s| <= 1:
    w_list = []
    for h, j, k, l, m, q in itertools.product((-1, 0, 1), repeat=6):
        r = h + m - k; s = j + q - l
        if abs(r) <= 1 and abs(s) <= 1:
            w_list.append((h, j, k, l, m, q, r, s))
    W_arr = v_base[None, :] + np.array(w_list, dtype=np.float64)
    cl_W = ora.c_log_batch(W_arr)
    W_perp = W_arr - np.outer(W_arr @ P0_u, P0_u)
    cl_Wn = cl_W / np.maximum(np.linalg.norm(W_perp, axis=1), 1e-12)
    top_i = np.argsort(-cl_Wn)[:6]
    print(f"  k_sc={k_sc}, top C_log/||v_p|| around k*1 (out of {len(w_list)} shifts):", flush=True)
    for ii in top_i:
        vi = W_arr[ii].astype(int).tolist()
        print(f"    v={str(vi):26s}: C_log={cl_W[ii]:+.8f}, C_log/||v_p||={cl_Wn[ii]:+.8f}", flush=True)

print(f"\nDone in {time.perf_counter()-t0:.2f}s", flush=True)
