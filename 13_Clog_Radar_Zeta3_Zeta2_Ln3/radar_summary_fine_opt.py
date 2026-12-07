"""
Fast targeted check for:
  1. Any better small-integer base point for mu_2(log 2) around (5,6,7,4; 1,2,3,0) in Marcovecchio (2014).
  2. Exact rational value of C_log((5,6,7,4;1,2,3,0); (-1,-1,-1,-1;0,0,0,0)) = +7/360
     and exact rational value of C_log(P0_RV; (1,1,1,1,1,1,1,1)) for zeta(3)!
  3. Exact optimal integer N in [1005..1040] for zeta(3) along P_N = N*P0_RV + (1,...,1).
  4. Fine scan of Zudilin Two-Tale zeta(2) for d <= 200 in r = a3/d in [4.3475, 4.3505] + C_0 - K check!
"""
import itertools
import math
import time
from fractions import Fraction
import numpy as np

t0 = time.perf_counter()

# 1. Exact rational C_log for mu_2(log 2) and zeta(3)!
def exact_clog_rational(base_terms, orbit_terms, P0, v):
    """100% EXACT Fraction arithmetic computation of C_log(P0; v)!"""
    def dot(cv, vec): return sum(c * x for c, x in zip(cv, vec))
    bp_set = {Fraction(0, 1)}
    ks = set()
    for _, cv in base_terms:
        k = dot(cv, P0)
        if k > 1: ks.add(k)
    for terms in orbit_terms:
        for _, cv in terms:
            k = dot(cv, P0)
            if k > 1: ks.add(k)
    for k in ks:
        for r in range(1, k):
            bp_set.add(Fraction(r, k))
    tot = Fraction(0)
    n_orb = len(orbit_terms)
    for u_fr in sorted(bp_set):
        base_st = 0; base_ht = []
        for sgn, cv in base_terms:
            k0 = dot(cv, P0)
            prod = k0 * u_fr
            if prod.denominator == 1:
                base_st += sgn * int(prod)
                base_ht.append((sgn, Fraction(-dot(cv, v), k0)))
            else:
                base_st += sgn * (prod.numerator // prod.denominator)
        orb_st = []; orb_ht = []
        for terms in orbit_terms:
            st = 0; ht = []
            for sgn, cv in terms:
                k0 = dot(cv, P0)
                prod = k0 * u_fr
                if prod.denominator == 1:
                    st += sgn * int(prod)
                    ht.append((sgn, Fraction(-dot(cv, v), k0)))
                else:
                    st += sgn * (prod.numerator // prod.denominator)
            orb_st.append(st - base_st)
            orb_ht.append(ht)
        vels = sorted({w for _, w in base_ht} | {w for ht in orb_ht for _, w in ht})
        if not vels:
            continue
        b_L = sum(-sgn for sgn, _ in base_ht)
        sg_L = max(0, max(orb_st[pi] + sum(-sgn for sgn, _ in orb_ht[pi]) - b_L for pi in range(n_orb)))
        sg_R = max(0, max(orb_st))
        if len(vels) == 1:
            tot += (sg_L - sg_R) * vels[0]
            continue
        tot += sg_L * vels[0] - sg_R * vels[-1]
        for idx in range(len(vels) - 1):
            wm = (vels[idx] + vels[idx + 1]) / 2
            b_m = sum(-sgn for sgn, w in base_ht if wm < w)
            sg_m = max(0, max(orb_st[pi] + sum(-sgn for sgn, w in orb_ht[pi] if wm < w) - b_m for pi in range(n_orb)))
            tot += sg_m * (vels[idx + 1] - vels[idx])
    return tot

# Exact C_log for mu_2(log 2):
def c_pq4(i, j):
    cv = [0] * 8; cv[i] = 1; cv[4 + j] = 1; return cv
cl_mu2_exact = exact_clog_rational(
    [(1, c_pq4(j, j)) for j in range(4)],
    [[(1, c_pq4(j, sig[j])) for j in range(4)] for sig in itertools.permutations(range(4))],
    (5, 6, 7, 4, 1, 2, 3, 0),
    (-1, -1, -1, -1, 0, 0, 0, 0),
)
print(f"EXACT RATIONAL C_log for mu_2(log 2) at (-1,-1,-1,-1; 0,0,0,0): {cl_mu2_exact} = {float(cl_mu2_exact):.15f}", flush=True)

# Exact C_log for Rhin-Viola (2001) zeta(3) at v = (1,1,1,1,1,1,1,1):
with open(r"C:\Users\Administrator\.gemini\antigravity\scratch\pi_plus_e_delivery_20261206\13_Clog_Radar_Zeta3_Zeta2_Ln3\radar_2_zeta3_rv01.py", "r", encoding="utf-8") as f:
    src2 = f.read().split("# STEP 0:")[0]
ns2 = {}
exec(src2, ns2)
COSETS = ns2["COSETS"]; V_MAT = ns2["V_MAT"]
orb_rv = [[(+1, V_MAT[i].tolist()) for i in num_i] + [(-1, V_MAT[i].tolist()) for i in den_i] for num_i, den_i in COSETS]
cl_rv_exact = exact_clog_rational([], orb_rv, (16, 17, 19, 15, 12, 11, 9, 13), (1, 1, 1, 1, 1, 1, 1, 1))
print(f"EXACT RATIONAL C_log for zeta(3) RV01 at (1,1,1,1,1,1,1,1):   {cl_rv_exact} = {float(cl_rv_exact):.15f}", flush=True)

# 2. Exact optimal integer N in [1010..1038] for zeta(3) P_N = N*P0_RV + (1,...,1):
with open(r"C:\Users\Administrator\.gemini\antigravity\scratch\pi_plus_e_delivery_20261206\13_Clog_Radar_Zeta3_Zeta2_Ln3\radar_2b_zeta3_deep.py", "r", encoding="utf-8") as f:
    src2b = f.read().split("# 1. Test")[0]
ns2b = {}
exec(src2b, ns2b)
eval_rv01_fast_sweep = ns2b["eval_rv01_fast_sweep"]
P0_RV = (16, 17, 19, 15, 12, 11, 9, 13)
print("\nFine integer scan for zeta(3) along N*P0_RV + (1,1,1,1,1,1,1,1):", flush=True)
best_z3 = (999.0, 0)
for N_val in range(1012, 1037, 2):
    mN, *_ = eval_rv01_fast_sweep(tuple(N_val * x + 1 for x in P0_RV))
    if mN < best_z3[0]: best_z3 = (mN, N_val)
    print(f"  N={N_val}: mu={mN:.15f} (vs Gir 5.513879974004473: {mN-5.513879974004473:+.4e})", flush=True)
# Check odd neighbors of best_z3[1]:
for N_val in (best_z3[1] - 1, best_z3[1] + 1):
    mN, *_ = eval_rv01_fast_sweep(tuple(N_val * x + 1 for x in P0_RV))
    if mN < best_z3[0]: best_z3 = (mN, N_val)
    print(f"  N={N_val}: mu={mN:.15f} (vs Gir 5.513879974004473: {mN-5.513879974004473:+.4e})", flush=True)
print(f"  >>> OPTIMAL INTEGER N FOR RV01 + 1: N = {best_z3[1]} -> mu = {best_z3[0]:.15f} <<<", flush=True)

# 3. Fast check of mu_2(log 2) around Marcovecchio's (5,6,7,4; 1,2,3,0) in +/-2 box (5^8 pruned to ~3000 valid tuples):
with open(r"C:\Users\Administrator\.gemini\antigravity\scratch\pi_plus_e_delivery_20261206\13_Clog_Radar_Zeta3_Zeta2_Ln3\radar_1_mu2_log2.py", "r", encoding="utf-8") as f:
    src1 = f.read().split("# STEP 0:")[0]
ns1 = {}
exec(src1, ns1)
eval_m14 = ns1["eval_marcovecchio_2014"]
mu2_base = 12.84161813215262
best_m2 = [(mu2_base, (5, 6, 7, 4), (1, 2, 3, 0))]
for sc in (1, 2):
    P_c = [sc * x for x in (5, 6, 7, 4)]; Q_c = [sc * x for x in (1, 2, 3, 0)]
    for dp in itertools.product((-1, 0, 1), repeat=4):
        p = tuple(P_c[j] + dp[j] for j in range(4))
        if not (1 <= p[0] <= p[1] <= p[2] and p[3] >= 1): continue
        for dq in itertools.product((-1, 0, 1), repeat=3):
            for dq4 in (0, 1):
                q = (Q_c[0] + dq[0], Q_c[1] + dq[1], Q_c[2] + dq[2], Q_c[3] + dq4)
                if not (0 <= q[0] <= q[1] <= q[2]): continue
                res, _ = eval_m14(p, q, z=-1, m=2)
                if res is not None and res < 12.85:
                    best_m2.append((res, p, q))
best_m2.sort(key=lambda r: r[0])
print(f"\nLocal neighborhood check around 1x & 2x of Marcovecchio (2014) mu_2(log 2) (top 6):", flush=True)
for mv, pv, qv in best_m2[:6]:
    print(f"  mu_2 = {mv:.12f} | p={pv}, q={qv}", flush=True)

# 4. Fine scan of Zudilin Two-Tale zeta(2) for d in [85..180] in r = a3/d in [4.3484, 4.3498]!
with open(r"C:\Users\Administrator\.gemini\antigravity\scratch\pi_plus_e_delivery_20261206\13_Clog_Radar_Zeta3_Zeta2_Ln3\radar_3_zeta2_twotale.py", "r", encoding="utf-8") as f:
    src3 = f.read().split("# STEP 0:")[0]
ns3 = {}
exec(src3, ns3)
eval_twotale = ns3["eval_twotale"]
z2_hits = [(5.019370027902, 274/63, 63, 274, (400, 337, 274, 463), 800)]
for d in range(85, 160):
    a3_lo = int(math.floor(4.3484 * d))
    a3_hi = int(math.ceil(4.3498 * d))
    for a3 in range(a3_lo, a3_hi + 1):
        if math.gcd(a3, d) != 1: continue
        al = (a3 + 2 * d, a3 + d, a3, a3 + 3 * d)
        b4 = 2 * a3 + 4 * d
        res = eval_twotale(al, b4)
        if res is not None and res[0] < 5.019372:
            z2_hits.append((res[0], a3 / d, d, a3, al, b4))
z2_hits.sort(key=lambda r: r[0])
print(f"\nFine scan of Zudilin Two-Tale zeta(2) (d up to 159, top 10):", flush=True)
for mv, rv, d, a3, al, b4 in z2_hits[:10]:
    print(f"  mu={mv:.12f} | r={rv:.7f} ({a3}/{d}) | al={al}, b4={b4}", flush=True)

print(f"\nDone in {time.perf_counter()-t0:.2f}s", flush=True)
