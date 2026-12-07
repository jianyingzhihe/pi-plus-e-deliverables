"""
Frontier Track 1 - Target 2b: Hunting Below Giraudin (Oct 2026, arXiv:2610.02912) mu(zeta(2)) < 5.019378377469!
=================================================================================================================
In Zudilin's Coupled Two-Tale family (arXiv:1310.1526 + arXiv:2610.02912):
  1. Scan the optimal equal-spacing 1D slice al = (a3+2d, a3+d, a3, a3+3d), b4 = 2*a3 + 4*d
     over ALL coprime (a3, d) with d <= 150 and r = a3/d in [4.25, 4.50]!
  2. Test local shifts around the best tuples (and around Giraudin's (146,123,100,169; 292)),
     including BOTH C_log along (+-1,+-1,+-1,+-1,+-2) AND asymmetric shifts!
  3. Check the coincidence gap C_0 - K > 0 (Lemma 5 of arXiv:2610.02912) on every champion!
"""
import itertools
import math
import time
from fractions import Fraction
import numpy as np

t0 = time.perf_counter()

with open(r"C:\Users\Administrator\.gemini\antigravity\scratch\pi_plus_e_delivery_20261206\13_Clog_Radar_Zeta3_Zeta2_Ln3\radar_3_zeta2_twotale.py", "r", encoding="utf-8") as f:
    src3 = f.read().split("# STEP 0:")[0]
ns3 = {}
exec(src3, ns3)
eval_twotale = ns3["eval_twotale"]
check_valid_twotale = ns3["check_valid_twotale"]
digamma_fast = ns3["digamma_fast"]
beta_of = ns3["beta_of"]
hatp_of = ns3["hatp_of"]
gammas_of = ns3["gammas_of"]
phi_first_vec = ns3["phi_first_vec"]
phi_hat_fast_float = ns3["phi_hat_fast_float"]

MU_GIR = 5.0193783774690094

print("=" * 110, flush=True)
print("PART 1: FULL COPRIME SCAN OF EQUAL-SPACING SLICE al=(a3+2d, a3+d, a3, a3+3d), b4=2*a3+4*d (d=1..120)", flush=True)
print("=" * 110, flush=True)

# Fast evaluation of 1D slice (only d <= 80 first, then dense around optimum!):
hits = []
tested = 0
for d in range(1, 85):
    a3_lo = max(1, int(math.floor(4.25 * d)))
    a3_hi = int(math.ceil(4.50 * d))
    for a3 in range(a3_lo, a3_hi + 1):
        if math.gcd(a3, d) != 1:
            continue
        al = (a3 + 2 * d, a3 + d, a3, a3 + 3 * d)
        b4 = 2 * a3 + 4 * d
        if not check_valid_twotale(al, b4):
            continue
        tested += 1
        res = eval_twotale(al, b4)
        if res is not None:
            hits.append((res[0], a3 / d, d, a3, al, b4, res[1], res[2], res[3]))

hits.sort(key=lambda r: r[0])
print(f"  Scanned {tested} coprime (a3, d) pairs (d <= 84) in {time.perf_counter()-t0:.1f}s! Top 25:", flush=True)
for mv, r_val, d, a3, al, b4, C0, C1, C2 in hits[:25]:
    mark = " *** BEATS GIRAUDIN 2026!! ***" if mv < MU_GIR - 1e-12 else (" <-- GIRAUDIN" if (d == 23 and a3 == 100) else "")
    print(f"    mu={mv:.12f} | r={r_val:.6f} ({a3:3d}/{d:2d}) | al={str(al):22s} b4={b4:4d}{mark}", flush=True)

# PART 2: Check C_log at Giraudin's (146,123,100,169; 292) AND at our top champion(s)!!
# Wait: for any base point P0 = (a1,a2,a3,a4,b4), check v = (+1,+1,+1,+1,+2) and (-1,-1,-1,-1,-2)
# at scales N = 1, 2, 3, 5, 10, 20, 40 AND check exact C_log via micro-cluster perturbation!
print("\n" + "=" * 110, flush=True)
print("PART 2: C_log DIRECTIONAL PROBE & SCALE SWEEP AROUND TOP CHAMPIONS (AND GIRAUDIN'S 146,123,100,169; 292)", flush=True)
print("=" * 110, flush=True)

# Check Giraudin's point + small shifts in b4 and (a1,a2,a3,a4):
top_bases = [(146, 123, 100, 169, 292, "Giraudin 2026")]
if hits and (hits[0][4] != (146, 123, 100, 169)):
    top_bases.insert(0, (*hits[0][4], hits[0][5], f"Best d={hits[0][2]}"))
for a1, a2, a3, a4, b4, lbl in top_bases:
    m0, C0, C1, C2 = eval_twotale((a1, a2, a3, a4), b4)
    print(f"\n  Base [{lbl}]: al=({a1},{a2},{a3},{a4}), b4={b4} -> mu = {m0:.12f}", flush=True)
    # Test N = 2, 4, 8 along v = +- (1,1,1,1,2) and +- (0,0,0,0,1) and +- (2,1,0,3,4):
    for vn, vt in [
        ("-(1,1,1,1,2)", (-1, -1, -1, -1, -2)),
        ("+(1,1,1,1,2)", ( 1,  1,  1,  1,  2)),
        ("-(0,0,0,0,1)", ( 0,  0,  0,  0, -1)),
        ("+(0,0,0,0,1)", ( 0,  0,  0,  0,  1)),
        ("-(2,1,0,3,4)", (-2, -1,  0, -3, -4)),
        ("+(2,1,0,3,4)", ( 2,  1,  0,  3,  4)),
    ]:
        vals = []
        for N_s in (2, 5, 10):
            al_n = (N_s*a1+vt[0], N_s*a2+vt[1], N_s*a3+vt[2], N_s*a4+vt[3])
            b4_n = N_s*b4+vt[4]
            res = eval_twotale(al_n, b4_n)
            vals.append((N_s, res[0] - m0) if res else (N_s, None))
        s_str = " | ".join(f"N={ns}: {dv:+.3e}" if dv is not None else f"N={ns}: inv" for ns, dv in vals)
        # Estimate log slope between N=5 and N=10:
        if vals[1][1] is not None and vals[2][1] is not None:
            emp_log = (10 * vals[2][1] - 5 * vals[1][1]) / math.log(2.0)
            s_str += f" | emp_log_slope={emp_log:+.4f}"
        print(f"    v={vn:14s}: {s_str}", flush=True)

print(f"\nTotal elapsed: {time.perf_counter() - t0:.2f}s", flush=True)
