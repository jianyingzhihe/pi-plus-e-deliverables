"""
Quick check on Side Quest A (mu(pi)): does ANY 2-factor (a0, c0; b0) around Yufei Bai's (3714, 3714; 5570)
at higher scales (mult = 2, 3, 5, 10 -> b0 up to 55,700) or asymmetric (a != c) beat 7.101862832357?
"""
import cmath
import math
import time
import numpy as np

from hunt_4c_pi_gradient_table_and_exact_audit import exact_3fac_cartier, zz_saddles

t0 = time.perf_counter()

def eval_2fac(a0, c0, b0):
    sc, M = exact_3fac_cartier(a0, c0, 0, b0, 1)
    a, c = a0 / b0, c0 / b0
    (c1, _), (c2, _) = zz_saddles(a, c)
    c0_v = M - sc - (a - 0.5)*math.log(2) + max(0.0, 2.0 - 2.0*a - c)*math.log(5)
    return 1.0 - (c2 + c0_v) / (c1 + c0_v), sc

BAI_MU, _ = eval_2fac(3714, 3714, 5570)
print(f"Calibration Bai (3714, 3714, 5570): mu = {BAI_MU:.15f}", flush=True)

best = (BAI_MU, (3714, 3714, 5570))
# 1. Check a = c = (2m+1)/(3m+1) for m in [880..980] AND larger m = [1000..4000, step 50]
for m in list(range(900, 960)) + list(range(1000, 4001, 200)):
    mu, _ = eval_2fac(2*(2*m+1), 2*(2*m+1), 2*(3*m+1))
    if mu < best[0] - 1e-12:
        best = (mu, (2*(2*m+1), 2*(2*m+1), 2*(3*m+1)))
        print(f"  NEW BEST on 1D m={m}: mu={mu:.15f}", flush=True)

# 2. Check multiples of Bai (mult = 2, 3, 4) with (da, dc, db) in [-2..2] x [-4..4] x [-2..2]!
for mult in [2, 3, 4]:
    a_b, c_b, b_b = 3714*mult, 3714*mult, 5570*mult
    n_imp = 0
    for da in range(-2, 3):
        for dc in range(-4, 5, 2):
            for db in range(-2, 3):
                if (da, dc, db) == (0, 0, 0): continue
                mu, _ = eval_2fac(a_b + da, c_b + dc, b_b + db)
                if mu < BAI_MU - 1e-12:
                    n_imp += 1
                    if mu < best[0] - 1e-12:
                        best = (mu, (a_b+da, c_b+dc, b_b+db))
                        print(f"  *** BEATS BAI (mult={mult})!! ({a_b+da},{c_b+dc},{b_b+db}) -> mu={mu:.15f} ***", flush=True)
    print(f"  mult={mult} (b0={b_b}): {n_imp} improving neighbors around Bai!", flush=True)

print(f"Final 2-factor best: mu = {best[0]:.15f} at {best[1]} (diff from Bai = {best[0]-BAI_MU:+.2e}) in {time.perf_counter()-t0:.2f}s", flush=True)
