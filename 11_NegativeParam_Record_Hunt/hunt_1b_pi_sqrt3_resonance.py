"""
Track 4 - Target 1B: Exact Resonance Manifold & 242-Direction Infinitesimal Perturbation Hunt for mu(pi/sqrt(3))
===============================================================================================================
Insight from hunt_1_pi_sqrt3.py:
  Androsenko (2015): X = (0, 2, 0),   Y = (3, 4, 6)    -> mu = 4.230464857947
  S2 Record (2026):  X = (0, 32, -1), Y = (50, 66, 98) -> mu = 4.217203513358
  Notice S2 = 16*(0, 2, 0; 3, 4, 6) + (0, 0, -1; 2, 2, 2)!!
  It preserves BOTH exact resonance hyperplanes:
      (H1) y3 - y2 = x2   (i.e. a = f)
      (H2) 2*(y2 - y1) = x2!
  Standard 1- or 2-coordinate moves break (H1)+(H2) simultaneously!
  Here we:
    1. Exhaustively scan the FULL 3-parameter resonance family:
         X = (0, 2u, t), Y = (3u + s, 4u + s, 6u + s)  (all signs of t, s!)
    2. Scan the broader 4-parameter hyperplane a = f (y3 = x2 + y2) AND other orbit equalities!
    3. Compute ALL 3^5 - 1 = 242 exact directional derivatives at BOTH S2 (0, 32, -1; 50, 66, 98)
       and the best resonance winners via exact scaling N * P + v (N = 20, 100, 500, 2000)!
    4. Line-search any negative directional derivative to the exact optimum!
"""
import itertools
import math
import time
import numpy as np

from hunt_1_pi_sqrt3 import eval_mu, xy_to_AS

t0 = time.perf_counter()

S2_MU = 4.217203513358417
best = (S2_MU, (0, 32, -1), (50, 66, 98))

print("=" * 100, flush=True)
print("PART 1: EXACT 3D RESONANCE FAMILY X=(0, 2u, t), Y=(3u+s, 4u+s, 6u+s)", flush=True)
print("=" * 100, flush=True)
# Note: only ratios (s/u, t/u) matter! Sweep u in [4..120], s/u in [-0.5, 1.5], t/u in [-1.0, 0.5]!
hits_p1 = []
# First sweep fine rational grid (s/u, t/u) at u = 32, 48, 60, 64, 96:
for u in [16, 24, 32, 40, 48, 60, 64, 80, 96]:
    s_lo = max(-u, -20)
    s_hi = int(0.8 * u) + 1
    t_lo = -int(0.6 * u)
    t_hi = int(0.3 * u) + 1
    for s in range(s_lo, s_hi):
        for t in range(t_lo, t_hi):
            if math.gcd(math.gcd(u, abs(s)), abs(t)) > 1:
                continue
            X = (0, 2 * u, t)
            Y = (3 * u + s, 4 * u + s, 6 * u + s)
            if min(X) + min(Y) < 1:
                continue
            mu, _ = eval_mu(X, Y)
            if mu < 4.220:
                hits_p1.append((mu, X, Y, u, s, t))
            if mu < best[0] - 1e-12:
                best = (mu, X, Y)
                print(f"  *** NEW RECORD (Part 1)! mu = {mu:.15f} at u={u}, s={s}, t={t} -> X={X}, Y={Y} ***", flush=True)

hits_p1.sort(key=lambda r: r[0])
print(f"  Part 1 done in {time.perf_counter()-t0:.2f}s. Top 12 in 3D resonance family:", flush=True)
for mu, X, Y, u, s, t in hits_p1[:12]:
    print(f"    mu={mu:.12f} | u={u:3d}, s={s:+3d}, t={t:+3d} (s/u={s/u:+.5f}, t/u={t/u:+.5f}) | X={X}, Y={Y}", flush=True)

print("\n" + "=" * 100, flush=True)
print("PART 2: GENERAL 4D HYPERPLANE a = f (y3 = x2 + y2) AROUND S2", flush=True)
print("=" * 100, flush=True)
# Parameterize: X = (0, x2, x3), Y = (y1, y2, x2 + y2).
# Around S2: x2=32, x3=-1, y1=50, y2=66 -> try scale 2x (64, -2, 100, 132) and 3x (96, -3, 150, 198)
# AND sweep ALL 4-coord perturbations in [-4..4]^4 around S2 and around best!
hits_p2 = []
for mult in [1, 2, 3, 4]:
    bx2, bx3, by1, by2 = 32 * mult, -1 * mult, 50 * mult, 66 * mult
    rng_d = range(-4, 5) if mult <= 2 else range(-3, 4)
    for dx2 in rng_d:
        for dx3 in rng_d:
            for dy1 in rng_d:
                for dy2 in rng_d:
                    x2 = bx2 + dx2
                    x3 = bx3 + dx3
                    y1 = by1 + dy1
                    y2 = by2 + dy2
                    y3 = x2 + y2
                    if not (x2 >= 1 and y1 <= y2 <= y3 and x3 + y1 >= 1):
                        continue
                    X = (0, x2, x3)
                    Y = (y1, y2, y3)
                    mu, _ = eval_mu(X, Y)
                    if mu < 4.2173:
                        hits_p2.append((mu, X, Y))
                    if mu < best[0] - 1e-12:
                        best = (mu, X, Y)
                        print(f"  *** NEW RECORD (Part 2, mult={mult})! mu = {mu:.15f} at X={X}, Y={Y} ***", flush=True)

hits_p2.sort(key=lambda r: r[0])
print(f"  Part 2 top 10 on hyperplane a = f:", flush=True)
seen = set()
cnt = 0
for mu, X, Y in hits_p2:
    g = math.gcd(X[1], abs(X[2]), Y[0], Y[1], Y[2])
    key = (tuple(x // g for x in X), tuple(y // g for y in Y))
    if key in seen:
        continue
    seen.add(key)
    print(f"    mu={mu:.15f} | X={key[0]}, Y={key[1]} | diff from S2 = {mu - S2_MU:+.12f}", flush=True)
    cnt += 1
    if cnt >= 10:
        break

print("\n" + "=" * 100, flush=True)
print("PART 3: ALL 242 EXACT DIRECTIONAL DERIVATIVES (v in {-1, 0, 1}^5) AT S2 & TOP BASINS!", flush=True)
print("=" * 100, flush=True)
# For base point P = (X, Y), test P_N = N*P + v for ALL v in {-1, 0, 1}^5 \ {0} at N = 50 and N = 200!
# (If a direction v improves mu at N = 50 or N = 200, it has a STRICTLY NEGATIVE directional derivative!)
def scan_242_directions(base_X, base_Y, N_list=(10, 50, 200)):
    base_mu, _ = eval_mu(base_X, base_Y)
    print(f"  Base X={base_X}, Y={base_Y} -> mu = {base_mu:.15f}", flush=True)
    improving = []
    for N in N_list:
        sX = [N * x for x in base_X]
        sY = [N * y for y in base_Y]
        best_N = (base_mu, None)
        n_imp = 0
        for v in itertools.product((-1, 0, 1), repeat=5):
            if v == (0, 0, 0, 0, 0):
                continue
            Xn = (0, sX[1] + v[0], sX[2] + v[1])
            Yn = (sY[0] + v[2], sY[1] + v[3], sY[2] + v[4])
            if min(Xn) + min(Yn) < 1:
                continue
            mu_n, _ = eval_mu(Xn, Yn, use_grid_if_large=False)
            if mu_n < base_mu - 1e-12:
                n_imp += 1
                improving.append((mu_n, N, v, Xn, Yn))
            if mu_n < best_N[0]:
                best_N = (mu_n, v)
        print(
            f"    N={N:4d}: {n_imp:3d}/242 improving directions! best_N mu = {best_N[0]:.15f} "
            f"(delta={best_N[0] - base_mu:+.3e}) at v={best_N[1]}",
            flush=True,
        )
    improving.sort(key=lambda r: r[0])
    return improving


imp_s2 = scan_242_directions((0, 32, -1), (50, 66, 98), N_list=(5, 20, 100))
if imp_s2:
    print("  >>> TOP 10 IMPROVING DIRECTIONS AROUND S2!! <<<", flush=True)
    for mu_n, N, v, Xn, Yn in imp_s2[:10]:
        print(f"    mu={mu_n:.15f} (gain={S2_MU - mu_n:+.12f}) | N={N}, v={v} -> X={Xn}, Y={Yn}", flush=True)
        if mu_n < best[0] - 1e-12:
            best = (mu_n, Xn, Yn)

    # Line search along the TOP 5 improving directions v over wide N in [1..5000]!!
    print("\n  [Line-searching top 5 improving directions v over N = 1..2000]", flush=True)
    tried_v = set()
    for _, _, v, _, _ in imp_s2:
        if v in tried_v:
            continue
        tried_v.add(v)
        if len(tried_v) > 5:
            break
        # Try N*P + k*v for rational k/N!
        best_line = (S2_MU, None)
        for N in list(range(1, 40)) + [50, 75, 100, 150, 200, 300, 500, 1000]:
            Xn = (0, 32 * N + v[0], -1 * N + v[1])
            Yn = (50 * N + v[2], 66 * N + v[3], 98 * N + v[4])
            if min(Xn) + min(Yn) < 1:
                continue
            mu_n, _ = eval_mu(Xn, Yn, use_grid_if_large=False)
            if mu_n < best_line[0]:
                best_line = (mu_n, (N, Xn, Yn))
        print(f"    v={v}: best along ray -> mu = {best_line[0]:.15f} at N={best_line[1][0]} X={best_line[1][1]} Y={best_line[1][2]}", flush=True)
        if best_line[0] < best[0] - 1e-12:
            best = (best_line[0], best_line[1][1], best_line[1][2])

# Also scan 242 directions around current best if it beat S2!
if best[0] < S2_MU - 1e-12:
    print(f"\n  >>> RE-RUNNING 242-DIRECTION SCAN AROUND NEW CHAMPION mu={best[0]:.15f}! <<<", flush=True)
    imp2 = scan_242_directions(best[1], best[2], N_list=(1, 2, 5, 20))
    if imp2 and imp2[0][0] < best[0] - 1e-12:
        best = (imp2[0][0], imp2[0][3], imp2[0][4])

# Also check if ANY direction at Androsenko (0, 2, 0; 3, 4, 6) at N=50 beats S2 directly!
print("\n  [Also checking 242 directions around Androsenko (0, 2, 0; 3, 4, 6) at N=16, 32, 64]", flush=True)
imp_and = scan_242_directions((0, 2, 0), (3, 4, 6), N_list=(16, 32))
if imp_and:
    print(f"    Best 1-step from Androsenko: mu={imp_and[0][0]:.15f} at N={imp_and[0][1]}, v={imp_and[0][2]}", flush=True)

print("\n" + "=" * 100, flush=True)
print(f"OVERALL BEST mu(pi/sqrt(3)) = {best[0]:.15f} at X={best[1]}, Y={best[2]}", flush=True)
print(f"GAIN OVER S2 (4.217203513358417) = {S2_MU - best[0]:+.15f}", flush=True)
print(f"Elapsed: {time.perf_counter() - t0:.2f}s", flush=True)
print("=" * 100, flush=True)
