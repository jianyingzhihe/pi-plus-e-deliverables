#!/usr/bin/env python3
r"""Exact valuations on selected lattices and a rank-two counterexample.

The ellipse data are finite. The separate collinear control shows that
rank two of the coefficient matrix alone does not bound the valuation.
"""

import argparse
import math
import time
import sympy as sp


def exact_trivial_exponents(ij_pts, m_pts):
    i_s = sorted(p[0] for p in ij_pts)
    j_s = sorted(p[1] for p in ij_pts)
    m1_r = sorted((p[0] for p in m_pts), reverse=True)
    m2_r = sorted((p[1] for p in m_pts), reverse=True)
    return (
        sum(a * b for a, b in zip(i_s, m1_r)),
        sum(a * b for a, b in zip(i_s, m2_r)),
        sum(a * b for a, b in zip(j_s, m1_r)),
        sum(a * b for a, b in zip(j_s, m2_r)),
    )


def vp_det_mod_pk(M_int, p, K):
    """Exact p-adic valuation v_p(det(M_int)) via fraction-free elimination mod p^K."""
    N = len(M_int)
    mod = p ** K
    A = [[x % mod for x in row] for row in M_int]
    tot_v = 0
    for col in range(N):
        best_r, best_v = None, K + 1
        for r in range(col, N):
            val = A[r][col] % mod
            if val == 0:
                continue
            v = 0
            tmp = val
            while tmp % p == 0:
                tmp //= p
                v += 1
            if v < best_v:
                best_v = v
                best_r = r
                if v == 0:
                    break
        if best_r is None:
            return None
        if best_r != col:
            A[col], A[best_r] = A[best_r], A[col]
        tot_v += best_v
        if tot_v >= K:
            return None
        pv = A[col][col]
        p_bv = p ** best_v
        unit = (pv // p_bv) % mod
        inv_u = pow(unit, -1, mod)
        rc = A[col]
        for r in range(col + 1, N):
            val = A[r][col] % mod
            if val == 0:
                continue
            mult = ((val // p_bv) * inv_u) % mod
            rr = A[r]
            for c in range(col, N):
                rr[c] = (rr[c] - mult * rc[c]) % mod
    return tot_v


def theta2_exact(N):
    """Exact sum of total degrees of the first N bivariate monomials x^a y^b."""
    rem = N
    k = 0
    tot = 0
    while rem > 0:
        take = min(rem, k + 1)
        tot += take * k
        rem -= take
        k += 1
    return tot


def build_45deg_ellipse_lattice(N, tau=1.6):
    R_est = math.sqrt(N / math.pi) + 2.5
    bxy = R_est * math.sqrt((tau * tau + 1.0 / (tau * tau)) / 2.0) + 3.0
    pts = []
    lim = int(bxy) + 3
    for i in range(-lim, lim + 1):
        for j in range(-lim, lim + 1):
            u = (i + j) / math.sqrt(2.0)
            v = (i - j) / math.sqrt(2.0)
            pts.append(((tau * u) ** 2 + (v / tau) ** 2, i, j))
    pts.sort()
    sel = [(i, j) for _, i, j in pts[:N]]
    mi, mj = min(p[0] for p in sel), min(p[1] for p in sel)
    return [(i - mi, j - mj) for i, j in sel]


def verify_collinear_counterexample():
    # The four bases (4, 7, 4, 49) give log(4)*log(7) as a nonzero
    # rank-two minor over Q_3, but the chosen lattice uses only the first axis.
    # The unstripped determinant is Vandermonde in 4**j; stripping powers of
    # 4 cannot change its 3-adic valuation.
    for n in (3, 5, 9):
        values = [4**j for j in range(n)]
        determinant = math.prod(v-u for j, v in enumerate(values) for u in values[:j])
        actual = 0
        while determinant % 3 == 0:
            determinant //= 3
            actual += 1
        expected = n*(n-1)//2 + sum(
            sum(n-k for k in range(3**j, n, 3**j))
            for j in range(1, n.bit_length())
        )
        assert actual == expected
    print("Collinear control: rank-two logarithms are compatible with at least N(N-1)/2 factors of 3.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--counterexample-only", action="store_true")
    args = parser.parse_args()
    verify_collinear_counterexample()
    if args.counterexample_only:
        return

    t0 = time.perf_counter()
    print("=" * 88)
    print("PHASE 33 VECTOR B TEST: p-ADIC / NON-ARCHIMEDEAN VALUATION SCALING OF Delta_N^red")
    print("=" * 88)

    # TEST 1: Generic Rank-2 p-adic tuples with ALL FOUR bases == 1 (mod p^e)!
    print("\n[1] GENERIC ARCHIMEDEAN TUPLES WITH ALL FOUR BASES == 1 (mod p^e) [Tilted Ellipse]:")
    cases = [
        ("p=2, e=2: (5, 9, 13, 17) == 1 (mod 4)", 2, 2, (5, 9, 13, 17)),
        ("p=3, e=1: (4, 7, 10, 13) == 1 (mod 3)", 3, 1, (4, 7, 10, 13)),
        ("p=5, e=1: (6, 11, 16, 21) == 1 (mod 5)", 5, 1, (6, 11, 16, 21)),
        ("p=5, e=2: (26, 51, 76, 101) == 1 (mod 25)", 5, 2, (26, 51, 76, 101)),
    ]

    for label, p, e, (p1, p2, a1, a2) in cases:
        print(f"\n  * {label}  [Pred rank-2 LB: Theta_2(N)*(e - 1/(p-1)) ~ c * N^(3/2)]:")
        print(f"    {'N':>3s} | {'v_p(red)':>8s} | {'Theta_2(N)':>10s} | {'v_p/Theta_2':>11s} | {'v_p / N^2':>10s} | {'v_p*ln(p)/N^2':>13s}")
        print("    " + "-" * 72)
        ratios_n2 = []
        for N in [9, 16, 25, 36, 49, 64, 81]:
            pts = build_45deg_ellipse_lattice(N)
            # Notice p1,p2,a1,a2 are all coprime to p, so E_triv contributes 0 to v_p!
            th2 = theta2_exact(N)
            K = int(th2 * (e + 2.5)) + 300
            mod = p ** K
            M_mod = [
                [(pow(p1, i * m1, mod) * pow(p2, i * m2, mod) * pow(a1, j * m1, mod) * pow(a2, j * m2, mod)) % mod
                 for m1, m2 in pts]
                for i, j in pts
            ]
            vp = vp_det_mod_pk(M_mod, p, K)
            assert vp is not None, f"Increase K for {label}, N={N}"
            ratios_n2.append(vp / (N * N))
            print(
                f"    {N:3d} | {vp:8d} | {th2:10d} | {vp / th2:11.4f} | "
                f"{vp / (N * N):10.5f} | {vp * math.log(p) / (N * N):13.5f}"
            )
        # Confirm strict decay of v_p / N^2 from N=9 to N=81!
        assert ratios_n2[-1] < ratios_n2[0] * 0.6, f"Expected decay in v_p/N^2 for {label}!"
        print(f"    --> Sampled v_p / N^2 decreases from {ratios_n2[0]:.4f} to {ratios_n2[-1]:.4f}.")

    # TEST 2: Contrast with SIMULTANEOUS p-adic Rank-1 Control (p1^lam_p = a1, p2^lam_p = a2 in Z_p)!
    print("\n[2] CONTRAST: SIMULTANEOUS p-ADIC RANK-1 CONTROL (p=5, e=1: p1=6, p2=11, a1=6^L, a2=11^L mod 5^K)")
    print("    The common exponent here is an integer specified modulo a finite 5-adic precision.")
    p = 5
    L_sim = sum(5 ** (k * k) for k in range(5))  # 1 + 5 + 5^4 + 5^9 + 5^16
    print(f"    {'N':>3s} | {'v_5 (rank-1)':>12s} | {'N(N-1)/2':>9s} | {'v_5 / N^2':>10s} | {'Theory (e+1/(p-1))/2 = 0.625'}")
    print("    " + "-" * 72)
    for N in [9, 16, 25, 36]:
        pts = build_45deg_ellipse_lattice(N)
        K = N * N + 100
        mod = p ** K
        p1, p2 = 6, 11
        a1 = pow(p1, L_sim, mod)
        a2 = pow(p2, L_sim, mod)
        M_mod = [
            [(pow(p1, i * m1, mod) * pow(p2, i * m2, mod) * pow(a1, j * m1, mod) * pow(a2, j * m2, mod)) % mod
             for m1, m2 in pts]
            for i, j in pts
        ]
        vp = vp_det_mod_pk(M_mod, p, K)
        assert vp is not None
        print(f"    {N:3d} | {vp:12d} | {N*(N-1)//2:9d} | {vp / (N * N):10.5f} | ratio = {vp / (0.625 * N * N):.4f}")
        assert vp / (N * N) > 0.55

    # TEST 3: Can an algebraic number field prime ideal p | (p1 - 1, p2 - 1, a1 - 1, a2 - 1) help?
    print("\n[3] CO-PISOT UNITS MODULO PRIME IDEALS IN Q(cos(2pi/7)):")
    # Minimal poly of u1 = 2.24698: x^3 - 2x^2 - x + 1 -> u1 - 1 has norm (1^3 - 2 - 1 + 1) = -1 (UNIT!!)!
    # Minimal poly of u2 = 4.04892: check N(u1 - 1) and N(u2 - 1)!
    x = sp.Symbol("x")
    # Polynomial of 2*cos(2pi/7) is x^3 + x^2 - 2x - 1.
    # u1 = 1 + 2cos(2pi/7) + ... wait: check u1 = 2.2469796037 = 1 / (2*cos(3pi/7))?
    # Actually 2cos(pi/7) ~ 1.8019377 satisfies t^3 - t^2 - 2t + 1 = 0; u1 = t^2 - 1 ~ 2.2469796 satisfies x^3 - 2x^2 - x + 1 = 0!
    f_u1 = x ** 3 - 2 * x ** 2 - x + 1
    N_u1_m1 = int(abs(f_u1.subs(x, 1)))
    # u2 = t * u1 = t^3 - t = t^2 + t - 1 ~ 4.0489173 satisfies x^3 - 4x^2 + 3x - 1? Check:
    # Roots of t^3 - t^2 - 2t + 1: e1=1, e2=-2, e3=-1.
    # u2 = t^2 + t - 1: sum = (1+4)+1-3 = 3? Let's compute exact resultant!
    t = sp.Symbol("t")
    f_u2 = sp.resultant(t ** 3 - t ** 2 - 2 * t + 1, x - (t ** 2 + t - 1), t)
    # Also check u2_true = (2cos pi/7)^2 * (2cos 2pi/7): wait 2cos(2pi/7) = t^2 - 2, so t^2*(t^2-2) = t^4 - 2t^2 = t(t^2+2t-1) - 2t^2 = t^3 - t = t^2 + t - 1!
    # Check numerical roots of f_u2:
    roots_u2 = [complex(r) for r in sp.nroots(f_u2)]
    max_r_u2 = max(r.real for r in roots_u2)
    N_u2_m1 = int(abs(f_u2.subs(x, 1)))
    print(f"    u1 min poly: {f_u1},  |N(u1 - 1)| = {N_u1_m1} (UNIT: ZERO prime ideals divide u1 - 1!)")
    print(f"    u2 min poly: {f_u2} (max root = {max_r_u2:.6f}),  |N(u2 - 1)| = {N_u2_m1} (ramified prime above 7; gcd(u1-1, u2-1) = (1)!)")
    assert N_u1_m1 == 1 and N_u2_m1 == 7

    print("\nThe bivariate expansion supplies a lower bound of order N^(3/2).")
    print("The ellipse samples do not bound valuation from above or settle widening at order N^2.")
    print(f"\nALL TESTS PASSED in {time.perf_counter() - t0:.2f}s (EXIT 0).")


if __name__ == "__main__":
    main()
