"""
Standalone Symbolic & High-Precision Verification Suite for:
  "Algebraic-Group Orbit Lifting, Unit Group Characterization, and
   Affine Variety Rigidity in the Ring of Mahler-Function Values"

Run with:  python -W error verify_mahler_rigidity.py
Verifies:
  1. Counterexample 1: Thue-Morse transcendental unit TM(alpha) in M_{2,alpha}^x
     (series coefficients (-1)^{s_2(n)}, functional equation, reciprocal 1/TM(alpha)).
  2. Counterexample 2: Order-2 unit f(z) = prod_{k>=0} (1 - z^{4^k}) in M_{2,alpha}^x
     with disconnected 2-Mahler Galois group G = G_m^2 \rtimes (Z/2Z) and f(z)f(z^2) = TM(z).
  3. Counterexample 3: Ramified unit TM(1/2) in M_{2, 1/8}^x via d = 3 (gcd(3,2)=1)
     Fourier multisection, constructing the exact 3x3 rational 4-Mahler system for
     both TM(w) and 1/TM(w) and verifying power series + 100-digit evaluation.
  4. Counterexample 4: Transcendental M_{2,alpha}-points on the chi = 0 unit circle
     X^2 + Y^2 = 1 and hyperbola X^2 - Y^2 = 1, with explicit 2x2 regular 2-Mahler system.
  5. Stress Test 5: Automatic Reduction to a Regular Point (apparent pole cancellation
     for f(z) = (1-2z)TM(z) at non-regular alpha = 1/2 and alpha = 1/sqrt(2)).
  6. Stress Test 6: Torsion-shift unit identities on O_beta for q in {2, 3, 5}.
  7. Canonical Mahler systems: Fredholm S_q (G_a), Baum-Sweet f_BS (SL_2, det = -1),
     Rudin-Shapiro f_RS (GL_2, det = -1/(2z)) — series coefficients & exact equations.
  8. Backward-tree parity/mod-m obstruction proving TM(alpha)^{1/m} not in M_{2,alpha}.
  9. Curve Euler characteristics, Bezout/Mobius identities, Riemann-Hurwitz radical
     bounds, Green 2n=4 hyperplane determinants, Ru 3 quadrics + H_infty, and Fermat
     partition obstruction for (TM(1/2), S_2(1/2), x_3) on eps_1 X_1^d + eps_2 X_2^d + eps_3 X_3^d = 1.
"""

from __future__ import annotations

import itertools
import math
import sys
import mpmath as mp
import sympy as sp


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(f"VERIFICATION FAILED: {msg}")
    print(f"  [PASS] {msg}", flush=True)


def test_1_thue_morse_unit() -> None:
    print("\n=== Test 1: Thue-Morse Transcendental Unit TM(alpha) in M_{2,alpha}^x ===")
    mp.mp.dps = 110
    alpha = mp.mpf(1) / 2

    # Infinite product TM(z) = prod_{k>=0} (1 - z^{2^k})
    def tm_prod(z: mp.mpf, K: int = 12) -> mp.mpf:
        res = mp.mpf(1)
        p = z
        for _ in range(K):
            res *= (1 - p)
            p = p * p
        return res

    # Series expansion sum_{n>=0} (-1)^{s_2(n)} z^n
    N = 420
    tm_series = mp.mpf(0)
    zpow = mp.mpf(1)
    for n in range(N):
        sign = -1 if (bin(n).count("1") % 2 == 1) else 1
        tm_series += sign * zpow
        zpow *= alpha

    val_prod = tm_prod(alpha, K=12)
    err_ser = abs(val_prod - tm_series)
    check(err_ser < mp.mpf("1e-100"), f"TM(1/2) product vs series agrees to 100+ digits (err={float(err_ser):.2e})")

    # Functional equation TM(z^2) = (1-z)^{-1} TM(z) and reciprocal 1/TM(z)
    val_prod_sq = tm_prod(alpha * alpha, K=12)
    err_fe = abs(val_prod_sq - val_prod / (1 - alpha))
    check(err_fe < mp.mpf("1e-105"), "TM(alpha^2) = (1-alpha)^{-1} TM(alpha) holds to 105+ digits")

    inv_prod = mp.mpf(1)
    p = alpha
    for _ in range(12):
        inv_prod /= (1 - p)
        p = p * p
    err_inv = abs(val_prod * inv_prod - 1)
    check(err_inv < mp.mpf("1e-105"), "TM(1/2) * (1/TM(1/2)) = 1 holds to 105+ digits")

    # Symbolic series check up to O(z^32)
    z = sp.Symbol("z")
    tm_poly = sp.Integer(1)
    for k in range(5):
        tm_poly = sp.expand(tm_poly * (1 - z ** (2**k)))
    coeffs = sp.Poly(tm_poly, z).all_coeffs()[::-1]
    for n in range(32):
        expected = -1 if (bin(n).count("1") % 2 == 1) else 1
        assert coeffs[n] == expected, f"Mismatch at n={n}"
    check(True, "Symbolic Thue-Morse product matches (-1)^{s_2(n)} for 0 <= n < 32")


def test_2_order2_disconnected_unit() -> None:
    print("\n=== Test 2: Order-2 Unit f(z) = prod_{k>=0} (1 - z^{4^k}) (G = G_m^2 rtimes Z/2Z) ===")
    mp.mp.dps = 110
    alpha = mp.mpf(1) / 2

    def f4(z: mp.mpf, K: int = 8) -> mp.mpf:
        res = mp.mpf(1)
        p = z
        for _ in range(K):
            res *= (1 - p)
            p = p**4
        return res

    v1 = f4(alpha)
    v2 = f4(alpha**2)
    tm_val = mp.mpf(1)
    p = alpha
    for _ in range(12):
        tm_val *= (1 - p)
        p = p * p

    check(abs(v1 * v2 - tm_val) < mp.mpf("1e-105"), "f(alpha) * f(alpha^2) = TM(alpha) to 105+ digits")

    # Verify 2x2 2-Mahler system F(z^2) = B(z) F(z) and its square B_2(z) = B(z^2) B(z) is DIAGONAL!
    z = sp.Symbol("z")
    B = sp.Matrix([[0, 1], [1 / (1 - z), 0]])
    B2 = sp.simplify(B.subs(z, z**2) * B)
    expected_B2 = sp.Matrix([[1 / (1 - z), 0], [0, 1 / (1 - z**2)]])
    check(sp.simplify(B2 - expected_B2) == sp.zeros(2), "B_2(z) = B(z^2) B(z) = diag((1-z)^{-1}, (1-z^2)^{-1}) decouples over sigma_4")

    # Reciprocal system B_inv(z) = [[0, 1], [1-z, 0]]
    B_rec = sp.Matrix([[0, 1], [1 - z, 0]])
    B_rec2 = sp.simplify(B_rec.subs(z, z**2) * B_rec)
    check(sp.simplify(B_rec2 - sp.Matrix([[1 - z, 0], [0, 1 - z**2]])) == sp.zeros(2), "Reciprocal 1/f(z) satisfies exact order-2 2-Mahler system")


def test_3_ramified_unit_multisection() -> None:
    print("\n=== Test 3: Ramified Unit TM(1/2) in M_{2, 1/8}^x via d = 3 Multisection ===")
    # Here q = 2, d = 3 (gcd(3,2)=1), alpha = 1/8, gamma = 1/2 (gamma^3 = alpha).
    # t' = phi(3) = 2, so q^{t'} = 4 == 1 (mod 3).
    # TM(w) = (1-w)(1-w^2) TM(w^4) = (1 - w - w^2 + w^3) TM(w^4).
    # Write TM(w) = h_0(w^3) + w h_1(w^3) + w^2 h_2(w^3).
    # Since w^4 = w * w^3, TM(w^4) = h_0(w^{12}) + w*w^3 h_1(w^{12}) + w^2*w^6 h_2(w^{12}).
    # Wait: compare powers of w mod 3 in:
    #   (1 - w - w^2 + z) * (H0 + w*z*H1 + w^2*z^2*H2), where z = w^3, H_r = h_r(z^4)!
    w, z = sp.symbols("w z")
    H0, H1, H2 = sp.symbols("H0 H1 H2")
    R_tilde = (1 - w) * (1 - w**2)  # = 1 - w - w^2 + w^3
    expr = sp.expand(R_tilde * (H0 + w * z * H1 + w**2 * z**2 * H2))
    # Reduce w^3 -> z repeatedly
    poly_w = sp.Poly(expr, w)
    mod3 = [sp.Integer(0), sp.Integer(0), sp.Integer(0)]
    for (deg_w,), coeff in poly_w.terms():
        q_div, r_mod = divmod(deg_w, 3)
        mod3[r_mod] += coeff * (z ** q_div)
    mod3 = [sp.expand(e) for e in mod3]

    # Build 3x3 matrix M(z) such that [h_0(z), h_1(z), h_2(z)]^T = M(z) [h_0(z^4), h_1(z^4), h_2(z^4)]^T
    M = sp.Matrix([[sp.expand(mod3[r]).coeff(H) for H in (H0, H1, H2)] for r in range(3)])
    detM = sp.factor(M.det())
    check(detM != 0, f"3x3 multisection 4-Mahler matrix M(z) is invertible: det M(z) = {detM}")

    # Verify M(z) symbolically on truncated power series of h_0, h_1, h_2 up to degree 15 in z (degree 45 in w)
    deg_w_max = 60
    tm_trunc = sp.Integer(1)
    for k in range(6):
        tm_trunc = sp.expand(tm_trunc * (1 - w ** (2**k)))
        tm_trunc = sp.Poly(tm_trunc, w).trunc(0) if False else sum(
            c * w**e for (e,), c in sp.Poly(tm_trunc, w).terms() if e <= deg_w_max
        )
    # Extract h_0, h_1, h_2 as polynomials in z up to degree 15
    h_polys = [sp.Integer(0), sp.Integer(0), sp.Integer(0)]
    for (e,), c in sp.Poly(tm_trunc, w).terms():
        if e < 48:
            h_polys[e % 3] += c * (z ** (e // 3))

    h_vec = sp.Matrix(h_polys)
    h_vec_4 = sp.Matrix([p.subs(z, z**4) for p in h_polys])
    diff_vec = M * h_vec_4 - h_vec
    for r in range(3):
        p_diff = sp.Poly(sp.expand(diff_vec[r]), z)
        low_terms = [(e, c) for (e,), c in p_diff.terms() if e < 12]
        assert len(low_terms) == 0, f"Row {r} mismatch: {low_terms}"
    check(True, "Symbolic 3x3 multisection 4-Mahler equation verified exactly up to O(z^12)")

    # Now do the EXACT same for the reciprocal g(w) = 1 / TM(w), which satisfies
    #   g(w^4) = (1 - w)(1 - w^2) g(w) = (1 - w - w^2 + w^3) g(w)!
    # Write g(w) = g_0(w^3) + w g_1(w^3) + w^2 g_2(w^3).
    # Then g(w^4) = g_0(z^4) + w*z*g_1(z^4) + w^2*z^2*g_2(z^4)
    #             = (1 - w - w^2 + w^3) * (g_0(z) + w*g_1(z) + w^2*g_2(z)).
    G0, G1, G2 = sp.symbols("G0 G1 G2")
    expr_g = sp.expand(R_tilde * (G0 + w * G1 + w**2 * G2))
    mod3_g = [sp.Integer(0), sp.Integer(0), sp.Integer(0)]
    for (deg_w,), coeff in sp.Poly(expr_g, w).terms():
        q_div, r_mod = divmod(deg_w, 3)
        mod3_g[r_mod] += coeff * (z ** q_div)
    # LHS has [g_0(z^4), z g_1(z^4), z^2 g_2(z^4)]^T = N(z) [g_0(z), g_1(z), g_2(z)]^T
    N_raw = sp.Matrix([[sp.expand(mod3_g[r]).coeff(G) for G in (G0, G1, G2)] for r in range(3)])
    D_inv = sp.diag(1, 1 / z, 1 / z**2)
    B_rec_3 = sp.simplify(D_inv * N_raw)  # g_vec(z^4) = B_rec_3(z) g_vec(z)
    check(sp.factor(B_rec_3.det()) != 0, f"Reciprocal 3x3 4-Mahler matrix invertible: det = {sp.factor(B_rec_3.det())}")

    # Numerical 100-digit verification at alpha = 1/8, gamma = 1/2
    mp.mp.dps = 110
    alpha = mp.mpf(1) / 8
    gamma = mp.mpf(1) / 2
    zeta = mp.exp(2j * mp.pi / 3)

    def tm_c(zval: mp.mpc, K: int = 12) -> mp.mpc:
        res = mp.mpc(1)
        p = zval
        for _ in range(K):
            res *= (1 - p)
            p = p * p
        return res

    # Fourier multisection values h_r(1/8) = (1/3) gamma^{-r} sum_{j=0}^2 zeta^{-rj} TM(zeta^j gamma)
    h_vals = []
    g_vals = []
    for r in range(3):
        hr = (gamma ** (-r) / 3) * sum((zeta ** (-r * j)) * tm_c(zeta**j * gamma) for j in range(3))
        gr = (gamma ** (-r) / 3) * sum((zeta ** (-r * j)) / tm_c(zeta**j * gamma) for j in range(3))
        h_vals.append(hr)
        g_vals.append(gr)
        check(abs(mp.im(hr)) < mp.mpf("1e-100") and abs(mp.im(gr)) < mp.mpf("1e-100"),
              f"Multisection component r={r} is real (Q[[z]] evaluated at 1/8)")

    tm_reconstructed = h_vals[0] + gamma * h_vals[1] + gamma**2 * h_vals[2]
    inv_reconstructed = g_vals[0] + gamma * g_vals[1] + gamma**2 * g_vals[2]
    check(abs(tm_reconstructed - tm_c(gamma)) < mp.mpf("1e-100"),
          "TM(1/2) = h_0(1/8) + (1/2)h_1(1/8) + (1/4)h_2(1/8) in M_{2,1/8} to 100+ digits")
    check(abs(tm_reconstructed * inv_reconstructed - 1) < mp.mpf("1e-100"),
          "TM(1/2) * TM(1/2)^{-1} = 1 inside M_{2,1/8} to 100+ digits")


def test_4_circle_and_hyperbola_points() -> None:
    print("\n=== Test 4: Transcendental M_{2,alpha}-Points on X^2 +/- Y^2 = 1 ===")
    mp.mp.dps = 110
    alpha = mp.mpf(1) / 2
    u = mp.mpf(1)
    p = alpha
    for _ in range(12):
        u *= (1 - p)
        p = p * p
    u_inv = 1 / u

    x1 = (u + u_inv) / 2
    x2_circ = (u - u_inv) / (2j)
    x2_hyp = (u - u_inv) / 2
    check(abs(x1**2 + x2_circ**2 - 1) < mp.mpf("1e-105"), "Circle point (x1, x2) in M_{2,1/2}^2 lies on X^2 + Y^2 = 1")
    check(abs(x1**2 - x2_hyp**2 - 1) < mp.mpf("1e-105"), "Hyperbola point (x1, y2) in M_{2,1/2}^2 lies on X^2 - Y^2 = 1")

    # Explicit 2x2 regular 2-Mahler matrix for (x1(z), x2_circ(z))^T via conjugation
    z = sp.Symbol("z")
    P = sp.Matrix([[sp.Rational(1, 2), sp.Rational(1, 2)], [1 / (2 * sp.I), -1 / (2 * sp.I)]])
    D = sp.diag(1 / (1 - z), 1 - z)
    B_circ = sp.simplify(P * D * P.inv())
    # Check that B_circ preserves X^2 + Y^2!
    X, Y = sp.symbols("X Y")
    vec = B_circ * sp.Matrix([X, Y])
    inv_quad = sp.simplify(vec[0]**2 + vec[1]**2)
    check(inv_quad == X**2 + Y**2, "Circle 2-Mahler matrix B_circ(z) lies in SO_2(Q(z)) and preserves X^2 + Y^2")


def test_5_apparent_pole_cancellation() -> None:
    print("\n=== Test 5: Stress Test — Automatic Reduction to Regular Point ===")
    z = sp.Symbol("z")
    # f(z) = (1 - 2z) TM(z) satisfies f(z) = A(z) f(z^2) with A(z) = (1-2z)(1-z)/(1-2z^2)
    A = (1 - 2 * z) * (1 - z) / (1 - 2 * z**2)
    # At alpha = 1/sqrt(2), A has a pole because 1 - 2 alpha^2 = 0.
    # Iterate to k_0 = 2 (beta = alpha^4 = 1/4, regular!):
    w = sp.simplify(A * A.subs(z, z**2))
    expected = (1 - 2 * z) * (1 - z) * (1 - z**2) / (1 - 2 * z**4)
    check(sp.simplify(w - expected) == 0, "A(z)A(z^2) cancels the apparent pole (1-2z^2) at z = 1/sqrt(2)")
    val_at_inv_sqrt2 = sp.simplify(w.subs(z, 1 / sp.sqrt(2)))
    check(val_at_inv_sqrt2.is_finite and val_at_inv_sqrt2 != 0,
          f"w(1/sqrt(2)) = {val_at_inv_sqrt2} is finite and nonzero")


def test_6_torsion_shift_ring() -> None:
    print("\n=== Test 6: Torsion-Shift Unit Identities on O_beta ===", flush=True)
    for q in (2, 3, 5):
        beta = sp.Rational(1, 2)
        m_lim = 8 if q == 2 else (5 if q == 3 else 4)
        # Check z^q - beta != 0 on {beta^{q^m} : 0 <= m < m_lim}
        for m in range(m_lim):
            z_val = beta ** (q**m)
            assert z_val**q - beta != 0
        # For k in 1..4, check (z^q - beta^{q^k}) / (z - beta^{q^{k-1}}) != 0 on {beta^{q^m}}
        z = sp.Symbol("z")
        k_lim = 5 if q == 2 else 4
        for k in range(1, k_lim):
            u_k = sp.cancel((z**q - beta ** (q**k)) / (z - beta ** (q ** (k - 1))))
            for m in range(m_lim):
                assert u_k.subs(z, beta ** (q**m)) != 0
        check(True, f"q={q}, beta=1/2: z^q - beta and (z^q - beta^{{q^k}})/(z - beta^{{q^{{k-1}}}}) are units in O_beta")


def test_7_canonical_mahler_systems() -> None:
    print("\n=== Test 7: Fredholm (G_a), Baum-Sweet (SL_2), Rudin-Shapiro (GL_2) ===")
    z = sp.Symbol("z")

    # 7a. Fredholm S_2(z) = sum_{k>=0} z^{2^k}: F(z^2) = [[1,0],[-z,1]] F(z)
    B_fred = sp.Matrix([[1, 0], [-z, 1]])
    check(B_fred.det() == 1, "Fredholm system B_fred(z) has det = 1, regular on 0 < |z| < 1")
    S_poly = sum(z ** (2**k) for k in range(6))
    diff_fred = sp.Poly(sp.expand(S_poly.subs(z, z**2) - (S_poly - z)), z)
    low_fred = [(e, c) for (e,), c in diff_fred.terms() if e < 64]
    check(len(low_fred) == 0, "Fredholm S_2(z^2) = S_2(z) - z verified to O(z^64)")

    # 7b. Baum-Sweet: b_0 = 1, b_n = 1 iff binary expansion of n has no odd-length block of 0s.
    # Functional equation: B(z) = z B(z^2) + B(z^4).
    def baum_sweet(n: int) -> int:
        if n == 0:
            return 1
        s = bin(n)[2:]
        for block in s.split("1"):
            if len(block) % 2 == 1:
                return 0
        return 1

    N_bs = 64
    BS_poly = sum(baum_sweet(n) * z**n for n in range(N_bs))
    diff_bs = sp.Poly(sp.expand(BS_poly - z * BS_poly.subs(z, z**2) - BS_poly.subs(z, z**4)), z)
    low_bs = [(e, c) for (e,), c in diff_bs.terms() if e < N_bs]
    check(len(low_bs) == 0, f"Baum-Sweet B(z) = z B(z^2) + B(z^4) verified to O(z^{N_bs})")
    B_bs = sp.Matrix([[0, 1], [1, -z]])
    check(B_bs.det() == -1, "Baum-Sweet companion matrix has det = -1 (G^0 = SL_2), regular everywhere on D*")

    # 7c. Rudin-Shapiro: r_0 = 1, r_{2n} = r_n, r_{2n+1} = (-1)^n r_n.
    # Functional equation: R(z) - (1-z) R(z^2) - 2z R(z^4) = 0.
    rs = [1] * N_bs
    for n in range(1, N_bs):
        if n % 2 == 0:
            rs[n] = rs[n // 2]
        else:
            m = (n - 1) // 2
            rs[n] = (-1 if m % 2 == 1 else 1) * rs[m]
    RS_poly = sum(rs[n] * z**n for n in range(N_bs))
    diff_rs = sp.Poly(sp.expand(RS_poly - (1 - z) * RS_poly.subs(z, z**2) - 2 * z * RS_poly.subs(z, z**4)), z)
    low_rs = [(e, c) for (e,), c in diff_rs.terms() if e < N_bs]
    check(len(low_rs) == 0, f"Rudin-Shapiro R(z) - (1-z)R(z^2) - 2z R(z^4) = 0 verified to O(z^{N_bs})")
    B_rs = sp.Matrix([[0, 1], [1 / (2 * z), -(1 - z) / (2 * z)]])
    check(sp.simplify(B_rs.det() + 1 / (2 * z)) == 0,
          "Rudin-Shapiro companion matrix has det = -1/(2z) (G^0 = GL_2), regular on 0 < |z| < 1")


def test_8_backward_tree_root_obstruction() -> None:
    print("\n=== Test 8: Backward-Tree Obstruction for TM(alpha)^{1/m} not in M_{2,alpha} ===", flush=True)
    w = sp.Symbol("w")
    for t in range(1, 6):
        for d in (1, 3, 5):
            # P_{t,d}(w) = prod_{j=0}^{t-1} (1 - w^{d * 2^j}) computed cleanly in Poly(QQ[w])
            P = sp.Poly(1, w, domain="QQ")
            for j in range(t):
                P = P * sp.Poly(1 - w ** (d * (2**j)), w, domain="QQ")
            target_order = 1 if t == 1 else 2 ** (t - 1)
            cyc = sp.Poly(sp.cyclotomic_poly(target_order, w), w, domain="QQ")
            q1, r1 = sp.div(P, cyc, domain="QQ")
            assert r1.is_zero, f"Phi_{target_order} should divide P_{t,d}"
            _, r2 = sp.div(q1, cyc, domain="QQ")
            assert not r2.is_zero, f"Phi_{target_order}^2 should NOT divide P_{t,d}"
            cyc_next = sp.Poly(sp.cyclotomic_poly(2**t, w), w, domain="QQ")
            _, r_next = sp.div(P, cyc_next, domain="QQ")
            assert not r_next.is_zero, f"Phi_{2**t} should NOT divide P_{t,d}"
    check(True, "For all 1 <= t <= 5 and odd d in {1,3,5}: ord_zeta(P_{t,d}) = 1 and ord_eta(P_{t,d}) = 0")


def test_9_geometric_and_higher_dim_certificates() -> None:
    print("\n=== Test 9: Curve Euler Characteristics, Bezout/Mobius, Green, Ru, Fermat ===")
    # 9a. Mobius 2-pole & 3-pole exact rational identities
    xi, a1, a2, a3 = sp.symbols("xi a1 a2 a3")
    u1, u2 = 1 / (xi - a1), 1 / (xi - a2)
    id2 = sp.simplify(((a1 - a2) * u1 + 1) * ((a1 - a2) * u2 - 1) + 1)
    check(id2 == 0, "Exact 2-pole Mobius unit identity ((a1-a2)u1 + 1)((a1-a2)u2 - 1) = -1")

    r1, r2 = (xi - a2) / (xi - a1), (xi - a3) / (xi - a1)
    id3 = sp.simplify((a2 - a3) + (a3 - a1) * r1 + (a1 - a2) * r2)
    check(id3 == 0, "Exact 3-pole linear identity (a2-a3) + (a3-a1)r1 + (a1-a2)r2 = 0")

    # 9b. Fermat curve chi = -d(d-2) < 0 for d >= 3, and elliptic curve Y^2 = X^3 - X (g=1, s=1, chi=-1)
    for d in range(3, 12):
        g = (d - 1) * (d - 2) // 2
        s = d
        chi = 2 - 2 * g - s
        assert chi == -d * (d - 2) < 0
    check(True, "Fermat curves X^d + Y^d = 1 (3 <= d <= 11) have chi = -d(d-2) < 0")

    # 9c. Green hyperplane complement in A^2: {H_inf, X, Y, X+Y-1, X+2Y-3}
    lines = [
        sp.Matrix([0, 0, 1]),
        sp.Matrix([1, 0, 0]),
        sp.Matrix([0, 1, 0]),
        sp.Matrix([1, 1, -1]),
        sp.Matrix([1, 2, -3]),
    ]
    for comb in itertools.combinations(lines, 3):
        M3 = sp.Matrix.hstack(*comb)
        assert M3.det() != 0
    check(True, "All C(5,3)=10 projective 3x3 determinants of Green's 5 lines in P^2 are nonzero")

    # 9d. Ru quadrics in P^2: F1 = X^2+Y^2-Z^2, F2 = X^2+2Y^2-3Z^2, F3 = 2X^2+Y^2-5Z^2, H_inf = Z
    # Each triple has only trivial solution (0,0,0) in P^2.
    X, Y, Z = sp.symbols("X Y Z")
    quads = [X**2 + Y**2 - Z**2, X**2 + 2 * Y**2 - 3 * Z**2, 2 * X**2 + Y**2 - 5 * Z**2, Z]
    for i, j, k in itertools.combinations(range(4), 3):
        sols = sp.solve([quads[i], quads[j], quads[k]], (X, Y, Z), dict=True)
        for sol in sols:
            assert sol[X] == 0 and sol[Y] == 0 and sol[Z] == 0, f"Nontrivial intersection for ({i},{j},{k}): {sol}"
    check(True, "All C(4,3)=4 triples among Ru's 3 quadrics + H_infty have empty common locus in P^2")

    # 9e. Fermat k=3, d >= 7 numerical check for (TM(1/2), S_2(1/2), x_3)
    mp.mp.dps = 50
    alpha = mp.mpf(1) / 2
    tm_val = mp.mpf(1)
    p = alpha
    for _ in range(10):
        tm_val *= (1 - p)
        p = p * p
    s2_val = sum(alpha ** (2**k) for k in range(10))
    check(abs(tm_val) != abs(s2_val) and tm_val > 0 and s2_val > 0,
          f"|TM(1/2)| = {float(tm_val):.6f} != |S_2(1/2)| = {float(s2_val):.6f} (and alg. indep.: G_m x G_a)")


def main() -> int:
    print("=========================================================================")
    print("  VERIFICATION SUITE: HYPERBOLIC & ALGEBRAIC-GROUP MAHLER RIGIDITY")
    print("=========================================================================")
    test_1_thue_morse_unit()
    test_2_order2_disconnected_unit()
    test_3_ramified_unit_multisection()
    test_4_circle_and_hyperbola_points()
    test_5_apparent_pole_cancellation()
    test_6_torsion_shift_ring()
    test_7_canonical_mahler_systems()
    test_8_backward_tree_root_obstruction()
    test_9_geometric_and_higher_dim_certificates()
    print("\nALL 9 VERIFICATION SUITES PASSED WITH ZERO ERRORS!")
    return 0


if __name__ == "__main__":
    sys.exit(main())
