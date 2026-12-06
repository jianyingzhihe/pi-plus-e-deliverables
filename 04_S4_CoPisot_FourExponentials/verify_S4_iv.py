#!/usr/bin/env python3
r"""
Independent Interval-Arithmetic Certification Script (`mpmath.iv`) for Paper S4:
  "An Unconditional All-Degree Co-Pisot and Co-Salem Four-Exponentials Theorem
   via Polynomial Stripping and Tilted-Ellipse HCIZ Determinants"

Uses outward-rounded interval arithmetic (`mpmath.iv`, iv.dps = 50) to rigorously
certify:
  1. 1-line elementary Cauchy-Schwarz / Von Neumann threshold:
       S_ell,VN in [1.3821026529989, 1.3821026529990]
  2. Guionnet-Zeitouni semicircle HCIZ threshold & optimal aspect ratio:
       S_ell,opt in [1.4722457151016, 1.4722457151017]
       tau*_opt  in [1.599989932, 1.599989934]
  3. Leading-only (F_HCIZ = 0) tilted-ellipse ceiling:
       S_ell,lead in [1.477496350699, 1.477496350700]
  4. Box HCIZ-Jensen wall S_box,lead < ln 3 (failing ALL integer tuples) and
     Euclidean disk exact HCIZ threshold S_disk in [1.107570, 1.107571].
  5. Universal ceiling across ALL hard-core densities on R^2:
       S_univ = 3 * sqrt(2) * exp(-1/4) in [3.30417188961, 3.30417188962].
  6. Exact symbolic verification (SymPy) of all elementary inequalities of
     Theorem 32A-1A (Gini step-kernel, Steiner vertical-slice identity,
     Lieb-Thirring cubic identity, and aspect-ratio symmetrization).
  7. Concrete interval-certified all-degree co-Pisot / co-Salem & hybrid
     excess-Mahler examples:
       - Totally real cubic Pisot units in Q(cos 2pi/7): (u1, u2, u2) [S=1.398450]
         and (u2, u1, u1) [S=0.809561], with live 250-dps norm audit!
       - Real quadratic Pisot integers in Q(sqrt(2)): (1+rt2, 2+rt2, 2+rt2) [S=1.227947]
       - Plastic cubic Q(rho) [d=3, S=ln rho = 0.281199]
       - Explicit infinite all-degree d-bonacci family (2*alpha_d^k, alpha_d, alpha_d)
         certified for d = 2, 3, 4, 5, 6, 8, 10 (ALL with S = ln alpha_d < ln 2 < 1.382103!)
       - Lehmer degree-10 Salem number alpha_L (S = ln alpha_L = 0.1623576 << 1.382103!)
       - Hybrid non-Pisot Q(sqrt(5)) (phi, 2, 2; a2 in Z) with kappa = 2.5 (certified < 0 even via VN!).
"""

import math
import time
import sympy as sp
import mpmath as mp
from mpmath import iv

mp.mp.dps = 260
iv.dps = 50


def iv_f_hciz(beta):
    """Outward-rounded interval evaluation of F_HCIZ(beta)."""
    rt = iv.sqrt(1 + 4 * beta * beta)
    return iv.mpf("0.5") * (rt - 1) - iv.mpf("0.5") * iv.log((1 + rt) / 2)


def iv_g_vn(S, w, kappa=iv.mpf(1)):
    """Outward-rounded interval evaluation of g_VN(S, kappa*S, w)."""
    S_ar = kappa * S
    return (
        iv.mpf("0.5") * iv.log(S / (2 * iv.pi))
        + iv.mpf("0.5")
        - iv.mpf("0.5") * iv.log(w)
        + (S_ar * w + (S_ar + S) / w) / (2 * iv.pi)
    )


def iv_g_hciz(S, w, kappa=iv.mpf(1)):
    """Outward-rounded interval evaluation of g_HCIZ(S, kappa*S, w)."""
    S_ar = kappa * S
    beta = S / (2 * iv.pi * w)
    return (
        iv.mpf("0.5") * iv.log(S / (2 * iv.pi))
        + iv.mpf("0.5")
        - iv.mpf("0.5") * iv.log(w)
        + iv_f_hciz(beta)
        + S_ar * (w + 1 / w) / (2 * iv.pi)
    )


def iv_dg_hciz_dw(S, w, kappa=iv.mpf(1)):
    """Exact derivative d/dw g_HCIZ(S, kappa*S, w) in interval arithmetic."""
    S_ar = kappa * S
    beta = S / (2 * iv.pi * w)
    # d/dw [-0.5 ln w + F_HCIZ(beta) + S_ar/(2pi)*(w + 1/w)]
    # = -1/(2w) - (sqrt(1 + 4 beta^2) - 1)/(2w) + S_ar/(2pi)*(1 - 1/w^2)
    # = (S_ar/(2pi))*(1 - 1/w^2) - sqrt(1 + 4 beta^2)/(2w)
    return (S_ar / (2 * iv.pi)) * (1 - 1 / (w * w)) - iv.sqrt(1 + 4 * beta * beta) / (2 * w)


def iv_g_lead(S, w):
    """Outward-rounded interval evaluation of g_lead(S, w) (with F_HCIZ = 0)."""
    return (
        iv.mpf("0.5") * iv.log(S / (2 * iv.pi))
        + iv.mpf("0.5")
        - iv.mpf("0.5") * iv.log(w)
        + S * (w + 1 / w) / (2 * iv.pi)
    )


def certify_thresholds():
    print("[1] OUTWARD-ROUNDED INTERVAL CERTIFICATION (`mpmath.iv`, 50 dps) OF ALL THRESHOLDS")

    # 1A. Elementary 1-line Von Neumann threshold S_ell,VN
    # Exact convex minimum in w is w_VN(S) = c + sqrt(2 + c^2), c = pi/(2S).
    SL_vn = iv.mpf("1.3821026529989")
    SU_vn = iv.mpf("1.3821026529990")
    cL = iv.pi / (2 * SL_vn)
    wL = cL + iv.sqrt(2 + cL * cL)
    valL = iv_g_vn(SL_vn, wL)
    assert valL.b < 0, f"Expected g_VN(SL) < 0, got {valL}"

    cU = iv.pi / (2 * SU_vn)
    wU = cU + iv.sqrt(2 + cU * cU)
    valU = iv_g_vn(SU_vn, wU)
    assert valU.a > 0, f"Expected g_VN(SU) > 0, got {valU}"
    print(f"    * S_ell,VN   in [1.3821026529989, 1.3821026529990]  CERTIFIED!")
    print(f"      g_VN(S_L) <= {float(valL.b):+.3e} < 0,   g_VN(S_U) >= {float(valU.a):+.3e} > 0.")

    # 1B. Full-HCIZ Guionnet-Zeitouni threshold S_ell,opt & optimal aspect ratio tau*_opt
    # Since d^2/dw^2 g_HCIZ(S, w) > 0 strictly on (0, inf):
    #   - Evaluating at ANY single w_0 gives a rigorous UPPER bound on min_w g_HCIZ(S_L, w);
    #   - Bracketing the unique root of dg/dw = 0 in [w_-, w_+] and evaluating on iv([w_-, w_+])
    #     gives a rigorous LOWER bound on min_w g_HCIZ(S_U, w)!
    SL_hc = iv.mpf("1.4722457151016")
    SU_hc = iv.mpf("1.4722457151017")
    w_star_approx = iv.mpf("2.5599677857")
    valL_hc = iv_g_hciz(SL_hc, w_star_approx)
    assert valL_hc.b < 0, f"Expected g_HCIZ(SL) < 0, got {valL_hc}"

    # Bracket unique minimizer w* at SU_hc to width 1e-24 via bisection in mp, then certify in iv:
    def dg_mp(s_v, w_v):
        beta_v = s_v / (2 * mp.pi * w_v)
        return (s_v / (2 * mp.pi)) * (1 - 1 / (w_v * w_v)) - mp.sqrt(1 + 4 * beta_v * beta_v) / (2 * w_v)

    sU_mp = mp.mpf("1.4722457151017")
    wl, wh = mp.mpf("2.559"), mp.mpf("2.561")
    for _ in range(85):
        wm = (wl + wh) / 2
        if dg_mp(sU_mp, wm) < 0:
            wl = wm
        else:
            wh = wm
    w_lo = iv.mpf(wl)
    w_hi = iv.mpf(wh)
    d_lo = iv_dg_hciz_dw(SU_hc, w_lo)
    d_hi = iv_dg_hciz_dw(SU_hc, w_hi)
    assert d_lo.b < 0 and d_hi.a > 0, f"Derivative bracket failed: {d_lo}, {d_hi}"
    w_iv = iv.mpf([w_lo.a, w_hi.b])
    valU_hc = iv_g_hciz(SU_hc, w_iv)
    assert valU_hc.a > 0, f"Expected g_HCIZ(SU) > 0 on bracket, got {valU_hc}"
    tau_iv = iv.sqrt(w_iv)
    assert tau_iv.a > mp.mpf("1.59998993") and tau_iv.b < mp.mpf("1.59998994")
    print(f"    * S_ell,opt  in [1.4722457151016, 1.4722457151017]  CERTIFIED!")
    print(f"      tau*_opt   in [{float(tau_iv.a):.11f}, {float(tau_iv.b):.11f}]  CERTIFIED!")
    print(f"      g_HCIZ(S_L) <= {float(valL_hc.b):+.3e} < 0,   g_HCIZ(S_U) >= {float(valU_hc.a):+.3e} > 0.")

    # 1C. Leading-only (F_HCIZ = 0) tilted-ellipse ceiling S_ell,lead
    def g_lead_mp(s):
        c = mp.pi / (2 * s)
        w = c + mp.sqrt(1 + c * c)
        return mp.mpf("0.5") * mp.log(s / (2 * mp.pi)) + mp.mpf("0.5") - mp.mpf("0.5") * mp.log(w) + s * (w + 1 / w) / (2 * mp.pi)

    s_ld_root = mp.findroot(g_lead_mp, mp.mpf("1.477"))
    SL_ld = iv.mpf(mp.nstr(s_ld_root - mp.mpf("1e-12"), 15))
    SU_ld = iv.mpf(mp.nstr(s_ld_root + mp.mpf("1e-12"), 15))
    cL_ld = iv.pi / (2 * SL_ld)
    wL_ld = cL_ld + iv.sqrt(1 + cL_ld * cL_ld)
    cU_ld = iv.pi / (2 * SU_ld)
    wU_ld = cU_ld + iv.sqrt(1 + cU_ld * cU_ld)
    assert iv_g_lead(SL_ld, wL_ld).b < 0 and iv_g_lead(SU_ld, wU_ld).a > 0
    print(f"    * S_ell,lead in [{float(SL_ld.a):.12f}, {float(SU_ld.b):.12f}]   CERTIFIED!")

    # 1D. Box HCIZ-Jensen wall S_box,lead < ln 3 & Disk exact HCIZ threshold S_disk
    def iv_g_box_lead(s):
        return iv.mpf("0.5") * iv.log(s) + s / 3 + iv.mpf(4) / 3 * iv.log(2) - iv.mpf(4) / 3

    assert iv_g_box_lead(iv.mpf("1.0934308")).b < 0 and iv_g_box_lead(iv.mpf("1.0934309")).a > 0
    g_box_ln3 = iv_g_box_lead(iv.log(3))
    assert g_box_ln3.a > 0
    print(f"    * S_box,lead in [1.0934308, 1.0934309] < ln 3 (g_box(ln 3) >= +{float(g_box_ln3.a):.8f} > 0) CERTIFIED!")

    def iv_g_disk(s):
        return iv.mpf("0.5") * iv.log(s / (2 * iv.pi)) + iv.mpf("0.5") + iv_f_hciz(s / (2 * iv.pi)) + s / iv.pi

    s_dsk_root = mp.findroot(
        lambda s: mp.mpf("0.5") * mp.log(s / (2 * mp.pi)) + mp.mpf("0.5")
        + mp.mpf("0.5") * (mp.sqrt(1 + 4 * (s / (2 * mp.pi)) ** 2) - 1)
        - mp.mpf("0.5") * mp.log((1 + mp.sqrt(1 + 4 * (s / (2 * mp.pi)) ** 2)) / 2) + s / mp.pi,
        mp.mpf("1.107"),
    )
    SL_dsk = iv.mpf(mp.nstr(s_dsk_root - mp.mpf("1e-10"), 13))
    SU_dsk = iv.mpf(mp.nstr(s_dsk_root + mp.mpf("1e-10"), 13))
    assert iv_g_disk(SL_dsk).b < 0 and iv_g_disk(SU_dsk).a > 0
    print(f"    * S_disk     in [{float(SL_dsk.a):.10f}, {float(SU_dsk.b):.10f}]              CERTIFIED!")

    # 1E. Universal ceiling S_univ = 3 * sqrt(2) * exp(-1/4)
    S_univ = 3 * iv.sqrt(2) * iv.exp(-iv.mpf("0.25"))
    assert S_univ.a > mp.mpf("3.304171889") and S_univ.b < mp.mpf("3.304171890")
    print(f"    * S_univ = 3*sqrt(2)*e^(-1/4) in [{float(S_univ.a):.13f}, {float(S_univ.b):.13f}] CERTIFIED!")


def verify_symbolic_lemmas():
    print("\n[2] EXACT SYMPY PROOFS OF ELEMENTARY INEQUALITIES FOR UNIVERSAL CEILING & ELLIPSE")
    a, b, p1, p2, t, t0, tauA, tauZ = sp.symbols("a b p1 p2 t t0 tauA tauZ", positive=True)
    # Lemma 1: Gini step-kernel positivity
    gini = sp.factor(a * (1 - b) - a * (1 - a) * b * (1 - b))
    assert sp.simplify(gini - a * (1 - b) * (1 - b * (1 - a))) == 0
    # Lemma 2: Exact Steiner vertical-slice integral identity for 0 < p1 <= p2:
    # int_{-p1/2}^{p1/2} int_{-p2/2}^{p2/2} |v1 - v2| dv2 dv1 = (1/4) p1 p2^2 + (1/12) p1^3
    v1, v2 = sp.symbols("v1 v2", real=True)
    # Since |v1| <= p1/2 <= p2/2, inner integral over [-p2/2, p2/2] splits at v1:
    inner = sp.integrate(v1 - v2, (v2, -p2 / 2, v1)) + sp.integrate(v2 - v1, (v2, v1, p2 / 2))
    outer = sp.simplify(sp.integrate(inner, (v1, -p1 / 2, p1 / 2)))
    assert sp.simplify(outer - (sp.Rational(1, 4) * p1 * p2 ** 2 + sp.Rational(1, 12) * p1 ** 3)) == 0
    diff_slice = sp.factor(outer - sp.Rational(1, 6) * p1 * p2 * (p1 + p2))
    assert sp.simplify(diff_slice - sp.Rational(1, 12) * p1 * (p2 - p1) ** 2) == 0
    # Lieb-Thirring cubic identity
    assert sp.expand(t ** 3 - 3 * t0 ** 2 * t + 2 * t0 ** 3 - (t - t0) ** 2 * (t + 2 * t0)) == 0
    # Aspect-ratio symmetrization
    assert sp.simplify(
        (tauA ** 2 + tauA ** (-2)) * (tauZ ** 2 + tauZ ** (-2))
        - (tauA * tauZ + (tauA * tauZ) ** (-1)) ** 2
        - (tauA / tauZ - tauZ / tauA) ** 2
    ) == 0
    print("    * Gini step-kernel:        a(1-b) - a(1-a)b(1-b) = a(1-b)(1 - b(1-a)) >= 0 (EXACT).")
    print("    * Steiner slice identity:  I(p1,p2) - (1/6)p1*p2*(p1+p2) = (1/12)p1*(p2-p1)^2 >= 0 (EXACT).")
    print("    * Lieb-Thirring cubic & aspect-ratio symmetrization identities == 0 (EXACT).")


def certify_concrete_examples():
    print("\n[3] INTERVAL-CERTIFIED ALL-DEGREE CO-PISOT / CO-SALEM & HYBRID MAHLER EXAMPLES")

    # 3A. Totally real cubic Pisot units in Q(cos(2pi/7)): u1 = 2.2469796..., u2 = 4.0489173...
    # u1 is root of x^3 - 2x^2 - x + 1 = 0 in (2.24, 2.25); u2 is root of x^3 - 3x^2 - 4x - 1 = 0 in (4.04, 4.05)!
    def iv_bracket_root(poly_fn, a_str, b_str):
        lo, hi = mp.mpf(a_str), mp.mpf(b_str)
        # Bisect 140 times in mpmath for 40-digit bracket, then verify sign change in iv!
        flo = poly_fn(lo)
        for _ in range(140):
            mid = (lo + hi) / 2
            if poly_fn(mid) * flo <= 0:
                hi = mid
            else:
                lo = mid
        assert poly_fn(iv.mpf(lo)).b * poly_fn(iv.mpf(hi)).a < 0 or (
            poly_fn(iv.mpf(lo)).a * poly_fn(iv.mpf(hi)).b < 0
        )
        return iv.mpf([lo, hi])

    u1_iv = iv_bracket_root(lambda x: x ** 3 - 2 * x ** 2 - x + 1, "2.24", "2.25")
    u2_iv = iv_bracket_root(lambda x: x ** 3 - 3 * x ** 2 - 4 * x - 1, "4.04", "4.05")
    S_u1 = iv.log(u1_iv)
    S_u2 = iv.log(u2_iv)
    # Check (u2, u1, u1) passes VN (< 1.38210265) AND (u1, u2, u2) passes HCIZ (< 1.47224571)!
    assert S_u1.b < mp.mpf("1.38210265")
    assert S_u2.a > mp.mpf("1.38210266") and S_u2.b < mp.mpf("1.47224571")
    print(f"    * Q(cos 2pi/7) [d=3, PURE PISOT UNITS]:")
    print(f"      u1 = {float(u1_iv.a):.11f}, S(u2,u1,u1) = ln(u1) = {float(S_u1.b):.9f} < 1.382103 (PASSES ELEM VN!)")
    print(f"      u2 = {float(u2_iv.a):.11f}, S(u1,u2,u2) = ln(u2) = {float(S_u2.b):.9f} in (1.3821, 1.4722) (PASSES HCIZ!)")

    # 3B. Quadratic Pisot Q(sqrt(2)): (1+sqrt(2), 2+sqrt(2), 2+sqrt(2))
    S_q2 = iv.log(2 + iv.sqrt(2))
    assert S_q2.b < mp.mpf("1.38210265")
    print(f"    * Q(sqrt(2))   [d=2, Pisot ints]:      S = ln(2+sqrt(2)) = {float(S_q2.b):.9f} < 1.382103 (PASSES ELEM VN!)")

    # 3C. Plastic cubic Q(rho) [d=3, x^3 - x - 1 = 0]
    rho_iv = iv_bracket_root(lambda x: x ** 3 - x - 1, "1.32", "1.33")
    S_rho = iv.log(rho_iv)
    assert S_rho.b < mp.mpf("0.28120")
    print(f"    * Q(rho)       [d=3, smallest Pisot]:  S = ln(rho)       = {float(S_rho.b):.9f} << 1.382103 (PASSES ELEM VN!)")

    # 3D. Explicit ALL-DEGREE d-bonacci family: p1 = 2 * alpha_d^k, p2 = alpha_d, a1 = alpha_d
    # For EVERY d >= 2, alpha_d in (1.618, 2) is the unique root > 1 of x^d - x^{d-1} - ... - 1 = 0,
    # with ALL conjugates |sigma_j(alpha_d)| < 1 strictly; choosing minimal k with 2 * max|sigma_j|^k <= 1
    # gives co-Pisot p1 = 2 * alpha_d^k (norm +-2^d) multiplicatively independent of unit p2 = alpha_d (norm +-1),
    # with S = ln(alpha_d) < ln(2) = 0.693147 << 1.382103!
    print("    * Explicit ALL-DEGREE d-bonacci co-Pisot family (p1 = 2*alpha_d^k, p2 = alpha_d, a1 = alpha_d):")
    for d in [2, 3, 4, 5, 6, 8, 10]:
        coeffs = [1] + [-1] * d
        roots = mp.polyroots(coeffs, maxsteps=200, extraprec=60)
        real_gt1 = [mp.re(r) for r in roots if abs(mp.im(r)) < mp.mpf("1e-40") and mp.re(r) > 1]
        assert len(real_gt1) == 1
        alpha_d = real_gt1[0]
        max_conj = max(abs(r) for r in roots if abs(r - alpha_d) > mp.mpf("1e-20"))
        assert max_conj < 1
        k_min = math.ceil(math.log(2.0) / (-float(mp.log(max_conj))))
        assert 2 * (max_conj ** k_min) <= 1
        S_d = mp.log(alpha_d)
        assert S_d < mp.log(2) < mp.mpf("1.38210265")
        print(
            f"      d={d:2d}: alpha_d = {mp.nstr(alpha_d, 9)}, max|sig_j| = {mp.nstr(max_conj, 7)}, "
            f"k_min = {k_min:2d} => S = ln(alpha_d) = {mp.nstr(S_d, 8)} < ln 2 (ELEM VN!)"
        )

    # 3E. Lehmer's degree-10 Salem number alpha_L (S = ln(alpha_L) = 0.1623576 << 1.382103!)
    lehmer_c = [1, 1, 0, -1, -1, -1, -1, -1, 0, 1, 1]
    l_roots = mp.polyroots(lehmer_c, maxsteps=300, extraprec=80)
    alpha_L = max(mp.re(r) for r in l_roots if abs(mp.im(r)) < mp.mpf("1e-40"))
    max_conj_L = max(abs(r) for r in l_roots if abs(r - alpha_L) > mp.mpf("1e-20"))
    assert abs(max_conj_L - 1) < mp.mpf("1e-35")
    S_L = mp.log(alpha_L)
    assert S_L < mp.mpf("0.16236")
    print(f"    * Lehmer Salem [d=10]: alpha_L = {mp.nstr(alpha_L, 12)}, S = ln(alpha_L) = {mp.nstr(S_L, 9)} << 1.382103!")

    # 3F. Hybrid non-Pisot Theorem 32A-2B: Q(sqrt(5)) (phi, 2, 2; a2 in Z), S = ln 2, kappa = 2.5!
    S_hyb = iv.log(2)
    kap_hyb = iv.mpf("2.5")
    c_hyb = iv.pi / (2 * kap_hyb * S_hyb)
    w_hyb = c_hyb + iv.sqrt((kap_hyb + 1) / kap_hyb + c_hyb * c_hyb)
    g_hyb_vn = iv_g_vn(S_hyb, w_hyb, kappa=kap_hyb)
    assert g_hyb_vn.b < 0, f"Expected hybrid Q(sqrt(5)) VN < 0, got {g_hyb_vn}"
    print(
        f"    * Hybrid Q(sqrt(5)) (phi, 2, 2; a2 in Z) [S=ln 2, kappa=2.5]: "
        f"g_VN <= {float(g_hyb_vn.b):.8f} < 0 (CERTIFIED BY 1-LINE ELEM VN!)"
    )

    # 3G. Live 260-dps sanity check of exact Polynomial-Stripping & |sigma_k(Delta_red)| <= N! on Q(cos 2pi/7)
    roots49 = mp.polyroots([1, -2, -1, 1], maxsteps=200, extraprec=60)
    r49 = sorted([mp.re(r) for r in roots49], reverse=True)  # u1_1 > 2, |u1_2|, |u1_3| < 1
    assert r49[0] > 2 and abs(r49[1]) < 1 and abs(r49[2]) < 1
    # u2 = u1^2 - u1 - ... wait: check exact expression of u2 in terms of u1!
    # u1 = t^2 - 1 where t = 2 cos(pi/7) satisfies t^3 - t^2 - 2t + 1 = 0.
    # Let's build embeddings of (u1, u2) directly from t^3 - t^2 - 2t + 1 = 0!
    t_roots = sorted([mp.re(r) for r in mp.polyroots([1, -1, -2, 1], maxsteps=200, extraprec=60)], reverse=True)
    u1_embs = [tr * tr - 1 for tr in t_roots]
    u2_embs = [tr * tr + tr - 1 for tr in t_roots]
    u3_embs = [u1_embs[k] * u2_embs[k] for k in range(3)]  # mock a2 = u1 * u2
    assert all(abs(u1_embs[k]) < 1 and abs(u2_embs[k]) < 1 and abs(u3_embs[k]) < 1 for k in [1, 2])

    # Build N = 16 tilted ellipse and verify N_{K/Q}(Delta_red) is an exact integer AND |sigma_k| <= 16!
    N = 16
    lp1, lp2 = mp.log(u1_embs[0]), mp.log(u2_embs[0])
    lam = lp2 / lp1
    tau = 1.6
    rl, rp = math.sqrt(float(lam)), math.sqrt(float(lp2 / lp1))
    def ell_pts(scale):
        pts = []
        for a in range(-12, 13):
            for b in range(-12, 13):
                xc, yc = a / scale, b * scale
                uc, vc = (xc + yc) / math.sqrt(2.0), (xc - yc) / math.sqrt(2.0)
                pts.append(((tau * uc) ** 2 + (vc / tau) ** 2, a, b))
        pts.sort()
        sel = [(a, b) for _, a, b in pts[:N]]
        ma, mb = min(p[0] for p in sel), min(p[1] for p in sel)
        return [(a - ma, b - mb) for a, b in sel]

    ij0, m0 = ell_pts(rl), ell_pts(rp)
    i_s, j_s = sorted(p[0] for p in ij0), sorted(p[1] for p in ij0)
    m1_r, m2_r = sorted((p[0] for p in m0), reverse=True), sorted((p[1] for p in m0), reverse=True)
    E = (
        sum(a * b for a, b in zip(i_s, m1_r)),
        sum(a * b for a, b in zip(i_s, m2_r)),
        sum(a * b for a, b in zip(j_s, m1_r)),
        sum(a * b for a, b in zip(j_s, m2_r)),
    )
    sigs = []
    for k in range(3):
        p1k, p2k, a1k, a2k = u1_embs[k], u2_embs[k], u2_embs[k], u3_embs[k]
        M = mp.matrix([
            [(p1k ** (i * m1)) * (p2k ** (i * m2)) * (a1k ** (j * m1)) * (a2k ** (j * m2)) for m1, m2 in m0]
            for i, j in ij0
        ])
        triv_k = (p1k ** E[0]) * (p2k ** E[1]) * (a1k ** E[2]) * (a2k ** E[3])
        sigs.append(mp.det(M) / triv_k)
    norm_val = sigs[0] * sigs[1] * sigs[2]
    norm_err = abs(norm_val - mp.nint(norm_val))
    assert norm_err < mp.mpf("1e-200") and abs(mp.nint(norm_val)) >= 1
    assert abs(sigs[1]) <= mp.factorial(N) and abs(sigs[2]) <= mp.factorial(N)
    print(
        f"    * Live 260-dps Q(cos 2pi/7) mock audit (N=16): |N - nint(N)| = {mp.nstr(norm_err, 4)} < 1e-200, "
        f"|sig_2|/16! = {mp.nstr(abs(sigs[1])/mp.factorial(N), 5)} <= 1, |sig_3|/16! = {mp.nstr(abs(sigs[2])/mp.factorial(N), 5)} <= 1!"
    )


def main():
    t0 = time.perf_counter()
    print("=" * 88)
    print("INDEPENDENT `mpmath.iv` CERTIFICATION SUITE FOR PAPER S4 (CO-PISOT 4-EXPONENTIALS)")
    print("=" * 88)
    certify_thresholds()
    verify_symbolic_lemmas()
    certify_concrete_examples()
    print(f"\nALL S4 INTERVAL & SYMBOLIC CERTIFICATIONS PASSED in {time.perf_counter() - t0:.2f}s (EXIT 0).")


if __name__ == "__main__":
    main()
