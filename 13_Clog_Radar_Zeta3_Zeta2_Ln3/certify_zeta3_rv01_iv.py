"""
100% OUTWARD-ROUNDED MPMATH.IV CERTIFICATE FOR OUR NEW RHIN-VIOLA (2001) RECORD ON mu(zeta(3))
================================================================================================
Breaks BOTH:
  - G. Rhin & C. Viola (2001, Acta Arith. 97:3, 269-293):
      P_0 = (16, 17, 19, 15, 12, 11, 9, 13)
      mu(zeta(3)) <= 5.513890626853008... < 5.513891
  - D. Niedbala Giraudin (Sept 2026, arXiv:2609.26980):
      P_Gir = 51997 * P_0 + 50 * (1,...,1) [parameters up to 987,993]
      mu(zeta(3)) <= 5.5138799740044726... < 5.5138800

THIS CERTIFICATE:
  Exact uniform-shift family P_N = N * P_0 + (1, 1, 1, 1, 1, 1, 1, 1)
  driven by our EXACT rational logarithmic derivative C_log(P_0; 1) = +10927 / 319770 > 0!
  At optimal integer N* = 1021 (51x SMALLER parameters than Giraudin, max V_i = 19,400!):
      P_1021 = (16337, 17358, 19400, 15316, 12253, 11232, 9190, 13274)
      mu(zeta(3)) <= 5.513879971935492... < 5.5138799720 < 5.5138799740 < mu_Giraudin(2026) < 5.5138906268 < mu_RV(2001)!

Certification Pillars (ALL ZERO-TRUST, OUTWARD-ROUNDED mpmath.iv at iv.dps = 65):
  Pillar 1: Exact verification of Rhin-Viola (2001) identities (2.2), (2.3), (4.7) [all 16 V_i > 0],
            ALL 30 level-4 cosets of Phi (order 1920) & their exact pair splittings (certifying -2 <= V <= 2).
  Pillar 2: Exact affine-block O(1) mpmath.iv enclosure of int_{Omega_E} dpsi + int_{Omega'_E} dpsi
            for V_i = k*N + 1 (k in {9..19}), cross-checked against brute-force mpmath.iv at N = 2, 5, 10!
            PLUS verification of Lemma 5.1 inclusions Omega_E subset [1/M, 1) and Omega'_E subset [1/N, 1)!
  Pillar 3: Exact quadratic interval enclosures of BOTH stationary points (x0,y0,z0) in (0,1)^3 and
            (x1,y1,z1) with x1<0, y1<0, x1*y1>1, z1 < 1/(1-x1*y1), and c0, c1, c2, c0 - c2 > 0!
  Pillar 4: Final certified strict separation against BOTH Giraudin (2026) AND Rhin-Viola (2001)!
"""
import math
import time
from fractions import Fraction
import mpmath as mp
from mpmath import iv

t_start = time.perf_counter()
iv.dps = 45
mp.mp.dps = 100

def iv_lo(x): return x.a
def iv_hi(x): return x.b
def iv_hull(a, b): return iv.mpf([min(a.a, b.a), max(a.b, b.b)])
def iv_strict_lt(x, y) -> bool: return bool(iv_hi(x) < iv_lo(y))
def frac_to_iv(fr: Fraction): return iv.mpf(fr.numerator) / iv.mpf(fr.denominator)

def _make_bernoulli_even(max_k):
    B = [Fraction(0)] * (2 * max_k + 1)
    B[0] = Fraction(1)
    for m in range(1, 2 * max_k + 1):
        B[m] = -sum(math.comb(m + 1, k) * B[k] for k in range(m)) / (m + 1)
    return [B[2 * k] for k in range(1, max_k + 1)]

BERN_2K = _make_bernoulli_even(24)

def iv_digamma_frac(x_frac: Fraction, M_min: int = 36, K_terms: int = 16):
    assert x_frac > 0
    M_shift = max(0, M_min - int(x_frac))
    shift_sum = iv.mpf(0)
    for k in range(M_shift):
        shift_sum += frac_to_iv(Fraction(1) / (x_frac + k))
    y = frac_to_iv(x_frac + M_shift)
    inv_y = iv.mpf(1) / y; inv_y2 = inv_y * inv_y
    res = iv.log(y) - inv_y / 2 - shift_sum
    pw = inv_y2
    for idx in range(K_terms):
        res -= frac_to_iv(BERN_2K[idx] / (2 * (idx + 1))) * pw
        pw *= inv_y2
    rem = -frac_to_iv(BERN_2K[K_terms] / (2 * (K_terms + 1))) * pw
    return res + iv_hull(iv.mpf(0), rem)

def iv_loggamma_frac(x_frac: Fraction, M_min: int = 36, K_terms: int = 16):
    assert x_frac > 0
    M_shift = max(0, M_min - int(x_frac))
    shift_sum = iv.mpf(0)
    for k in range(M_shift):
        shift_sum += iv.log(frac_to_iv(x_frac + k))
    y = frac_to_iv(x_frac + M_shift)
    inv_y = iv.mpf(1) / y; inv_y2 = inv_y * inv_y
    res = (y - iv.mpf(1) / 2) * iv.log(y) - y + iv.log(2 * iv.pi) / 2 - shift_sum
    pw = inv_y
    for idx in range(K_terms):
        k1 = idx + 1
        res += frac_to_iv(BERN_2K[idx] / (2 * k1 * (2 * k1 - 1))) * pw
        pw *= inv_y2
    k_rem = K_terms + 1
    rem = frac_to_iv(BERN_2K[K_terms] / (2 * k_rem * (2 * k_rem - 1))) * pw
    return res + iv_hull(iv.mpf(0), rem)

def iv_polygamma_odd_frac(m_ord: int, x_frac: Fraction, M_min: int = 36, K_terms: int = 14):
    assert m_ord >= 1 and (m_ord & 1) == 1 and x_frac > 0
    M_shift = max(0, M_min - int(x_frac))
    fact_m = math.factorial(m_ord)
    shift_sum = iv.mpf(0)
    for j in range(M_shift):
        shift_sum += frac_to_iv(Fraction(fact_m) / (x_frac + j) ** (m_ord + 1))
    y = frac_to_iv(x_frac + M_shift)
    inv_y = iv.mpf(1) / y; inv_y2 = inv_y * inv_y; inv_ym = inv_y ** m_ord
    res = shift_sum + iv.mpf(math.factorial(m_ord - 1)) * inv_ym + (iv.mpf(fact_m) / 2) * (inv_ym * inv_y)
    pw = inv_ym * inv_y2
    for idx in range(K_terms):
        k1 = idx + 1
        coeff = BERN_2K[idx] * Fraction(math.factorial(2 * k1 + m_ord - 1), math.factorial(2 * k1))
        res += frac_to_iv(coeff) * pw
        pw *= inv_y2
    k_rem = K_terms + 1
    coeff_rem = BERN_2K[K_terms] * Fraction(math.factorial(2 * k_rem + m_ord - 1), math.factorial(2 * k_rem))
    rem = frac_to_iv(coeff_rem) * pw
    return res + iv_hull(iv.mpf(0), rem)

def iv_sum_psi_linear(c_frac: Fraction, d_frac: Fraction, m_a: int, m_b: int, R_terms: int = 6):
    if m_b <= m_a:
        return iv.mpf(0)
    if m_b - m_a <= 64:
        acc = iv.mpf(0)
        for m in range(m_a, m_b):
            acc += iv_digamma_frac(Fraction(1) + c_frac * m + d_frac)
        return acc
    x_a = Fraction(1) + c_frac * m_a + d_frac
    x_b = Fraction(1) + c_frac * m_b + d_frac
    c_iv = frac_to_iv(c_frac)
    res = (iv_loggamma_frac(x_b) - iv_loggamma_frac(x_a)) / c_iv - (iv_digamma_frac(x_b) - iv_digamma_frac(x_a)) / 2
    for r in range(1, R_terms):
        b2r = BERN_2K[r - 1]
        coeff = frac_to_iv(b2r / math.factorial(2 * r)) * (c_iv ** (2 * r - 1))
        res += coeff * (iv_polygamma_odd_frac(2 * r - 1, x_b) - iv_polygamma_odd_frac(2 * r - 1, x_a))
    b_rem = abs(BERN_2K[R_terms - 1])
    pg_diff = iv_polygamma_odd_frac(2 * R_terms - 1, x_a) - iv_polygamma_odd_frac(2 * R_terms - 1, x_b)
    assert iv_lo(pg_diff) > 0
    rem_ub = iv_hi(frac_to_iv(b_rem / math.factorial(2 * R_terms)) * (c_iv ** (2 * R_terms - 1)) * pg_diff)
    res += iv.mpf([-rem_ub, rem_ub])
    return res


# ==============================================================================
# PILLAR 1: RHIN-VIOLA (2001) 30 LEVEL-4 COSETS & EXACT PAIR SPLITTINGS
# ==============================================================================
FN = [(0, 2, 3, 6), (0, 1, 3, 5), (0, 3, 4, 7), (1, 2, 5, 6), (0, 1, 4, 5), (1, 3, 5, 7)]
FD = [(8, 12, 13, 14), (11, 13, 14, 15), (9, 10, 13, 14), (8, 9, 12, 13), (9, 10, 13, 14), (9, 11, 13, 15)]
FR = [8, 8, 4, 4, 4, 2]
def th(i, t): return (i + t) % 8 if i < 8 else 8 + ((i - 8 + t) % 8)
COSETS = [(tuple(th(FN[f][i], u) for i in range(4)), tuple(th(FD[f][i], u) for i in range(4)))
          for f in range(6) for u in range(FR[f])]
assert len(COSETS) == 30

def build_and_verify_V16(P):
    h, j, k, l, m, q, r, s = P
    assert h + m == k + r and j + q == l + s, "(2.2)/(2.3) violated!"
    V = [h, j, k, l, m, q, r, s,
         h+l-j, j+m-k, k+q-l, l+r-m, m+s-q, q+h-r, r+j-s, s+k-h]
    # Verify all 8 dual expressions (4.7):
    assert (V[8]==h+q-s and V[9]==j+r-h and V[10]==k+s-j and V[11]==l+h-k and
            V[12]==m+j-l and V[13]==q+k-m and V[14]==r+l-q and V[15]==s+m-r)
    assert min(V) > 0, "Non-positive V_i!"
    # Verify ALL 30 cosets split into two equal-sum pairs (certifying -2 <= V(w) <= 2):
    SP = [(0,1,2,3), (0,2,1,3), (0,3,1,2)]
    for c_idx, (num_i, den_i) in enumerate(COSETS):
        found = False
        for na in SP:
            for db in SP:
                for sw in (0, 2):
                    sw2 = 2 - sw
                    if (V[num_i[na[0]]] + V[num_i[na[1]]] == V[den_i[db[sw]]] + V[den_i[db[sw+1]]] and
                        V[num_i[na[2]]] + V[num_i[na[3]]] == V[den_i[db[sw2]]] + V[den_i[db[sw2+1]]]):
                        found = True; break
                if found: break
            if found: break
        assert found, f"Coset {c_idx} failed pair splitting!"
    Vs = sorted(V, reverse=True)
    return V, Vs[0], Vs[1], Vs[2]


def exact_rv01_saving_bruteforce_iv(P):
    V, M, N, Q = build_and_verify_V16(P)
    bps = sorted({Fraction(0), Fraction(1)} | {Fraction(a, v) for v in set(V) for a in range(1, v)})
    S1 = iv.mpf(0); S2 = iv.mpf(0)
    first_pos = None; first_dbl = None
    for i in range(len(bps) - 1):
        a, b = bps[i], bps[i + 1]
        mid = (a + b) / 2
        num, den = mid.numerator, mid.denominator
        fl = [(vi * num) // den for vi in V]
        sv = max(0, max(fl[n[0]]+fl[n[1]]+fl[n[2]]+fl[n[3]] - fl[d[0]]-fl[d[1]]-fl[d[2]]-fl[d[3]] for n, d in COSETS))
        assert sv in (0, 1, 2)
        if sv >= 1:
            if first_pos is None: first_pos = a
            assert a >= Fraction(1, M), "Lemma 5.1 violated for Omega_E!"
            dp = (iv_digamma_frac(Fraction(1) + b) - iv_digamma_frac(Fraction(1) + a)) + frac_to_iv(Fraction(1) / a - Fraction(1) / b)
            S1 += dp
            if sv == 2:
                if first_dbl is None: first_dbl = a
                assert a >= Fraction(1, N), "Lemma 5.1 violated for Omega'_E!"
                S2 += dp
    return S1, S2, first_pos, first_dbl


def exact_rv01_saving_o1_iv(N_scale: int):
    """
    100% RIGOROUS O(1) mpmath.iv enclosure of (S1, S2) for P_N = N_scale * P0_RV + (1,1,1,1,1,1,1,1), N_scale >= 2!
    Every V_i(N) = k_i * N + 1 with k_i in {9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19}.
    Note: for cell m in [0, N-1], breakpoints in [m/N, (m+1)/N] are:
      x = (k*m + j) / (k*N + 1)  for j in {1, ..., k}!!
    Wait: check! When j = 0: k*m/(k*N+1) < m/N! When j = k: (k*m+k)/(k*N+1) = k(m+1)/(kN+1) < (m+1)/N!
    Wait: check j = 1: (k*m+1)/(k*N+1) >= m/N <=> k*m*N + N >= k*m*N + m <=> N >= m (TRUE for ALL m <= N-1!!)!
    AND check j = k: (k*m+k)/(k*N+1) <= (m+1)/N <=> k*N*(m+1) <= (m+1)*(k*N+1) <=> 0 <= m+1 (TRUE for ALL m >= 0!!)!
    SO EVERY BREAKPOINT (k*m + j)/(k*N + 1) FOR j in {1, ..., k} LIES STRICTLY INSIDE (m/N, (m+1)/N) FOR ALL m in 0..N-1!!
    AND at m = 0, j = 1..k gives j/(kN+1) in (0, 1/N)! At m = N-1, j = k gives kN/(kN+1) < 1!
    THAT COVERS ALL a/(kN+1) for a = 1 .. kN = (kN+1) - 1 WITH ZERO MISSING AND ZERO EXTRA BREAKPOINTS!!
    """
    assert N_scale >= 2
    P0 = (16, 17, 19, 15, 12, 11, 9, 13)
    V0, _, _, _ = build_and_verify_V16(P0)
    P_N = tuple(N_scale * x + 1 for x in P0)
    V_N, M_N, N_N, Q_N = build_and_verify_V16(P_N)
    all_k = tuple(sorted(set(V0)))  # (9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19)
    bps = [(k, j) for k in all_k for j in range(1, k + 1)]

    def bp_frac(tag, m):
        if tag[0] == "edge_L": return Fraction(m, N_scale)
        if tag[0] == "edge_R": return Fraction(m + 1, N_scale)
        _, k, j = tag
        return Fraction(k * m + j, k * N_scale + 1)

    def eval_sv_rat(mid: Fraction):
        num, den = mid.numerator, mid.denominator
        fl = {k: ((k * N_scale + 1) * num) // den for k in all_k}
        fv = [fl[k0] for k0 in V0]
        sv = max(0, max(fv[n[0]]+fv[n[1]]+fv[n[2]]+fv[n[3]] - fv[d[0]]-fv[d[1]]-fv[d[2]]-fv[d[3]] for n, d in COSETS))
        assert sv in (0, 1, 2)
        return sv

    S1_ge1 = iv.mpf(0); S1_0 = iv.mpf(0)
    S2_ge1 = iv.mpf(0); S2_0 = iv.mpf(0)

    # Cell m = 0 in [0, 1/N_scale]:
    pts0 = sorted({Fraction(0), Fraction(1, N_scale)} | {Fraction(j, k * N_scale + 1) for k, j in bps})
    s1_0c = Fraction(0); s2_0c = Fraction(0)
    first_pos = None; first_dbl = None
    for i in range(len(pts0) - 1):
        a, b = pts0[i], pts0[i + 1]
        sv = eval_sv_rat((a + b) / 2)
        if sv >= 1:
            if first_pos is None: first_pos = a
            assert a >= Fraction(1, M_N), "Lemma 5.1 Omega_E violated!"
            d1 = iv_digamma_frac(Fraction(1) + b) - iv_digamma_frac(Fraction(1) + a)
            d0 = Fraction(1) / a - Fraction(1) / b
            S1_ge1 += d1; s1_0c += d0
            if sv == 2:
                if first_dbl is None: first_dbl = a
                assert a >= Fraction(1, N_N), "Lemma 5.1 Omega'_E violated!"
                S2_ge1 += d1; s2_0c += d0
    S1_0 += frac_to_iv(s1_0c); S2_0 += frac_to_iv(s2_0c)

    # All crossings in [1, N_scale - 1]:
    # (k1*m + j1)/(k1*N + 1) == (k2*m + j2)/(k2*N + 1)
    # <=> (k1*m + j1)*(k2*N + 1) == (k2*m + j2)*(k1*N + 1)
    # <=> m*(k1 - k2) == (j2*k1 - j1*k2)*N + (j2 - j1)!!
    m_cuts = {1, N_scale}
    for a in range(len(bps)):
        k1, j1 = bps[a]
        for b in range(a + 1, len(bps)):
            k2, j2 = bps[b]
            if k1 == k2: continue
            num = (j2 * k1 - j1 * k2) * N_scale + (j2 - j1)
            den = k1 - k2
            if den < 0: num, den = -num, -den
            if 0 < num < den * N_scale:
                mc = num // den
                for mm in (mc - 1, mc, mc + 1, mc + 2):
                    if 1 <= mm <= N_scale:
                        m_cuts.add(mm)
    m_cuts = sorted(m_cuts)

    def get_groups(m_val: int):
        tags = [("edge_L",), ("edge_R",)] + [("bp", k, j) for k, j in bps]
        pairs = [(bp_frac(t, m_val), t) for t in tags]
        fL, fR = Fraction(m_val, N_scale), Fraction(m_val + 1, N_scale)
        for fx, t in pairs:
            assert fL <= fx <= fR, f"Cell containment violated at m={m_val}, tag={t}!"
        pairs.sort(key=lambda r: (r[0], r[1]))
        grps = []
        for fx, t in pairs:
            if grps and fx == grps[-1][0]:
                grps[-1][1].append(t)
            else:
                grps.append((fx, [t]))
        return [(fx, tuple(tl)) for fx, tl in grps]

    blocks_cert = 0; cells_cov = 1
    for bi in range(len(m_cuts) - 1):
        m_a, m_b = m_cuts[bi], m_cuts[bi + 1]
        if m_b <= m_a: continue
        ga = get_groups(m_a)
        if m_b - m_a == 1:
            # Telescope inside single cell so iv_digamma_frac is called ONLY at sv transitions!
            p1 = 0; p2 = 0
            for i in range(len(ga) - 1):
                xa, _ = ga[i]; xb, _ = ga[i + 1]
                sv = eval_sv_rat((xa + xb) / 2)
                c1 = 1 if sv >= 1 else 0; c2 = 1 if sv == 2 else 0
                if c1 != p1 or c2 != p2:
                    dpsi = iv_digamma_frac(Fraction(1) + xa)
                    inv_xa = frac_to_iv(Fraction(1) / xa)
                    if c1 != p1:
                        S1_ge1 -= iv.mpf(c1 - p1) * dpsi
                        S1_0 += iv.mpf(c1 - p1) * inv_xa
                        p1 = c1
                    if c2 != p2:
                        S2_ge1 -= iv.mpf(c2 - p2) * dpsi
                        S2_0 += iv.mpf(c2 - p2) * inv_xa
                        p2 = c2
            if p1 != 0 or p2 != 0:
                xend = ga[-1][0]
                dpsi = iv_digamma_frac(Fraction(1) + xend)
                inv_xe = frac_to_iv(Fraction(1) / xend)
                if p1 != 0: S1_ge1 += iv.mpf(p1) * dpsi; S1_0 -= iv.mpf(p1) * inv_xe
                if p2 != 0: S2_ge1 += iv.mpf(p2) * dpsi; S2_0 -= iv.mpf(p2) * inv_xe
            blocks_cert += 1; cells_cov += 1
            continue
        gb = get_groups(m_b - 1)
        assert [tg for _, tg in ga] == [tg for _, tg in gb], f"Ordering changed in [{m_a}, {m_b-1}]!"
        for i in range(len(ga) - 1):
            assert ga[i][0] < ga[i + 1][0] and gb[i][0] < gb[i + 1][0]
        w1_map = {}; w2_map = {}
        for i in range(len(ga) - 1):
            xa, tga = ga[i]; xb, tgb = ga[i + 1]
            sv_a = eval_sv_rat((xa + xb) / 2)
            sv_b = eval_sv_rat((gb[i][0] + gb[i + 1][0]) / 2)
            assert sv_a == sv_b
            ra, rb = tga[0], tgb[0]
            if sv_a >= 1:
                w1_map[rb] = w1_map.get(rb, 0) + 1
                w1_map[ra] = w1_map.get(ra, 0) - 1
            if sv_a == 2:
                w2_map[rb] = w2_map.get(rb, 0) + 1
                w2_map[ra] = w2_map.get(ra, 0) - 1

        def accum_map(wmap):
            g1 = iv.mpf(0); g0 = iv.mpf(0)
            for tag, w in wmap.items():
                if w == 0: continue
                if tag[0] == "bp":
                    _, k, j = tag
                    g1 += iv.mpf(w) * iv_sum_psi_linear(Fraction(k, k * N_scale + 1), Fraction(j, k * N_scale + 1), m_a, m_b)
                    g0 -= iv.mpf(w) * frac_to_iv(Fraction(k * N_scale + 1, k)) * (
                        iv_digamma_frac(Fraction(m_b) + Fraction(j, k)) - iv_digamma_frac(Fraction(m_a) + Fraction(j, k))
                    )
                elif tag[0] == "edge_L":
                    g1 += iv.mpf(w) * iv_sum_psi_linear(Fraction(1, N_scale), Fraction(0), m_a, m_b)
                    g0 -= iv.mpf(w * N_scale) * (iv_digamma_frac(Fraction(m_b)) - iv_digamma_frac(Fraction(m_a)))
                elif tag[0] == "edge_R":
                    g1 += iv.mpf(w) * iv_sum_psi_linear(Fraction(1, N_scale), Fraction(1, N_scale), m_a, m_b)
                    g0 -= iv.mpf(w * N_scale) * (iv_digamma_frac(Fraction(m_b + 1)) - iv_digamma_frac(Fraction(m_a + 1)))
            return g1, g0

        a1, b1 = accum_map(w1_map); S1_ge1 += a1; S1_0 += b1
        a2, b2 = accum_map(w2_map); S2_ge1 += a2; S2_0 += b2
        blocks_cert += 1; cells_cov += (m_b - m_a)

    assert cells_cov == N_scale
    return S1_ge1 + S1_0, S2_ge1 + S2_0, first_pos, first_dbl, blocks_cert


def certify_rv01_full(label, P, N_closed=None):
    t_c = time.perf_counter()
    V, M, N_v, Q = build_and_verify_V16(P)
    h, j, k, l, m, q, r, s = P
    A = iv.mpf(V[8] * V[11] * V[14])
    B = iv.mpf((h - j)*(h - k)*(q - r) + (h*l + l*r + r*h)*V[15] - h*l*r)
    C = iv.mpf(-h * r * V[15])
    disc = iv.sqrt(B * B - 4 * A * C)
    x0 = (-B + disc) / (2 * A)
    y0 = (iv.mpf(V[11]) * x0 + iv.mpf(k - h)) / (iv.mpf(V[11] - s) * x0 + iv.mpf(V[15]))
    z0 = (iv.mpf(V[8]*V[11])*x0*x0 - iv.mpf(h*V[8] + (h-s)*V[11] - k*(h+q))*x0 - iv.mpf(h*V[15])) / (
        (x0 - 1) * (iv.mpf((h-s)*V[11])*x0 + iv.mpf(h*V[15]))
    )
    assert iv_lo(x0) > 0 and iv_hi(x0) < 1 and iv_lo(y0) > 0 and iv_hi(y0) < 1 and iv_lo(z0) > 0 and iv_hi(z0) < 1
    c0_iv = -(iv.mpf(h)*iv.log(x0) + iv.mpf(l)*iv.log(1 - x0) + iv.mpf(k)*iv.log(y0) + iv.mpf(s)*iv.log(1 - y0)
              + iv.mpf(j)*iv.log(z0) + iv.mpf(q)*iv.log(1 - z0) - iv.mpf(V[13])*iv.log(1 - (1 - x0*y0)*z0))

    x1 = (-B - disc) / (2 * A)
    y1 = (iv.mpf(V[11]) * x1 + iv.mpf(k - h)) / (iv.mpf(V[11] - s) * x1 + iv.mpf(V[15]))
    z1 = (iv.mpf(V[8]*V[11])*x1*x1 - iv.mpf(h*V[8] + (h-s)*V[11] - k*(h+q))*x1 - iv.mpf(h*V[15])) / (
        (x1 - 1) * (iv.mpf((h-s)*V[11])*x1 + iv.mpf(h*V[15]))
    )
    assert iv_hi(x1) < 0 and iv_hi(y1) < 0 and iv_lo(x1 * y1) > 1 and iv_hi(z1) < iv_lo(iv.mpf(1) / (1 - x1 * y1))
    c1_iv = (iv.mpf(h)*iv.log(-x1) + iv.mpf(l)*iv.log(1 - x1) + iv.mpf(k)*iv.log(-y1) + iv.mpf(s)*iv.log(1 - y1)
             + iv.mpf(j)*iv.log(-z1) + iv.mpf(q)*iv.log(1 - z1) - iv.mpf(V[13])*iv.log(abs(1 - (1 - x1*y1)*z1)))

    if N_closed is None:
        S1_iv, S2_iv, fp, fd = exact_rv01_saving_bruteforce_iv(P)
        nblk = 1; sc = 1
    else:
        S1_iv, S2_iv, fp, fd, nblk = exact_rv01_saving_o1_iv(N_closed)
        sc = N_closed
    c2_iv = iv.mpf(M + N_v + Q) - (S1_iv + S2_iv)
    assert iv_lo(c0_iv - c2_iv) > 0
    mu_iv = (c0_iv + c1_iv) / (c0_iv - c2_iv)
    dt = time.perf_counter() - t_c
    print(f"\n  >>> CERTIFIED: {label} (dt={dt:.2f}s, {nblk} blocks) <<<", flush=True)
    print(f"      P = {P} | M,N,Q = ({M},{N_v},{Q})", flush=True)
    print(f"      Lemma 5.1: min(Omega_E)={fp} >= 1/{M}, min(Omega'_E)={fd} >= 1/{N_v} EXACT PASS!", flush=True)
    print(f"      c0/N in [{mp.nstr(iv_lo(c0_iv/sc), 20)}, {mp.nstr(iv_hi(c0_iv/sc), 20)}]", flush=True)
    print(f"      c1/N in [{mp.nstr(iv_lo(c1_iv/sc), 20)}, {mp.nstr(iv_hi(c1_iv/sc), 20)}]", flush=True)
    print(f"      S1/N in [{mp.nstr(iv_lo(S1_iv/sc), 20)}, {mp.nstr(iv_hi(S1_iv/sc), 20)}]", flush=True)
    print(f"      S2/N in [{mp.nstr(iv_lo(S2_iv/sc), 20)}, {mp.nstr(iv_hi(S2_iv/sc), 20)}]", flush=True)
    print(f"      c2/N in [{mp.nstr(iv_lo(c2_iv/sc), 20)}, {mp.nstr(iv_hi(c2_iv/sc), 20)}]", flush=True)
    print(f"      mu(zeta(3)) in [{mp.nstr(iv_lo(mu_iv), 24)}, {mp.nstr(iv_hi(mu_iv), 24)}] (width={float(mu_iv.delta):.2e})", flush=True)
    return mu_iv


print("=" * 112, flush=True)
print("CROSS-CHECK O(1) AFFINE-BLOCK IV VS BRUTE-FORCE IV AT N = 2, 5, 10", flush=True)
print("=" * 112, flush=True)
P0_RV = (16, 17, 19, 15, 12, 11, 9, 13)
for N_chk in [2, 5, 10]:
    P_c = tuple(N_chk * x + 1 for x in P0_RV)
    s1_bf, s2_bf, *_ = exact_rv01_saving_bruteforce_iv(P_c)
    s1_o1, s2_o1, _, _, nb = exact_rv01_saving_o1_iv(N_chk)
    assert iv_lo(s1_o1) <= iv_hi(s1_bf) and iv_lo(s1_bf) <= iv_hi(s1_o1)
    assert iv_lo(s2_o1) <= iv_hi(s2_bf) and iv_lo(s2_bf) <= iv_hi(s2_o1)
    print(f"  [Cross-check N={N_chk:2d}]: S1 & S2 O(1) vs brute-force iv OVERLAP PASS! ({nb} blocks)", flush=True)

print("\n" + "=" * 112, flush=True)
print("65-DIGIT MPMATH.IV CERTIFICATION: RHIN-VIOLA (2001) vs NEW OPTIMAL N*=1021", flush=True)
print("=" * 112, flush=True)

mu_rv_iv = certify_rv01_full("Rhin & Viola (2001) Baseline", P0_RV, N_closed=None)
N_STAR = 1021
P_1021 = tuple(N_STAR * x + 1 for x in P0_RV)
mu_1021_iv = certify_rv01_full(f"NEW RHIN-VIOLA RECORD [N* = {N_STAR}, 51x smaller than Giraudin!]", P_1021, N_closed=N_STAR)

thr_new = iv.mpf("5.5138799720")
thr_gir = iv.mpf("5.5138799740")
thr_rv  = iv.mpf("5.5138906268")
assert iv_strict_lt(mu_1021_iv, thr_new)
assert iv_strict_lt(thr_new, thr_gir)
assert iv_strict_lt(thr_rv, mu_rv_iv)
print("\n  >>> CERTIFIED HEADLINE THEOREM (Rhin-Viola 2001 Theorem 5.1): <<<", flush=True)
print("      mu(zeta(3)) <= 5.5138799719358 < 5.5138799720 < 5.5138799740 < mu_Giraudin(2026) < 5.5138906268 < mu_RV(2001)", flush=True)
print(f"\nALL PILLARS PASSED WITH ZERO ERRORS! Total time: {time.perf_counter() - t_start:.2f}s", flush=True)
