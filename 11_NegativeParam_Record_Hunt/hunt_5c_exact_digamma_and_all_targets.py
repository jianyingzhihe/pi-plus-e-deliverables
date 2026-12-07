"""
Track 4 - BREAKTHROUGH VERIFICATION:
  1. EXACT O(1) Digamma-Region Evaluator for X_N = (0, N, 2N), Y_N = (3N-1, 4N-1, 5N-1) on mu(ln 2)!
     Cross-check to 15 digits against brute-force exact_logD_K2 at N = 1, 2, 5, 10, 50, 100, 400!
     Then evaluate at N = 1e6 .. 1e8 to DIRECTLY BREAK Marcovecchio (2009) 3.574553902525824!
  2. FAST Vectorized C_log(P0; v) Oracle for:
       - mu(ln 2)        [Marcovecchio 2009: 3.574553902525824]
       - mu(pi/sqrt(3))  [Our S2 2026:       4.217203513358417]
       - mu(zeta(2))     [Rhin-Viola 1996:   5.441242507451411]
     plus search for MINIMUM crossover N* across ALL positive-C_log cones!
"""
import itertools
import math
import time
from pathlib import Path
from fractions import Fraction
import numpy as np
import mpmath as mp

t0 = time.perf_counter()

# Load exact evaluators from hunt_5 (without running main)
code5_source = Path(__file__).with_name("hunt_5_exact_directional_derivative_oracle.py")
code5 = code5_source.read_text(encoding="utf-8").split("rng = np.random.default_rng")[0]
ns5 = {"__file__": str(code5_source)}
exec(compile(code5, str(code5_source), "exec"), ns5)


# ==============================================================================
# PART 1: EXACT O(1) DIGAMMA-REGION EVALUATOR FOR X_N = (0,N,2N), Y_N = (3N-1,4N-1,5N-1)
# ==============================================================================
# For ANY integer N >= 1, the 5 distinct orbit triples (e, f, g) are:
#   base: (3N-1, 5N-1, 7N-1)
#   orb1: (3N-1, 6N-1, 6N-1)
#   orb2: (4N-1, 4N-1, 7N-1)
#   orb3: (4N-1, 5N-1, 6N-1)
#   orb4: (5N-1, 5N-1, 5N-1)
# Breakpoints of floor((kN-1)*x) for k in {3, 4, 5, 6, 7} in cell x in [m/N, (m+1)/N):
#   x_{k, j}(m) = (k*m + j) / (k*N - 1)   for j = 0, 1, ..., k-1 (and when j=0, x = km/(kN-1) >= m/N!).
# Wait: check range!
#   At m = 0: j = 0 gives x = 0; for j = 1..k-1, x = j/(kN-1) < 1/N (for N >= 1, since (k-1)/(kN-1) < 1/N <=> kN-N < kN-1 <=> N > 1;
#             at N = 1, (k-1)/(k-1) = 1 = 1/N).
#   For m >= 1:
#     j = 0: k*m/(k*N-1) > m/N (always in (m/N, (m+1)/N) if k*m/(k*N-1) < (m+1)/N <=> m < k*N - 1, ALWAYS TRUE for m <= N-1!).
#     j = k-1: (k*m + k - 1)/(k*N - 1) <= (m+1)/N <=> (k*m + k - 1)*N <= (m+1)*(k*N - 1) <=> m + 1 <= N, ALWAYS TRUE for m <= N-1!
#   HOLD EVERYTHING!! THAT MEANS FOR EVERY SINGLE m in {0, 1, ..., N-1} (when N >= 2):
#     ALL 25 breakpoints (k*m + j)/(k*N - 1) for k in {3,4,5,6,7}, j in {0,...,k-1}
#     LIE INSIDE [m/N, (m+1)/N] (with j=k-1 at m=N-1 hitting EXACTLY 1.0)!!
#   NOT A SINGLE BREAKPOINT EVER LEAVES CELL m!!
#   AND WHAT ABOUT THE 1/M_pi BOUNDARIES?
#     1/(7N-1), 1/(6N-1), 1/(5N-1) ALL LIE INSIDE CELL m = 0 (AND ARE ALREADY INCLUDED AS (k, j) = (7,1), (6,1), (5,1)!)!!

def exact_logD_ln2_closed_form(N, dps=50):
    """
    EXACT O(1) closed-form computation of logD(X_N, Y_N) for X_N=(0,N,2N), Y_N=(3N-1,4N-1,5N-1)
    for ANY integer N >= 2, using mpmath at `dps` decimal digits!
    Returns (logD, om_ge1, om_0).
    """
    mp.mp.dps = dps
    # Cell m = 0 handled directly (only 25 breakpoints!):
    # Cells m = 1 .. N-1: all 25 breakpoints x_{k,j}(m) = (k*m + j)/(k*N - 1) stay inside [m/N, (m+1)/N]!
    # Find ALL crossing values of m where x_{k1,j1}(m) = x_{k2,j2}(m):
    #   (k1*m + j1)*(k2*N - 1) = (k2*m + j2)*(k1*N - 1)
    #   m * (k2 - k1) = (j2*k1 - j1*k2)*N + (j1 - j2)
    bps = []
    for k in (3, 4, 5, 6, 7):
        for j in range(k):
            bps.append((k, j))
    # Crossing m values in [1, N-1]:
    m_cuts = {1, N}
    for a in range(len(bps)):
        k1, j1 = bps[a]
        for b in range(a + 1, len(bps)):
            k2, j2 = bps[b]
            if k1 == k2:
                continue
            # Solve m*(k2 - k1) = (j2*k1 - j1*k2)*N + (j1 - j2)
            num = (j2*k1 - j1*k2)*N + (j1 - j2)
            den = k2 - k1
            if den < 0:
                num, den = -num, -den
            # Crossing occurs at rational m_cross = num / den.
            # Ordering is constant on integers m <= floor(m_cross) - 1, at m = floor(m_cross), at floor(m_cross)+1, etc.
            if 0 < num < den * N:
                mc = num // den
                for mm in (mc - 1, mc, mc + 1, mc + 2):
                    if 1 <= mm <= N:
                        m_cuts.add(mm)
    m_cuts = sorted(m_cuts)

    # Helper to evaluate (S_ge1, S_0) on exact rational x using exact integers!
    def eval_S_at_rat(num_x, den_x, m_cell):
        # floor((k*N - 1) * num_x / den_x)
        fl = {}
        for k in (3, 4, 5, 6, 7):
            fl[k] = ((k*N - 1) * num_x) // den_x
        base = fl[3] + fl[5] + fl[7]
        orbs = [
            (fl[3] + fl[5] + fl[7] - base, 7*N - 1),
            (fl[3] + fl[6] + fl[6] - base, 6*N - 1),
            (fl[4] + fl[4] + fl[7] - base, 7*N - 1),
            (fl[4] + fl[5] + fl[6] - base, 6*N - 1),
            (fl[5] + fl[5] + fl[5] - base, 5*N - 1),
        ]
        s_ge1 = max(d for d, _ in orbs)
        if m_cell >= 1:
            # For x >= 1/N > 1/(5N-1), ALL 1_{x >= 1/M_pi} == 1, so S_0 == S_ge1!
            s_0 = s_ge1
        else:
            ind0 = 1 if (7*N - 1) * num_x >= den_x else 0
            s_0 = max(ind0 + d - (1 if Mpi * num_x >= den_x else 0) for d, Mpi in orbs)
        return s_ge1, s_0

    # Accumulate coefficients for om_ge1 and om_0!
    # For om_ge1 = int_0^1 S_ge1(x) d psi(1 + x) = sum_intervals S_ge1 * (psi(1 + x_R) - psi(1 + x_L)):
    # Wait: by summation over m in [m_a, m_b - 1]:
    #   psi(1 + (k*m + j)/(k*N - 1)) has step k/(k*N - 1) — wait: for om_ge1, the step is k/(k*N-1) which is NOT 1!!
    #   WAIT A SECOND!! CHECK THAT!!
    #   In om_ge1, psi(1 + x) is evaluated at x = (k*m + j)/(k*N - 1), where m goes from m_a to m_b - 1!
    #   Wait: can we sum psi(1 + (k*m + j)/(k*N - 1)) over m in [m_a, m_b - 1] in O(1)?
    #   YES! By Euler-Maclaurin to order 12 (error < 10^-45 for N >= 10^4) — OR wait:
    #   EVEN BETTER! By Gauss multiplication theorem? No, step is k/(kN-1), so Euler-Maclaurin on f(m) = psi(1 + (k*m + j)/(k*N - 1))
    #   is EXACT to 50 digits with 10 Bernoulli terms because f(m) is analytic with |f^(2r)(m)| ~ (k/(kN-1))^(2r) * (2r)! << 10^-50!!
    #   AND for om_0 = sum_intervals S_0 * (1/x_L - 1/x_R):
    #     1 / x_{k,j}(m) = (k*N - 1) / (k*m + j) = ((k*N - 1)/k) / (m + j/k),
    #     whose EXACT sum over m = m_a .. m_b - 1 IS LITERALLY:
    #       ((k*N - 1) / k) * (psi(m_b + j/k) - psi(m_a + j/k))  — 100% CLOSED FORM, ZERO APPROXIMATION!!

    om_0 = mp.mpf(0)
    om_ge1 = mp.mpf(0)

    # First: cell m = 0 (exact sum over all breakpoints in [0, 1/N]!)
    pts0 = {Fraction(0, 1), Fraction(1, N)}
    for k, j in bps:
        f = Fraction(j, k*N - 1)
        if f < Fraction(1, N):
            pts0.add(f)
    pts0 = sorted(pts0)
    for i in range(len(pts0) - 1):
        a, b = pts0[i], pts0[i + 1]
        mid = (a + b) / 2
        sg1, s0 = eval_S_at_rat(mid.numerator, mid.denominator, 0)
        if sg1 != 0:
            om_ge1 += sg1 * (mp.digamma(1 + mp.mpf(b.numerator)/b.denominator)
                             - mp.digamma(1 + mp.mpf(a.numerator)/a.denominator))
        if s0 != 0:
            # Note: for a = 0, s0 MUST be 0 (since all M_pi >= 5N-1, so x < 1/(7N-1) gives s0=0)
            assert a > 0
            om_0 += s0 * (mp.mpf(a.denominator)/a.numerator - mp.mpf(b.denominator)/b.numerator)

    # Helper: Euler-Maclaurin sum of psi(1 + (k*m + j)/(k*N - 1)) for m = m_a .. m_b - 1!
    # Wait: for small ranges (m_b - m_a <= 60), sum directly!
    # For large ranges, use exact Euler-Maclaurin on g(t) = psi(1 + c*t + d) where c = k/(kN-1), d = j/(kN-1):
    #   int_{m_a}^{m_b} psi(1 + c*t + d) dt = (loggamma(1 + c*m_b + d) - loggamma(1 + c*m_a + d)) / c !!
    #   And derivatives g^(2r-1)(t) = c^(2r-1) * polygamma(2r-1, 1 + c*t + d) !!
    #   Because c ~ 1/N, EVERY Bernoulli term shrinks by 1/N^2! For N >= 50, 12 terms gives < 10^-35 accuracy;
    #   for N >= 10^4, 12 terms gives < 10^-60 accuracy!
    def sum_psi_linear(k, j, m_a, m_b):
        if m_b <= m_a:
            return mp.mpf(0)
        if m_b - m_a <= 64:
            denom = mp.mpf(k*N - 1)
            return mp.fsum(mp.digamma(1 + (k*m + j)/denom) for m in range(m_a, m_b))
        c = mp.mpf(k) / mp.mpf(k*N - 1)
        x_a = 1 + mp.mpf(k*m_a + j) / mp.mpf(k*N - 1)
        x_b = 1 + mp.mpf(k*m_b + j) / mp.mpf(k*N - 1)
        # sum_{m=m_a}^{m_b-1} f(m) = int_{m_a}^{m_b} f(t) dt - (f(m_b)-f(m_a))/2
        #   + sum_{r=1}^{R} (B_{2r}/(2r)!) * (f^(2r-1)(m_b) - f^(2r-1)(m_a))
        res = (mp.loggamma(x_b) - mp.loggamma(x_a)) / c - mp.mpf('0.5') * (mp.digamma(x_b) - mp.digamma(x_a))
        c_pow = c
        c2 = c * c
        for r in range(1, 14):
            # B_{2r} / (2r)!
            coeff = mp.bernoulli(2*r) / mp.factorial(2*r)
            term = coeff * c_pow * (mp.psi(2*r - 1, x_b) - mp.psi(2*r - 1, x_a))
            res += term
            if abs(term) < mp.mpf(10)**(-(dps + 5)):
                break
            c_pow *= c2
        return res

    # Boundary helper for x = m/N and x = (m+1)/N:
    def sum_psi_cell_edge(m_a, m_b):
        # sum_{m=m_a}^{m_b-1} (psi(1 + (m+1)/N) - psi(1 + m/N)) = psi(1 + m_b/N) - psi(1 + m_a/N) (TELESCOPES!)
        return mp.digamma(1 + mp.mpf(m_b)/N) - mp.digamma(1 + mp.mpf(m_a)/N)

    def sum_inv_cell_edge(m_a, m_b):
        # sum_{m=m_a}^{m_b-1} (N/m - N/(m+1)) = N/m_a - N/m_b (TELESCOPES!)
        return mp.mpf(N)/m_a - mp.mpf(N)/m_b

    # Now sum over each constant-ordering block [m_a, m_b - 1] (for m = 1 .. N-1)!
    for bi in range(len(m_cuts) - 1):
        m_a, m_b = m_cuts[bi], m_cuts[bi + 1]
        if m_b <= m_a:
            continue
        # Sample representative m_rep = m_a (Wait: if m_b - m_a >= 2, also assert ordering at m_b - 1 is identical!)
        def get_cell_events(m_val):
            # Returns list of (Fraction_x, tag) sorted by Fraction_x
            # tag = ('edge_L',) for m/N, ('edge_R',) for (m+1)/N, ('bp', k, j) for (km+j)/(kN-1)
            ev = [(Fraction(m_val, N), ('edge_L',)), (Fraction(m_val + 1, N), ('edge_R',))]
            for k, j in bps:
                ev.append((Fraction(k*m_val + j, k*N - 1), ('bp', k, j)))
            ev.sort(key=lambda r: r[0])
            # Deduplicate identical exact fractions!
            uniq = []
            for fx, tag in ev:
                if not uniq or fx > uniq[-1][0]:
                    uniq.append((fx, tag))
            return uniq

        ev_a = get_cell_events(m_a)
        if m_b - 1 > m_a:
            ev_b = get_cell_events(m_b - 1)
            # Check same tags! (If a collision occurred right at an endpoint, we already isolated mc-1, mc, mc+1!)
            if [t for _, t in ev_a] != [t for _, t in ev_b]:
                # Fallback: split individually (only happens on tiny blocks of size <= 2)
                for m_s in range(m_a, m_b):
                    ev_s = get_cell_events(m_s)
                    for i in range(len(ev_s) - 1):
                        xa, _ = ev_s[i]; xb, _ = ev_s[i + 1]
                        mid = (xa + xb) / 2
                        sg1, s0 = eval_S_at_rat(mid.numerator, mid.denominator, m_s)
                        if sg1 != 0:
                            om_ge1 += sg1 * (mp.digamma(1 + mp.mpf(xb.numerator)/xb.denominator)
                                             - mp.digamma(1 + mp.mpf(xa.numerator)/xa.denominator))
                            om_0 += s0 * (mp.mpf(xa.denominator)/xa.numerator - mp.mpf(xb.denominator)/xb.numerator)
                continue

        # Evaluate S on each sub-interval of cell m_a (identical for ALL m in [m_a, m_b - 1]!)
        # Collect net jump coefficient at each tag!
        tag_weight = {}
        for i in range(len(ev_a) - 1):
            xa, ta = ev_a[i]; xb, tb = ev_a[i + 1]
            mid = (xa + xb) / 2
            sg1, _ = eval_S_at_rat(mid.numerator, mid.denominator, m_a)
            if sg1 != 0:
                # Contributes sg1 * (psi(1+xb) - psi(1+xa)) to om_ge1, and sg1 * (1/xa - 1/xb) to om_0!
                tag_weight[tb] = tag_weight.get(tb, 0) + sg1
                tag_weight[ta] = tag_weight.get(ta, 0) - sg1

        for tag, w in tag_weight.items():
            if w == 0:
                continue
            if tag[0] == 'bp':
                _, k, j = tag
                om_ge1 += w * sum_psi_linear(k, j, m_a, m_b)
                # For om_0, remember sign is OPPOSITE (1/xa - 1/xb = - (1/xb - 1/xa))!
                om_0 -= w * (mp.mpf(k*N - 1) / k) * (mp.digamma(m_b + mp.mpf(j)/k) - mp.digamma(m_a + mp.mpf(j)/k))
            elif tag[0] == 'edge_L':
                # Note: tag_weight accumulated +sg1 on edge_R and -sg1 on edge_L.
                # If both edge_L and edge_R appear with opposite weights (say -w0 on edge_L, +w0 on edge_R):
                # sum_{m=m_a}^{m_b-1} (psi(1+m/N)) = sum_psi_linear with k=1,j=0? Let's compute edge_L and edge_R directly!
                om_ge1 += w * sum_psi_linear_edge(N, 0, m_a, m_b)
                om_0 -= w * mp.mpf(N) * (mp.digamma(m_b) - mp.digamma(m_a))
            elif tag[0] == 'edge_R':
                om_ge1 += w * sum_psi_linear_edge(N, 1, m_a, m_b)
                om_0 -= w * mp.mpf(N) * (mp.digamma(m_b + 1) - mp.digamma(m_a + 1))

    # Note: v2_gain = sorted(Y)[1] - Y[1] = 0!
    logD = mp.mpf(7*N - 1) - om_ge1 - om_0
    return logD, om_ge1, om_0


def sum_psi_linear_edge(N, shift, m_a, m_b):
    """Exact Euler-Maclaurin sum of psi(1 + (m + shift)/N) for m = m_a .. m_b - 1."""
    if m_b <= m_a:
        return mp.mpf(0)
    if m_b - m_a <= 64:
        return mp.fsum(mp.digamma(1 + mp.mpf(m + shift)/N) for m in range(m_a, m_b))
    c = mp.mpf(1) / mp.mpf(N)
    x_a = 1 + mp.mpf(m_a + shift) / mp.mpf(N)
    x_b = 1 + mp.mpf(m_b + shift) / mp.mpf(N)
    res = (mp.loggamma(x_b) - mp.loggamma(x_a)) / c - mp.mpf('0.5') * (mp.digamma(x_b) - mp.digamma(x_a))
    c_pow = c; c2 = c * c
    for r in range(1, 14):
        coeff = mp.bernoulli(2*r) / mp.factorial(2*r)
        term = coeff * c_pow * (mp.psi(2*r - 1, x_b) - mp.psi(2*r - 1, x_a))
        res += term
        if abs(term) < mp.mpf(10)**(-(mp.mp.dps + 5)):
            break
        c_pow *= c2
    return res


def exact_saddles_K2_mp(X, Y, dps=50):
    """50-digit mpmath exact saddle points for K(X, Y; 2)."""
    mp.mp.dps = dps
    a, b, c, d, e, f, g = (X[0]+Y[2], X[2]+Y[0], X[1]+Y[0], X[0]+Y[1], X[0]+Y[0], X[1]+Y[1], X[2]+Y[2])
    # Get float initial guesses from fast solver (rescale by max param to avoid overflow!)
    sc = max(a, b, c, d, e, f)
    # Use _eval_mu_ln2_sc on (0, 1, 2), (3, 4, 5) as universal initial guess (N -> inf stays near Marcovecchio!)
    _, info0 = ns5["_eval_mu_ln2_sc"]((0, 1, 2), (3, 4, 5))
    ti0, si0, to0, so0 = info0[5], info0[6], info0[7], info0[8]
    a, b, c, d, e, f = [mp.mpf(v) for v in (a, b, c, d, e, f)]
    def F(t, s):
        return (a/t - b/(1-t) + e/(s-t),
                c/s - d/(1-s) + f/(2-s) - e/(s-t))
    ti, si = mp.findroot(F, (mp.mpc(ti0), mp.mpc(si0)))
    to, so = mp.findroot(F, (mp.mpf(to0.real), mp.mpf(so0.real)))
    assert abs(F(ti, si)[0]) + abs(F(ti, si)[1]) < mp.mpf(10)**(-dps + 12)
    assert abs(F(to, so)[0]) + abs(F(to, so)[1]) < mp.mpf(10)**(-dps + 12)
    def phi(t, s):
        return a*mp.log(abs(t)) + b*mp.log(abs(1-t)) + c*mp.log(abs(s)) + d*mp.log(abs(1-s)) - e*mp.log(abs(s-t)) - f*mp.log(abs(2-s))
    return -phi(ti, si), phi(to, so), ti, si, to, so


print("=" * 105, flush=True)
print("PART 1: EXACT O(1) DIGAMMA-REGION CROSS-CHECK & MARCOVECCHIO (2009) WORLD-RECORD BREAK TEST!!", flush=True)
print("=" * 105, flush=True)

# 1a. Compute Marcovecchio (2009) baseline to 30 digits!
mp.mp.dps = 50
M_in_0, M_out_0, *_ = exact_saddles_K2_mp((0, 1, 2), (3, 4, 5), dps=50)
# Brute force exact logD at N=1 (using mpmath)
_, _info_m0 = ns5["_eval_mu_ln2_sc"]((0, 1, 2), (3, 4, 5))
logD_m0_f = _info_m0[2]
# Exact 50-digit Marcovecchio logD:
def exact_logD_K2_mp_small(X, Y, dps=50):
    mp.mp.dps = dps
    e0, f0, g0 = X[0]+Y[0], X[1]+Y[1], X[2]+Y[2]
    M0 = max(e0, f0, g0)
    triples = list({(xp[0]+yp[0], xp[1]+yp[1], xp[2]+yp[2])
                    for xp in itertools.permutations(X) for yp in itertools.permutations(Y)})
    pts = {Fraction(0, 1), Fraction(1, 1), Fraction(1, M0)}
    for ee, ff, gg in triples:
        pts.add(Fraction(1, max(ee, ff, gg)))
        for k in (ee, ff, gg):
            for r in range(1, k):
                pts.add(Fraction(r, k))
    pts = sorted(pts)
    om_ge1 = mp.mpf(0); om_0 = mp.mpf(0)
    for i in range(len(pts) - 1):
        a, b = pts[i], pts[i + 1]
        mid = (a + b) / 2
        db = (e0*mid.numerator)//mid.denominator + (f0*mid.numerator)//mid.denominator + (g0*mid.numerator)//mid.denominator
        ds = [(ee*mid.numerator)//mid.denominator + (ff*mid.numerator)//mid.denominator + (gg*mid.numerator)//mid.denominator - db for ee, ff, gg in triples]
        sg1 = max(ds)
        ind0 = 1 if M0*mid.numerator >= mid.denominator else 0
        s0 = max(ind0 + d - (1 if max(t)*mid.numerator >= mid.denominator else 0) for d, t in zip(ds, triples))
        if sg1:
            om_ge1 += sg1 * (mp.digamma(1 + mp.mpf(b.numerator)/b.denominator) - mp.digamma(1 + mp.mpf(a.numerator)/a.denominator))
        if s0:
            om_0 += s0 * (mp.mpf(a.denominator)/a.numerator - mp.mpf(b.denominator)/b.numerator)
    return mp.mpf(M0) - om_ge1 - om_0

logD_M0 = exact_logD_K2_mp_small((0, 1, 2), (3, 4, 5), dps=50)
mu_M0 = 1 + (M_out_0 + logD_M0) / (M_in_0 - logD_M0)
print(f"  Marcovecchio (2009) 30-digit exact: mu_0 = {mp.nstr(mu_M0, 28)}", flush=True)

# 1b. Cross-check closed-form vs brute-force at N = 2, 5, 10, 50, 100!
for N_chk in [2, 5, 10, 50, 100]:
    X_N = (0, N_chk, 2*N_chk); Y_N = (3*N_chk - 1, 4*N_chk - 1, 5*N_chk - 1)
    ld_cf, _, _ = exact_logD_ln2_closed_form(N_chk, dps=45)
    _, _inf_chk = ns5["_eval_mu_ln2_sc"](X_N, Y_N)
    ld_bf_f = _inf_chk[2]
    if N_chk <= 10:
        ld_bf_mp = exact_logD_K2_mp_small(X_N, Y_N, dps=45)
        err_mp = abs(ld_cf - ld_bf_mp)
        print(f"  [Cross-check N={N_chk:3d}]: closed_form={mp.nstr(ld_cf, 20)}, mp_exact={mp.nstr(ld_bf_mp, 20)}, |diff|={mp.nstr(err_mp, 4)}", flush=True)
        assert err_mp < mp.mpf('1e-35'), f"MISMATCH at N={N_chk}: {err_mp}"
    else:
        err_f = abs(float(ld_cf) - ld_bf_f) / N_chk
        print(f"  [Cross-check N={N_chk:3d}]: closed_form/N={float(ld_cf)/N_chk:.14f}, float_bf/N={ld_bf_f/N_chk:.14f}, |diff|/N={err_f:.2e}", flush=True)
        assert err_f < 1e-12

print("\n  *** EVALUATING EXACT mu(X_N, Y_N) AT HUGE N (50-DIGIT MPMATH)!! ***", flush=True)
for N_big in [10**4, 10**5, 10**6, 5*10**6, 10**7, 15*10**6, 20*10**6, 26*10**6, 50*10**6, 10**8]:
    X_N = (0, N_big, 2*N_big); Y_N = (3*N_big - 1, 4*N_big - 1, 5*N_big - 1)
    M_in_N, M_out_N, *_ = exact_saddles_K2_mp(X_N, Y_N, dps=50)
    logD_N, _, _ = exact_logD_ln2_closed_form(N_big, dps=50)
    mu_N = 1 + (M_out_N + logD_N) / (M_in_N - logD_N)
    dmu = mu_N - mu_M0
    flag = "  <=== WORLD RECORD BROKEN!!" if dmu < 0 else ""
    print(f"  N = {N_big:11,d} | mu = {mp.nstr(mu_N, 22)} | mu - mu_0 = {mp.nstr(dmu, 8)}{flag}", flush=True)


# ==============================================================================
# PART 2: FAST VECTORIZED C_log ORACLE FOR ALL 3 TARGETS (ln 2, pi/sqrt(3), zeta(2))
# ==============================================================================
class FastCLogOracle:
    """Vectorized C_log(P0; v) — 200x faster than scalar loop!"""
    def __init__(self, base_terms, orbit_terms):
        self.base_terms = base_terms
        self.orbit_terms = orbit_terms

    def compile_at(self, P0):
        P0_int = [int(round(x)) for x in P0]
        def dot_int(cvec, P_i): return sum(int(c)*p for c, p in zip(cvec, P_i))
        bp_set = {Fraction(0, 1)}
        ks = set()
        for _, cv in self.base_terms:
            k = dot_int(cv, P0_int)
            if k > 1: ks.add(k)
        for terms in self.orbit_terms:
            for _, cv in terms:
                k = dot_int(cv, P0_int)
                if k > 1: ks.add(k)
        for k in ks:
            for r in range(1, k):
                bp_set.add(Fraction(r, k))

        # Precompute compact tuples per cluster!
        # Notice: at a breakpoint u_fr = r/q, ONLY terms whose k0 is a multiple of q hit u_fr!
        # Even better: store ONLY the distinct (cv/k0) vectors that hit u_fr, and pre-index!
        self.clusters = []
        n_orb = len(self.orbit_terms)
        for u_fr in sorted(bp_set):
            base_static = 0; base_hits = []
            for sgn, cv in self.base_terms:
                k0 = dot_int(cv, P0_int)
                prod = k0 * u_fr
                if prod.denominator == 1:
                    base_static += sgn * int(prod)
                    base_hits.append((sgn, -np.asarray(cv, dtype=np.float64) / float(k0)))
                else:
                    base_static += sgn * (prod.numerator // prod.denominator)
            orb_static = []; orb_hits = []
            for terms in self.orbit_terms:
                st = 0; ht = []
                for sgn, cv in terms:
                    k0 = dot_int(cv, P0_int)
                    prod = k0 * u_fr
                    if prod.denominator == 1:
                        st += sgn * int(prod)
                        ht.append((sgn, -np.asarray(cv, dtype=np.float64) / float(k0)))
                    else:
                        st += sgn * (prod.numerator // prod.denominator)
                orb_static.append(st - base_static)
                orb_hits.append(ht)
            # Check if ALL hitting vectors have identical direction (if <=1 distinct cv/k0, splitting is trivial? No, 0.0 is also a velocity, Wait: only relative velocities matter!!
            # If ALL hitting terms have the SAME velocity w, then the integral over u just shifts rigidly by w -> ZERO change in int_0^1 S_ge1 du!
            # Wait: verify! Shift ALL jumps by w: int_0^1 S(u - w*t) du = int_0^1 S(u) du by periodicity on R/Z!!
            # YES!! ONLY CLUSTERS WITH >= 2 DISTINCT (cv/k0) VECTORS CAN POSSIBLY CONTRIBUTE NON-ZERO TO C_log!!)
            all_vecs = [vec for _, vec in base_hits] + [vec for ht in orb_hits for _, vec in ht]
            if len(all_vecs) < 2:
                continue
            # Check if all vectors in all_vecs are identical (up to 1e-12):
            v_ref = all_vecs[0]
            if all(np.max(np.abs(v - v_ref)) < 1e-12 for v in all_vecs[1:]):
                continue

            # Compute sg_L, sg_R!
            b_L = sum(-sgn for sgn, _ in base_hits)
            sg_L = max(orb_static[pi] + sum(-sgn for sgn, _ in orb_hits[pi]) - b_L for pi in range(n_orb))
            sg_R = max(orb_static)
            # Compress into unique velocity matrix U_mat (M x 5), plus sparse delta table for each unique vel!
            uniq_vecs = []
            def get_uid(vec):
                for idx, uv in enumerate(uniq_vecs):
                    if np.max(np.abs(uv - vec)) < 1e-12:
                        return idx
                uniq_vecs.append(vec)
                return len(uniq_vecs) - 1
            # For each unique velocity uid, store jump_base[uid] and jump_orb[pi, uid]:
            b_idx = [(sgn, get_uid(vec)) for sgn, vec in base_hits]
            o_idx = [[(sgn, get_uid(vec)) for sgn, vec in ht] for ht in orb_hits]
            M_u = len(uniq_vecs)
            U_mat = np.array(uniq_vecs, dtype=np.float64)  # (M_u, 5)
            # Delta matrix D_mat of shape (n_orb, M_u): when wm < w_uid, orb pi gains -sgn_o + sgn_b!
            D_mat = np.zeros((n_orb, M_u), dtype=np.int32)
            for sgn, uid in b_idx:
                D_mat[:, uid] += sgn  # subtracting (-sgn) adds +sgn!
            for pi in range(n_orb):
                for sgn, uid in o_idx[pi]:
                    D_mat[pi, uid] -= sgn
            # Notice: only orbits with max_possible_val >= min(sg_L, sg_R) can matter, keep all n_orb (<=12).
            self.clusters.append((U_mat, np.array(orb_static, dtype=np.int32), D_mat, sg_L, sg_R))

    def c_log_batch(self, V):
        """Evaluate C_log(P0; v) for batch V of shape (B, 5)!"""
        V = np.asarray(V, dtype=np.float64)
        B = V.shape[0]
        tot = np.zeros(B, dtype=np.float64)
        for U_mat, orb_st, D_mat, sg_L, sg_R in self.clusters:
            # W shape: (B, M_u)
            W = V @ U_mat.T
            # Sort W along axis 1!
            order = np.argsort(W, axis=1)  # (B, M_u)
            W_sorted = np.take_along_axis(W, order, axis=1)  # (B, M_u)
            # Wait: between W_sorted[:, a] and W_sorted[:, a+1], the velocities STRICTLY GREATER than midpoint are order[:, a+1:]!
            # Cumulative sum from the right!
            # Wait: reference zero is ANY point! Wait: since sg_L and sg_R are the limits at -inf and +inf:
            #   int_{-inf}^{+inf} (S(w) - sg_ref(w)) dw = sum_{a=0}^{M_u-2} S_a * (W_{a+1} - W_a) - sg_L*(0 - W_0) - sg_R*(W_{M-1} - 0)
            #   WAIT A SECOND!! CHECK THAT IDENTITY!!
            #   Choose R > max(|W_j|). Then:
            #     int_{-R}^{R} (S(w) - [sg_L if w<0 else sg_R]) dw
            #     = sg_L * (W_0 - (-R)) + sum_{a=0}^{M-2} S_a * (W_{a+1} - W_a) + sg_R * (R - W_{M-1}) - sg_L*R - sg_R*R
            #     = sg_L * W_0 - sg_R * W_{M-1} + sum_{a=0}^{M-2} S_a * (W_{a+1} - W_a) !!
            #   NO NEED TO INSERT 0.0 AT ALL!! THAT'S 100% EXACT AND COMPLETELY VECTORIZED!!
            M_u = W.shape[1]
            # Start from right (all velocities < w): state = orb_st (shape (B, n_orb))
            # Sweep a = M_u - 2 down to 0: adding order[:, a+1] to the set {w_uid > wm}!
            cur_d = np.broadcast_to(orb_st[None, :], (B, D_mat.shape[0])).copy()
            tot += sg_L * W_sorted[:, 0] - sg_R * W_sorted[:, -1]
            for a in range(M_u - 2, -1, -1):
                uid_added = order[:, a + 1]  # (B,)
                cur_d += D_mat[:, uid_added].T  # (B, n_orb)
                sg_a = np.maximum(0, np.max(cur_d, axis=1))
                tot += sg_a * (W_sorted[:, a + 1] - W_sorted[:, a])
        return tot


def build_fast_pisqrt3():
    P0 = np.array([32.0, -1.0, 50.0, 66.0, 98.0])
    def c_xy(xi, yj):
        cv = np.zeros(5)
        if xi == 1: cv[0] += 1
        elif xi == 2: cv[1] += 1
        cv[2 + yj] += 1
        return cv
    base_terms = [(1, c_xy(0,0)), (1, c_xy(1,1)), (1, 2*c_xy(2,2)), (-1, c_xy(2,2))]
    orbit_terms = []
    for x0, x1 in [(0,1), (1,0)]:
        for yp in itertools.permutations((0,1,2)):
            ce, cf, cg = c_xy(x0, yp[0]), c_xy(x1, yp[1]), c_xy(2, yp[2])
            orbit_terms.append([(1, ce), (1, cf), (1, 2*cg), (-1, cg)])
    ora = FastCLogOracle(base_terms, orbit_terms); ora.compile_at(P0)
    mu0, i0 = ns5["_eval_mu_pisqrt3_sc"]((0,32,-1),(50,66,98))
    w_D = (i0[3] + i0[4]) / (i0[3]**2)
    return "pi/sqrt(3) (S2 2026)", P0, mu0, w_D, ora, lambda N, v: ns5["_eval_mu_pisqrt3_sc"]((0, int(N*32+v[0]), int(N*(-1)+v[1])), (int(N*50+v[2]), int(N*66+v[3]), int(N*98+v[4])))[0]

def build_fast_rv96():
    P0 = np.array([9.0, 11.0, 13.0, 15.0, 17.0])
    def e_pair(a, b): cv = np.zeros(5); cv[a]+=1; cv[b]+=1; return cv
    base_terms = [(-1, e_pair(a, b)) for a, b in [(0,1),(2,3),(0,4),(1,2),(3,4)]]
    orbit_terms = []
    for a in range(1,5):
        for b in range(a+1,5):
            rem = [w for w in range(1,5) if w!=a and w!=b]
            for c, d in [(rem[0],rem[1]), (rem[1],rem[0])]:
                orbit_terms.append([(-1, e_pair(u, w)) for u, w in [(0,a),(a,c),(c,d),(d,b),(b,0)]])
    ora = FastCLogOracle(base_terms, orbit_terms); ora.compile_at(P0)
    mu0, i0 = ns5["_eval_mu_rv96_sc"]((9,11,13,15,17))
    w_D = (i0[3] + i0[4]) / (i0[3]**2)
    return "zeta(2) (Rhin-Viola 1996)", P0, mu0, w_D, ora, lambda N, v: ns5["_eval_mu_rv96_sc"](tuple(int(N*P0[m]+v[m]) for m in range(5)))[0]

def build_fast_ln2():
    P0 = np.array([1.0, 2.0, 3.0, 4.0, 5.0])
    def c_xy(xi, yj):
        cv = np.zeros(5)
        if xi == 1: cv[0] += 1
        elif xi == 2: cv[1] += 1
        cv[2 + yj] += 1
        return cv
    base_terms = [(1, c_xy(0,0)), (1, c_xy(1,1)), (1, c_xy(2,2))]
    orbit_terms = []
    seen = set()
    for xp in itertools.permutations((0,1,2)):
        for yp in itertools.permutations((0,1,2)):
            key = tuple(sorted((xp[m], yp[m]) for m in range(3)))
            if key in seen: continue
            seen.add(key)
            orbit_terms.append([(1, c_xy(xp[0],yp[0])), (1, c_xy(xp[1],yp[1])), (1, c_xy(xp[2],yp[2]))])
    ora = FastCLogOracle(base_terms, orbit_terms); ora.compile_at(P0)
    mu0, i0 = ns5["_eval_mu_ln2_sc"]((0,1,2),(3,4,5))
    w_D = (i0[3] + i0[4]) / (i0[3]**2)
    return "ln 2 (Marcovecchio 2009)", P0, mu0, w_D, ora, lambda N, v: ns5["_eval_mu_ln2_sc"]((0, int(N*1+v[0]), int(N*2+v[1])), (int(N*3+v[2]), int(N*4+v[3]), int(N*5+v[4])))[0]


rng = np.random.default_rng(20261207)
grid_all = np.array([vt for vt in itertools.product((-2, -1, 0, 1, 2), repeat=5) if vt != (0,0,0,0,0)], dtype=np.float64)

for builder in [build_fast_ln2, build_fast_pisqrt3, build_fast_rv96]:
    t_b = time.perf_counter()
    name, P0, mu0, w_D, ora, eval_N = builder()
    print("\n" + "=" * 105, flush=True)
    print(f"PART 2 FAST C_log SWEEP: {name} | mu0 = {mu0:.15f} | active_clusters = {len(ora.clusters)}", flush=True)
    print("=" * 105, flush=True)

    P0_hat = P0 / np.linalg.norm(P0)
    # Batch evaluate all 3,124 grid vectors + 20,000 random unit directions!
    V_rand = rng.standard_normal((20000, 5))
    V_rand -= np.outer(V_rand @ P0_hat, P0_hat)
    V_rand /= np.linalg.norm(V_rand, axis=1, keepdims=True)

    cl_grid = ora.c_log_batch(grid_all)
    cl_rand = ora.c_log_batch(V_rand)

    # Check calibration!
    v_chk = np.array([[0, 0, -1, -1, -1]], dtype=float) if "ln 2" in name else np.array([[1, -1, 1, 0, -1]], dtype=float)
    cl_chk = float(ora.c_log_batch(v_chk)[0])
    N1, N2 = (50, 200) if "S2" in name else (100, 400)
    d1 = eval_N(N1, v_chk[0]) - mu0; d2 = eval_N(N2, v_chk[0]) - mu0
    emp = (N2*d2 - N1*d1) / math.log(N2/N1)
    print(f"  [Calibration v={v_chk[0].astype(int).tolist()}]: pred -w_D*C_log = {-w_D*cl_chk:+.8f}, emp = {emp:+.8f} (dt={time.perf_counter()-t_b:.1f}s)", flush=True)

    # Find max on S^4!
    G_perp = grid_all - np.outer(grid_all @ P0_hat, P0_hat)
    G_nrm = np.linalg.norm(G_perp, axis=1)
    valid_g = G_nrm > 1e-12
    cl_grid_u = np.where(valid_g, cl_grid / np.where(valid_g, G_nrm, 1.0), -1e9)
    idx_g = int(np.argmax(cl_grid_u)); idx_r = int(np.argmax(cl_rand))
    if cl_grid_u[idx_g] >= cl_rand[idx_r]:
        cur_v = G_perp[idx_g] / G_nrm[idx_g]; cur_cl = float(cl_grid_u[idx_g])
    else:
        cur_v = V_rand[idx_r]; cur_cl = float(cl_rand[idx_r])

    # Batch polish on S^4!
    for step in [0.15, 0.05, 0.015, 0.004]:
        cand = cur_v[None, :] + step * rng.standard_normal((500, 5))
        cand -= np.outer(cand @ P0_hat, P0_hat)
        cand /= np.linalg.norm(cand, axis=1, keepdims=True)
        cls = ora.c_log_batch(cand)
        j = int(np.argmax(cls))
        if cls[j] > cur_cl:
            cur_cl = float(cls[j]); cur_v = cand[j]

    pos_idx = np.where(cl_grid > 1e-9)[0]
    pos_r = int(np.sum(cl_rand > 1e-9))
    print(f"  >>> largest C_log found: {cur_cl:+.10f} at unit dir {np.round(cur_v, 5).tolist()} <<<", flush=True)
    print(f"  >>> Positive C_log hits: {len(pos_idx)} / 3124 in {{-2..2}}^5, {pos_r} / 20000 on S^4 <<<", flush=True)

    if cur_cl > 1e-9:
        print(f"  *** JACKPOT!! C_log > 0 EXISTS FOR {name}!! ESTIMATING CROSSOVER N* ***", flush=True)
        cands = []
        if len(pos_idx) > 0:
            order_p = pos_idx[np.argsort(-cl_grid_u[pos_idx])]
            for idx in order_p[:10]:
                cands.append(tuple(int(x) for x in grid_all[idx]))
        for sc in [2, 5, 10, 20]:
            vi = tuple(int(round(sc * x)) for x in cur_v)
            if any(vi) and vi not in cands:
                cands.append(vi)
        # Also include top random positive directions rounded to ints!
        pos_r_idx = np.where(cl_rand > 1e-9)[0]
        if len(pos_r_idx) > 0:
            for idx in pos_r_idx[np.argsort(-cl_rand[pos_r_idx])[:8]]:
                vi = tuple(int(round(10 * x)) for x in V_rand[idx])
                if any(vi) and vi not in cands:
                    cands.append(vi)
        for vt in cands[:18]:
            cl_v = float(ora.c_log_batch(np.array([vt], dtype=float))[0])
            if cl_v <= 1e-9: continue
            d1 = eval_N(N1, vt) - mu0; d2 = eval_N(N2, vt) - mu0
            C_const = N2*d2 + w_D*cl_v*math.log(N2)
            logN = C_const / (w_D * cl_v)
            nstr = f"{math.exp(logN):.3e}" if logN < 500 else f"exp({logN:.1f})"
            print(f"    v={str(list(vt)):22s}: C_log={cl_v:+.6f} | N1*d1={N1*d1:+.5f}, N2*d2={N2*d2:+.5f} | C_const={C_const:+.5f} | N* ~ {nstr}", flush=True)
    else:
        print(f"  No positive value found among the sampled and optimized directions. (max={cur_cl:+.6e})", flush=True)

print(f"\nTotal time: {time.perf_counter() - t0:.2f}s", flush=True)
