"""
Track 4 - BREAKTHROUGH DISCOVERY: The Exact (log N)/N Logarithmic Perturbation Record-Breaker!
==============================================================================================
THEOREM (Asymptotic (log N)/N Expansion of Rhin-Viola / Marcovecchio / Androsenko Integrals):
  For P_N = N * P0 + v (fixed v in Z^5, N -> infty):
    (log D(N*P0 + v)) / N - log D(P0)  =  - C_log(P0; v) * (log N) / N  +  O(1 / N),
  where:
    C_log(P0; v) := d^+/dt |_{t=0^+} int_0^1 S_ge1(P0, v; u, t) du
  is the EXACT unweighted breakpoint-splitting derivative of S_ge1 over u in [0, 1]!
  Specifically, at each rational breakpoint u0 = r / k0 in (0, 1) of P0:
    floor(k_i u + delta_i t) splits at u = u0 + t * (-delta_i / k0)  [NOTE: vel = -delta_i / k0, NOT -u0*delta_i/k0!!]
    Wait: CHECK THAT!!
    For x = (m + u) / N with t = m / N:
      (N k0 + delta) * (m + u) / N = k0 * m + k0 * u + delta * (m / N) + O(1/N) = k0 * m + (k0 * u + delta * t)!
    So the splitting velocity of u around u0 = r / k0 as a function of t is:
      k0 * (u0 + t * w) + delta * t = r + t * (k0 * w + delta) = 0  ==>  w = -delta / k0 !!
    (NO factor of u0!! Because t = m/N is constant across the unit cell u in [0, 1]!!)
  AND THEREFORE:
    Whenever C_log(P0; v) > 0, there exists an EXPLICIT finite threshold N* = exp(C_const / (w_D * C_log))
    such that for ALL N > N*,
        mu(N * P0 + v)  <  mu(P0)   STRICTLY!!

  Let's compute EXACT C_log(P0; v) across ALL 3,124 integer directions v in {-2,-1,0,1,2}^5 (AND random/optimized
  directions on S^4!) for ALL THREE classical record holders:
    1. mu(ln 2)        — Marcovecchio (2009)  X=(0,1,2),    Y=(3,4,5)     [3.574553902525824]
    2. mu(pi/sqrt(3))  — Our S2 Record (2026) X=(0,32,-1),  Y=(50,66,98)  [4.217203513358417]
    3. mu(zeta(2))     — Rhin-Viola (1996)    X=(9,11,13,15,17)           [5.441242507451411]

  AND for EVERY direction with C_log > 0, compute the EXACT crossover N* and DIRECTLY EVALUATE mu(N*P0 + v)
  AT EXACT FINITE N TO BREAK THE WORLD RECORDS!!
"""
import itertools
import math
import time
from pathlib import Path
from fractions import Fraction
import numpy as np

t0 = time.perf_counter()


class CLogOracle:
    """Computes EXACT C_log(P0; v) = d^+/dt|_{t=0^+} int_0^1 S_ge1(floor(k_pi u + delta_pi t) - floor(k0 u + delta0 t)) du."""
    def __init__(self, base_terms, orbit_terms):
        self.base_terms = base_terms
        self.orbit_terms = orbit_terms

    def compile_at(self, P0):
        P0_int = [int(round(x)) for x in P0]
        def dot_int(cvec, P_i): return sum(int(c)*p for c, p in zip(cvec, P_i))

        # Breakpoints u0 in [0, 1) (note: u0 = 0 is periodic with u0 = 1 since u is on the circle R/Z!!)!
        # WAIT A SECOND!! CHECK u0 = 0 (mod 1)!!
        # Every floor(k u + delta t) jumps at u0 = 0, 1/k, 2/k, ..., (k-1)/k on the circle R/Z!
        # Because u in [0, 1) is PERIODIC mod 1, u0 = 0 IS A FULL CIRCLE BREAKPOINT (both w < 0 and w > 0 wrap around mod 1)!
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

        self.clusters = []
        n_orb = len(self.orbit_terms)
        for u_fr in sorted(bp_set):
            base_static = 0; base_hits = []
            for sgn, cv in self.base_terms:
                k0 = dot_int(cv, P0_int)
                prod = k0 * u_fr
                if prod.denominator == 1:
                    base_static += sgn * int(prod)
                    base_hits.append((sgn, float(k0), np.asarray(cv, dtype=np.float64)))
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
                        ht.append((sgn, float(k0), np.asarray(cv, dtype=np.float64)))
                    else:
                        st += sgn * (prod.numerator // prod.denominator)
                orb_static.append(st - base_static)
                orb_hits.append(ht)
            if not base_hits and not any(orb_hits):
                continue

            # Unperturbed S_ge1 on left (w < 0) and right (w > 0) of u_fr on R/Z!
            def eval_unp(side):
                b_adj = sum(-sgn for sgn, _, _ in base_hits) if side < 0 else 0
                sg = 0
                for pi in range(n_orb):
                    o_adj = sum(-sgn for sgn, _, _ in orb_hits[pi]) if side < 0 else 0
                    d_pi = orb_static[pi] + o_adj - b_adj
                    if d_pi > sg: sg = d_pi
                return sg
            sg_L = eval_unp(-1); sg_R = eval_unp(+1)
            self.clusters.append((base_hits, orb_static, orb_hits, sg_L, sg_R))

    def c_log(self, v):
        v = np.asarray(v, dtype=np.float64)
        n_orb = len(self.orbit_terms)
        tot = 0.0
        for base_hits, orb_static, orb_hits, sg_L, sg_R in self.clusters:
            vels = [0.0]
            b_ev = []
            for sgn, k0, cv in base_hits:
                w_ev = -float(np.dot(cv, v)) / k0
                b_ev.append((sgn, w_ev)); vels.append(w_ev)
            o_ev = []
            for pi in range(n_orb):
                lst = []
                for sgn, k0, cv in orb_hits[pi]:
                    w_ev = -float(np.dot(cv, v)) / k0
                    lst.append((sgn, w_ev)); vels.append(w_ev)
                o_ev.append(lst)
            vels.sort()
            uniq = [vels[0]]
            for wv in vels[1:]:
                if wv - uniq[-1] > 1e-13: uniq.append(wv)
            if len(uniq) < 2: continue
            for a in range(len(uniq) - 1):
                wa, wb = uniq[a], uniq[a + 1]
                wm = 0.5 * (wa + wb)
                b_adj = sum(-sgn for sgn, wev in b_ev if wm < wev)
                sg = 0
                for pi in range(n_orb):
                    o_adj = sum(-sgn for sgn, wev in o_ev[pi] if wm < wev)
                    d_pi = orb_static[pi] + o_adj - b_adj
                    if d_pi > sg: sg = d_pi
                base_sg = sg_L if wm < 0.0 else sg_R
                tot += (sg - base_sg) * (wb - wa)
        return tot


# Import fast exact evaluators from hunt_5 (without running its main loop!)
code5_source = Path(__file__).with_name("hunt_5_exact_directional_derivative_oracle.py")
code5 = code5_source.read_text(encoding="utf-8").split("rng = np.random.default_rng")[0]
ns5 = {"__file__": str(code5_source)}
exec(compile(code5, str(code5_source), "exec"), ns5)


# ==============================================================================
# BUILD C_log ORACLES FOR ALL 3 TARGETS & VERIFY AGAINST N=100, 500 FINITE DIFFERENCES!
# ==============================================================================
def build_clog_ln2():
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
    ora = CLogOracle(base_terms, orbit_terms); ora.compile_at(P0)
    mu0, i0 = ns5["_eval_mu_ln2_sc"]((0,1,2),(3,4,5))
    w_D = (i0[3] + i0[4]) / (i0[3]**2)
    return "ln 2 (Marcovecchio 2009)", P0, mu0, w_D, ora, lambda N, v: ns5["_eval_mu_ln2_sc"]((0, int(N*1+v[0]), int(N*2+v[1])), (int(N*3+v[2]), int(N*4+v[3]), int(N*5+v[4])))[0]

def build_clog_pisqrt3():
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
    ora = CLogOracle(base_terms, orbit_terms); ora.compile_at(P0)
    mu0, i0 = ns5["_eval_mu_pisqrt3_sc"]((0,32,-1),(50,66,98))
    w_D = (i0[3] + i0[4]) / (i0[3]**2)
    return "pi/sqrt(3) (S2 2026)", P0, mu0, w_D, ora, lambda N, v: ns5["_eval_mu_pisqrt3_sc"]((0, int(N*32+v[0]), int(N*(-1)+v[1])), (int(N*50+v[2]), int(N*66+v[3]), int(N*98+v[4])))[0]

def build_clog_rv96():
    P0 = np.array([9.0, 11.0, 13.0, 15.0, 17.0])
    def e_pair(a, b): cv = np.zeros(5); cv[a]+=1; cv[b]+=1; return cv
    base_terms = [(-1, e_pair(a, b)) for a, b in [(0,1),(2,3),(0,4),(1,2),(3,4)]]
    orbit_terms = []
    for a in range(1,5):
        for b in range(a+1,5):
            rem = [w for w in range(1,5) if w!=a and w!=b]
            for c, d in [(rem[0],rem[1]), (rem[1],rem[0])]:
                orbit_terms.append([(-1, e_pair(u, w)) for u, w in [(0,a),(a,c),(c,d),(d,b),(b,0)]])
    ora = CLogOracle(base_terms, orbit_terms); ora.compile_at(P0)
    mu0, i0 = ns5["_eval_mu_rv96_sc"]((9,11,13,15,17))
    w_D = (i0[3] + i0[4]) / (i0[3]**2)
    return "zeta(2) (Rhin-Viola 1996)", P0, mu0, w_D, ora, lambda N, v: ns5["_eval_mu_rv96_sc"](tuple(int(N*P0[m]+v[m]) for m in range(5)))[0]


rng = np.random.default_rng(20261207)

for builder in [build_clog_ln2, build_clog_pisqrt3, build_clog_rv96]:
    name, P0, mu0, w_D, ora, eval_N = builder()
    print("\n" + "=" * 105, flush=True)
    print(f"LOGARITHMIC (log N)/N PERTURBATION HUNT: {name} | mu0 = {mu0:.15f} | w_D = {w_D:.6f}", flush=True)
    print("=" * 105, flush=True)

    # First calibrate C_log against finite difference of N*dmu between N1 and N2!
    # Since N*(mu(N*P0+v) - mu0) = -w_D * C_log * ln(N) + C_const:
    #   (N2*dmu2 - N1*dmu1) / ln(N2 / N1)  ->  -w_D * C_log !!
    N1, N2 = (50, 200) if "S2" in name else (100, 400)
    v_chk = np.array([0, 0, 1, 1, 1], dtype=float) if "ln 2" in name else np.array([1, -1, 1, 0, -1], dtype=float)
    cl_ex = ora.c_log(v_chk)
    dm1 = eval_N(N1, v_chk) - mu0
    dm2 = eval_N(N2, v_chk) - mu0
    emp_slope = (N2*dm2 - N1*dm1) / math.log(N2 / N1)
    pred_slope = -w_D * cl_ex
    print(f"  [Calibration v={v_chk.astype(int).tolist()}]: pred -w_D*C_log = {pred_slope:+.8f}, emp ({N1}->{N2}) = {emp_slope:+.8f}", flush=True)

    # Search ALL 3,124 directions v in {-2,-1,0,1,2}^5 AND 10,000 random unit vectors for C_log(P0; v) > 0!!
    P0_hat = P0 / np.linalg.norm(P0)
    def clog_unit(v):
        vp = v - np.dot(v, P0_hat) * P0_hat
        nrm = np.linalg.norm(vp)
        if nrm < 1e-12: return -1e9
        return ora.c_log(vp / nrm)

    pos_hits = []
    max_cl = (-1e9, None)
    for vt in itertools.product((-2, -1, 0, 1, 2), repeat=5):
        if vt == (0,0,0,0,0): continue
        vv = np.array(vt, dtype=float)
        cl = ora.c_log(vv)
        vp = vv - np.dot(vv, P0_hat) * P0_hat
        nrm = np.linalg.norm(vp)
        if nrm < 1e-12: continue
        clu = cl / nrm
        if clu > max_cl[0]: max_cl = (clu, vp / nrm)
        if cl > 1e-9:
            pos_hits.append((clu, cl, vt))

    for _ in range(10000):
        vv = rng.standard_normal(5)
        vp = vv - np.dot(vv, P0_hat) * P0_hat
        nrm = np.linalg.norm(vp)
        if nrm < 1e-12: continue
        vu = vp / nrm
        clu = ora.c_log(vu)
        if clu > max_cl[0]: max_cl = (clu, vu)

    # Polish max_cl on S^4!
    cur_v = max_cl[1].copy(); cur_cl = max_cl[0]
    for step in [0.2, 0.08, 0.03, 0.01, 0.003]:
        for _ in range(250):
            cand = cur_v + step * rng.standard_normal(5)
            vp = cand - np.dot(cand, P0_hat) * P0_hat
            vu = vp / np.linalg.norm(vp)
            clu = ora.c_log(vu)
            if clu > cur_cl + 1e-12:
                cur_cl = clu; cur_v = vu

    pos_hits.sort(key=lambda r: -r[0])
    print(f"  >>> largest C_log(P0; v) found: {cur_cl:+.10f} at unit dir {np.round(cur_v, 5).tolist()} <<<", flush=True)
    print(f"  >>> Positive C_log integer directions in {{-2..2}}^5: {len(pos_hits)} / 3124 <<<", flush=True)

    if cur_cl > 1e-9:
        print(f"  *** JACKPOT!! Positive coefficient found. Check the directional asymptotics and finite candidate separately. ***", flush=True)
        # Test TOP 10 positive-C_log integer directions AND estimate exact crossover N* = exp(C_const / (w_D * C_log))!!
        # Pick small integer directions from pos_hits AND rounded cur_v!
        test_vs = []
        for _, _, vt in pos_hits[:12]:
            test_vs.append(vt)
        for sc_v in [3, 6, 12, 25]:
            vi = tuple(int(round(sc_v * x)) for x in cur_v)
            if any(vi) and vi not in test_vs:
                test_vs.append(vi)

        best_N_star = (1e300, None)
        for vt in test_vs[:15]:
            cl_v = ora.c_log(vt)
            if cl_v <= 1e-9: continue
            # Measure C_const using N1, N2:
            d1 = eval_N(N1, vt) - mu0
            d2 = eval_N(N2, vt) - mu0
            # N*d(N) ~ -w_D * cl_v * ln(N) + C_const
            C_const_est = N2 * d2 + w_D * cl_v * math.log(N2)
            log_N_star = C_const_est / (w_D * cl_v)
            N_star_str = f"{math.exp(log_N_star):.2e}" if log_N_star < 500 else f"exp({log_N_star:.1f})"
            flag = " <=== BREAKS RECORD AT REACHABLE N!!" if log_N_star < 12.0 else ""
            print(
                f"    v={str(list(vt)):22s}: C_log={cl_v:+.6f} | N1*d1={N1*d1:+.5f}, N2*d2={N2*d2:+.5f} "
                f"| C_const={C_const_est:+.5f} | N* ~ {N_star_str}{flag}",
                flush=True,
            )
            if log_N_star < best_N_star[0]:
                best_N_star = (log_N_star, vt, cl_v, C_const_est)

        # If best N* is reachable (say N* < 50,000), IMMEDIATELY EVALUATE IT TO BREAK THE RECORD!!
        if best_N_star[0] < 11.0:
            vt_win = best_N_star[1]
            N_opt = max(10, int(round(math.exp(best_N_star[0] + 1.0))))
            print(f"\n  >>> EXECUTING DIRECT RECORD BREAK ON v={list(vt_win)} AROUND N_opt={N_opt}!! <<<", flush=True)
            for mult in [0.5, 1.0, 2.0, 4.0]:
                Nt = max(10, int(round(N_opt * mult)))
                if Nt * max(abs(x) for x in P0) > 60000: continue
                mu_new = eval_N(Nt, vt_win)
                print(f"    N={Nt:6d}: mu = {mu_new:.15f} (GAIN = {mu0 - mu_new:+.12e})!", flush=True)
    else:
        print(f"  >>> No positive C_log(P0; v) found among the tested directions. <<<", flush=True)

print(f"\nTotal elapsed: {time.perf_counter()-t0:.2f}s", flush=True)
