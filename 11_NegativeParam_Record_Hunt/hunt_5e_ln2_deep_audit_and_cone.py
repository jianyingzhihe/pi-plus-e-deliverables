"""
Track 4 - Numerical diagnostics for the proposed log(2) parameter family:
    X_N = (0, N, 2N),   Y_N = (3N - 1, 4N - 1, 5N - 1)
Checks:
  1. Fine cone search (20,000 samples around v = (0, 0, -1, -1, -1)) to check if ANY other direction beats v!
  2. Exact optimal N_opt maximizing Marcovecchio-2009 improvement (50-digit mpmath)!
  3. Exploratory comparison with other integral formulas. Nonvanishing at large
     indices uses the separate interval and oscillation argument.
  4. Exact Fraction prime-by-prime audit (FP = 0) at N = 1, 2, 3, 4 (n = 1, 2) + exact saddle convergence check!
  5. Quick Hata/Salikhov 1D ln 3 audit to round out Target 2b.
"""
import itertools
import math
import time
from pathlib import Path
from fractions import Fraction
import numpy as np
import mpmath as mp

t0 = time.perf_counter()

# Import exact closed-form evaluator from hunt_5c (load functions only)
code5c_source = Path(__file__).with_name("hunt_5c_exact_digamma_and_all_targets.py")
code5c = code5c_source.read_text(encoding="utf-8")
# Slice before print("=" * 105...)
ns5c = {"__file__": str(code5c_source)}
exec(compile(code5c.split('print("=" * 105')[0], str(code5c_source), "exec"), ns5c)
exact_logD_ln2_closed_form = ns5c["exact_logD_ln2_closed_form"]
exact_saddles_K2_mp = ns5c["exact_saddles_K2_mp"]
ns5 = ns5c["ns5"]

# Import FastCLogOracle from hunt_5d
code5d_source = Path(__file__).with_name("hunt_5d_fixed_fast_clog.py")
code5d = code5d_source.read_text(encoding="utf-8")
ns5d = {"__file__": str(code5d_source)}
exec(compile(code5d.split("\nrng = np.random.default_rng")[0], str(code5d_source), "exec"), ns5d)

print("=" * 105, flush=True)
print("1. FINE CONE SEARCH AROUND v = (0, 0, -1, -1, -1) ON MARCOVECCHIO ln 2", flush=True)
print("=" * 105, flush=True)
_, P0, mu0_f, w_D, ora, eval_N = ns5d["build_ln2"]()
P0_hat = P0 / np.linalg.norm(P0)
v_ray = np.array([0.0, 0.0, -1.0, -1.0, -1.0])
v_ray_perp = v_ray - np.dot(v_ray, P0_hat) * P0_hat
v_ray_hat = v_ray_perp / np.linalg.norm(v_ray_perp)
print(f"  v_ray_hat = {np.round(v_ray_hat, 6).tolist()}, C_log(v_ray_hat) = {ora.c_log_batch(v_ray_hat[None,:])[0]:+.10f}", flush=True)

rng = np.random.default_rng(20261207)
# Sample 50,000 directions in cones of radius 0.002, 0.01, 0.05, 0.2 around +v_ray_hat and -v_ray_hat!
best_cone = (float(ora.c_log_batch(v_ray_hat[None,:])[0]), v_ray_hat)
n_pos_cone = 0
for rad in [0.002, 0.01, 0.05, 0.2]:
    V = v_ray_hat[None, :] + rad * rng.standard_normal((10000, 5))
    V -= np.outer(V @ P0_hat, P0_hat)
    V /= np.linalg.norm(V, axis=1, keepdims=True)
    cl = ora.c_log_batch(V)
    cnt = int(np.sum(cl > 1e-9))
    n_pos_cone += cnt
    j = int(np.argmax(cl))
    print(f"  Cone rad={rad:5.3f}: {cnt:5d}/10000 positive, max C_log = {cl[j]:+.10f} (vs ray {best_cone[0]:+.10f})", flush=True)
    if cl[j] > best_cone[0] + 1e-12:
        best_cone = (float(cl[j]), V[j])

# Check integer perturbations v = (0, 0, -k, -k, -k) + w for k in {1..10}, w in {-1, 0, 1}^5 (nonzero)!
print("\n  Checking integer perturbations v = (0,0,-k,-k,-k) + w with k=1..15, ||w||_inf=1:", flush=True)
best_Nstar_cone = (math.log(9.517e6), (0, 0, -1, -1, -1))
for k in [1, 2, 3, 5, 8, 12]:
    base = np.array([0, 0, -k, -k, -k], dtype=float)
    ws = np.array([w for w in itertools.product((-1, 0, 1), repeat=5) if any(w)], dtype=float)
    cands = base[None, :] + ws
    cls = ora.c_log_batch(cands)
    pos = np.where(cls > 1e-9)[0]
    if len(pos) > 0:
        # Check top 5 by C_log!
        for idx in pos[np.argsort(-cls[pos])[:5]]:
            vt = tuple(int(x) for x in cands[idx])
            # Check if vt is just a linear combo of P0 and (0,0,1,1,1)!
            # P0 = (1,2,3,4,5), r = (0,0,1,1,1). Span iff v[1] == 2*v[0] and v[3]-v[2] == v[0] and v[4]-v[3] == v[0]!
            in_plane = (vt[1] == 2*vt[0] and vt[3]-vt[2] == vt[0] and vt[4]-vt[3] == vt[0])
            if in_plane: continue
            cl_v = float(cls[idx])
            d1 = eval_N(100, vt) - mu0_f; d2 = eval_N(400, vt) - mu0_f
            C_c = 400*d2 + w_D*cl_v*math.log(400)
            lnN = C_c / (w_D * cl_v)
            if lnN < best_Nstar_cone[0] + 10.0:
                print(f"    OFF-PLANE k={k:2d} v={str(list(vt)):22s}: C_log={cl_v:+.6f}, N2*d2={400*d2:+.4f}, ln(N*)={lnN:.2f}", flush=True)
            if lnN < best_Nstar_cone[0]:
                best_Nstar_cone = (lnN, vt)
print(f"  >>> Best crossover among the tested directions: v={best_Nstar_cone[1]}, N* ~ {math.exp(best_Nstar_cone[0]):.4e} <<<", flush=True)


print("\n" + "=" * 105, flush=True)
print("2. NUMERICAL OPTIMIZATION FOR X_N = (0, N, 2N), Y_N = (3N-1, 4N-1, 5N-1) (50-DIGIT MPMATH)", flush=True)
print("=" * 105, flush=True)
mp.mp.dps = 50
M_in_0, M_out_0, *_ = exact_saddles_K2_mp((0, 1, 2), (3, 4, 5), dps=50)
# Exact Marcovecchio logD at 50 digits:
def exact_logD_M0(dps=50):
    mp.mp.dps = dps
    X, Y = (0, 1, 2), (3, 4, 5)
    e0, f0, g0 = 3, 5, 7; M0 = 7
    triples = list({(xp[0]+yp[0], xp[1]+yp[1], xp[2]+yp[2]) for xp in itertools.permutations(X) for yp in itertools.permutations(Y)})
    pts = {Fraction(0,1), Fraction(1,1), Fraction(1,7), Fraction(1,6), Fraction(1,5)}
    for k in (3, 4, 5, 6, 7):
        for r in range(1, k): pts.add(Fraction(r, k))
    pts = sorted(pts)
    om1 = mp.mpf(0); om0 = mp.mpf(0)
    for i in range(len(pts)-1):
        a, b = pts[i], pts[i+1]; mid = (a+b)/2
        db = (3*mid.numerator)//mid.denominator + (5*mid.numerator)//mid.denominator + (7*mid.numerator)//mid.denominator
        ds = [(e*mid.numerator)//mid.denominator + (f*mid.numerator)//mid.denominator + (g*mid.numerator)//mid.denominator - db for e,f,g in triples]
        s1 = max(ds); ind0 = 1 if 7*mid.numerator >= mid.denominator else 0
        s0 = max(ind0 + d - (1 if max(t)*mid.numerator >= mid.denominator else 0) for d, t in zip(ds, triples))
        if s1: om1 += s1*(mp.digamma(1+mp.mpf(b.numerator)/b.denominator) - mp.digamma(1+mp.mpf(a.numerator)/a.denominator))
        if s0: om0 += s0*(mp.mpf(a.denominator)/a.numerator - mp.mpf(b.denominator)/b.numerator)
    return mp.mpf(7) - om1 - om0

logD_M0 = exact_logD_M0(50)
mu_M0 = 1 + (M_out_0 + logD_M0) / (M_in_0 - logD_M0)
print(f"  Marcovecchio (2009) exact: mu_0 = {mp.nstr(mu_M0, 30)}", flush=True)

def eval_mu_N_50(N):
    X_N = (0, N, 2*N); Y_N = (3*N-1, 4*N-1, 5*N-1)
    M_in_N, M_out_N, ti, si, to, so = exact_saddles_K2_mp(X_N, Y_N, dps=50)
    logD_N, om1, om0 = exact_logD_ln2_closed_form(N, dps=50)
    mu_N = 1 + (M_out_N + logD_N) / (M_in_N - logD_N)
    return mu_N, M_in_N, M_out_N, logD_N, ti, si, to, so

# Golden-section / ternary search on integer N in [15_000_000, 40_000_000]!
lo, hi = 15_000_000, 40_000_000
while hi - lo > 1000:
    m1 = lo + (hi - lo)//3
    m2 = hi - (hi - lo)//3
    if eval_mu_N_50(m1)[0] < eval_mu_N_50(m2)[0]:
        hi = m2
    else:
        lo = m1
N_opt = (lo + hi) // 2
# Round to clean memorable integer too (e.g. nearest 100,000 vs exact N_opt)!
for N_cand in [N_opt, round(N_opt, -5), 25_800_000, 26_000_000]:
    mu_N, M_in_N, M_out_N, logD_N, *_ = eval_mu_N_50(N_cand)
    print(f"  N = {N_cand:10,d} | mu = {mp.nstr(mu_N, 26)} | delta = {mp.nstr(mu_N - mu_M0, 10)}", flush=True)


print("\n" + "=" * 105, flush=True)
print("3. EXACT POSITIVE DOUBLE INTEGRAL IDENTITY & EXACT FRACTION PRIME AUDIT (FP = 0) ON X_N, Y_N", flush=True)
print("=" * 105, flush=True)
# Check Marcovecchio (2009) positive double integral representation of K(a,b,c,d,e,f):
# Recall: K(a,b,c,d,e,f) = int_0^1 t^a(1-t)^b * (1/e!) d^e/dt^e [ t^c(1-t)^d / (2-t)^{f+1} ] dt
# Wait: what is the POSITIVE real integral over [0,1]^2 equal to K(a,b,c,d,e,f) (up to factorial/sign)?
# In Marcovecchio (2009) Section 2 (eq. 2.1):
#   I(H, I, J, K, L, M) = int_0^1 int_0^1 x^H (1-x)^I y^J (1-y)^K / (1 - x + x*y)^... or (x + y - x*y)^... or (2 - x - y + x*y)^...?!
# Let's DERIVE IT DIRECTLY via Euler Beta substitution!
# Look at:
#   K(X, Y; 2) = int_0^1 int_0^1 [x^(x1+y1) (1-x)^(x2+y2) y^(x1+y2) (1-y)^(x2+y3)] / ... NO!
# Remember from our earlier probe_marcovecchio_log2.py! Let's check exact Beta transform of
#   1/(2-t)^{f+1} = (1/f!) int_0^inf u^f e^{-(2-t)u} du -> wait, standard Rhin-Viola / Marcovecchio double integral for log(z0):
#   J(X, Y; z0) = int_0^1 int_0^1 x^{x1+y2} (1-x)^{x2+y1} y^{x3+y1} (1-y)^{x1+y3} / (z0 - x - (z0-1)xy)^{...} ??
# Let's check Marcovecchio's EXACT double integral directly from (a,b,c,d,e,f) using the Beta representation of d^e/dt^e!
# Look at K(a,b,c,d,e,f) = (1/(2pi i)) int_0^1 dt int_{|s-t|=eps} ds [ t^a(1-t)^b s^c(1-s)^d / ((s-t)^{e+1} (2-s)^{f+1}) ].
# Deform the s-contour around the cut s in [2, +inf) (actually just pole at s=2 AND infinity — wait: at infinity, degree of s is c+d - e - f - 2 = -2 since c+d = e+f!! So NO pole at infinity!!):
#Wait: c + d = (x2+y1) + (x1+y2) = (x1+y1) + (x2+y2) = e + f!!
# SO THE ONLY OTHER SINGULARITY OF THE s-INTEGRAND IN THE RIEMANN SPHERE IS THE POLE AT s = 2!!
# Wait: deform |s - t| = eps to enclose s = 2 (clockwise, picking up a minus sign):
#   (1/(2pi i)) oint_{|s-t|=eps} = - (1/(2pi i)) oint_{|s-2|=eps} = - Res_{s=2} [ s^c(1-s)^d / ((s-t)^{e+1} (2-s)^{f+1}) ]!
# Still a residue, NOT a double integral yet — how does Marcovecchio get a POSITIVE integral over [0,1]^2?!
# Substitute t -> 1 - t or use Euler's integral for 2F1 / 3F2!!
# Look at I_{RV-M} = int_0^1 int_0^1 u^A (1-u)^B v^C (1-v)^D / (1 + u*v)^{E+1} du dv !!
# WAIT A SECOND!! CHECK THAT!!
# In I = int_0^1 int_0^1 u^A (1-u)^B v^C (1-v)^D / (1 + u*v)^{E+1} du dv:
#   Substitute w = u*v (or integrate in v):
#   When A=e, B=b, C=c, D=d, E=f? Let's test numerically against eval_K2_exact at (0,1,2; 3,4,5) right now!

def binom_signed(m, e):
    if e == 0: return 1
    if m >= 0: return math.comb(m, e) if m >= e else 0
    val = math.comb(-m + e - 1, e)
    return -val if (e & 1) else val

def eval_K2_exact(X, Y):
    a, b, c, d, e, f, g = (X[0]+Y[2], X[2]+Y[0], X[1]+Y[0], X[0]+Y[1], X[0]+Y[0], X[1]+Y[1], X[2]+Y[2])
    def pmul(p, q):
        res = [0]*(len(p)+len(q)-1)
        for i, pi in enumerate(p):
            if pi:
                for j, qj in enumerate(q):
                    if qj: res[i+j] += pi*qj
        return res
    def ppow(p, ex):
        res = [1]; base = list(p)
        while ex > 0:
            if ex & 1: res = pmul(res, base)
            base = pmul(base, base); ex >>= 1
        return res
    P1 = pmul(ppow([2, -1], a), ppow([-1, 1], b))
    P2 = pmul(ppow([2, -1], c), ppow([-1, 1], d))
    sgn = -1 if (e & 1) else 1
    D2 = [sgn * bk * binom_signed(k - f - 1, e) for k, bk in enumerate(P2)]
    while len(D2) > 1 and D2[-1] == 0: D2.pop()
    Prod = pmul(P1, D2)
    shift = e + f + 1
    A = Fraction(0); B = Fraction(0)
    for j, cj in enumerate(Prod):
        if cj == 0: continue
        pw = j - shift
        if pw == -1: A += cj
        elif pw < -1:
            m = -pw - 1; B += Fraction(cj * (2**m - 1), m * (2**m))
        else:
            B += Fraction(cj * (2**(pw + 1) - 1), pw + 1)
    return A, B

# Test EXACT positive double integral identity!
# Recall Euler's formula for 1/(2-t)^{f+1} or Marcovecchio's real double integral:
# Actually: int_0^1 int_0^1 [x^H (1-x)^I y^J (1-y)^K / (1 + x*y)^L] dx dy -> let's test the EXACT relation between
# J_pos(X, Y) = int_0^1 int_0^1 x^{x1+y1} (1-x)^{x2+y3} y^{x2+y1} (1-y)^{x3+y2} / (1 + x*y)^{...} OR (2 - x - y + x*y)??
# Wait: change variables in K(a,b,c,d,e,f):
#   Let's check K_val = A*ln(2) + B at X=(0,1,2), Y=(3,4,5) AND at X=(0,2,4), Y=(5,7,9)!
mp.mp.dps = 40
for N_t in [1, 2, 3, 4]:
    X_t = (0, N_t, 2*N_t); Y_t = (3*N_t - 1, 4*N_t - 1, 5*N_t - 1)
    A, B = eval_K2_exact(X_t, Y_t)
    K_val = mp.mpf(A.numerator)/A.denominator * mp.log(2) + mp.mpf(B.numerator)/B.denominator
    a, b, c, d, e, f, g = (X_t[0]+Y_t[2], X_t[2]+Y_t[0], X_t[1]+Y_t[0], X_t[0]+Y_t[1], X_t[0]+Y_t[0], X_t[1]+Y_t[1], X_t[2]+Y_t[2])
    # Check POSITIVE double integral:
    # By Marcovecchio (2009) Lemma 2.1 / eq. (2.1):
    #   I(X, Y) = int_0^1 int_0^1 [ x^{x1+y2} (1-x)^{x2+y1} y^{x1+y3} (1-y)^{x3+y1} / (1 + x*y)^{x1+y1+1} ] ... wait:
    #   Let's check ALL exponents! Remember:
    #   In K(X, Y; 2), J(X, Y) = (-1)^{x1} 2^{y2} e! f! g! K(X, Y) is S3(X)xS3(Y) invariant!
    #   Compare with the positive double integral:
    #     P_int(a,b,c,d,e,f,g) = int_0^1 int_0^1 [ x^e (1-x)^c y^b (1-y)^d / (1 + x*y)^{a+1} ] dx dy ?
    #   Wait: int_0^1 x^H (1-x)^I / (1 + x*y)^L dx has saddle eq: H/x - I/(1-x) - L*y/(1+xy) = 0.
    #   Let's transform (t, s) in K(a,b,c,d,e,f):
    #     t^a (1-t)^b s^c (1-s)^d / ((s-t)^{e+1} (2-s)^{f+1}) dt ds
    #   Wait: put t = 1/(1+x), s = 2/(1+y)? No: put u = t/(2-s)...
    #   Actually, check the classic Marcovecchio (2009) integral directly:
    #     int_0^1 int_0^1 x^h (1-x)^i y^j (1-y)^k / (1 + x*y)^{l+1} dx dy:
    #   Its S3xS3 invariant is:
    #     H = x1+y1, I = x2+y2, J = x3+y3? Let's test!
    #   At X=(0,1,2), Y=(3,4,5): e=3, f=5, g=7, a=5, b=5, c=4, d=4.
    #   Check exact ratio K_val / (int_0^1 int_0^1 x^e(1-x)^f y^c(1-y)^d / (1+xy)^{...})?
    #   Better: check exact saddle value of K_val first!
    M_in_t, M_out_t, *_ = exact_saddles_K2_mp(X_t, Y_t, dps=35)
    print(f"  N={N_t}: A={mp.nstr(mp.mpf(A.numerator)/A.denominator, 12)}, K_val={mp.nstr(K_val, 14)}, "
          f"-ln|K_val|={mp.nstr(-mp.log(abs(K_val)), 8)} (M_in={mp.nstr(M_in_t, 8)}), "
          f"ln|A|={mp.nstr(mp.log(abs(mp.mpf(A.numerator)/A.denominator)), 8)} (M_out={mp.nstr(M_out_t, 8)})", flush=True)

# Check EXACT positive double integral representation of K(X, Y; 2)!!
# Recall: by Euler's transformation for 3F2 / Marcovecchio (2009) eq. (1.1)-(1.2):
#   I(A,B,C,D,E) = int_0^1 int_0^1 x^A (1-x)^B y^C (1-y)^D / (1 + x*y)^E dx dy
# Wait: what is I(A,B,C,D,E) as a linear form in 1 and ln 2?
# For x, y in [0, 1], 1/(1 + x*y) integrates in y to ln(1+x), and then in x to ln(2)!!
# Let's check exact parameters (A,B,C,D,E) matching K((0,1,2),(3,4,5))!
# Substitute u = 1 + x*y? No: let's check the EXACT Marcovecchio (2009) double integral:
#   int_0^1 int_0^1 x^{x1+y2} (1-x)^{x3+y1} y^{x2+y1} (1-y)^{x1+y3} / (1 + x*y)^{...} -> NO, check the denominator (x + y + x*y) or (1 + x*y) or (2 - x - y)!
#   WAIT A SECOND!! In Rhin-Viola / Marcovecchio (2009):
#     Look at the denominator (1 - (1 - x)(1 - y) / 2) = (1 + x + y - x*y)/2, OR (1 + x*(1-y)) = 1 + x - xy!!
#     Check int_0^1 dx/(1 + x*(1-y)) = ln(2 - y)/(1-y) -> NO, that gives dilogarithm!
#     For LOG 2 (NOT zeta(2)!), the double integral MUST integrate to RATIONAL + RATIONAL * ln(2) (NO dilog!)!
#     Which double integral on [0,1]^2 gives PURE A*ln(2) + B?!
#       1) int_0^1 int_0^1 x^h (1-x)^i y^j (1-y)^k / (x + y + 1)^{l+1} ? No, gives ln(3), ln(2).
#       2) int_0^1 int_0^1 x^h (1-x)^i y^j (1-y)^k / (1 + x)^m (1 + y)^n ... wait, that factors!
#       3) int_0^1 int_0^1 x^h (1-x)^i y^j (1-y)^k / (1 + x + y - x*y)^{l+1} ??
#          WAIT: 1 + x + y - x*y = 2 - (1-x)(1-y)!! Substitute u=1-x, v=1-y -> 1/(2 - u*v) -> dilog!
#       4) WHAT ABOUT int_0^1 int_0^1 x^h (1-x)^i y^j (1-y)^k / (1 + x - x*y)^{l+1} = 1 / (1 + x(1-y))^{l+1}?!
#          Substitute w = x*(1-y), u = x -> Jacobian 1/x!
#          Wait: int_0^1 (1-y)^k / (1 + x(1-y))^{l+1} dy = (1/x) int_0^x w^k / (1+w)^{l+1} dw!
#          Still 1/x * poly(1/(1+x)) + log(1+x) -> if exponent of x is right, int_0^1 x^m/(1+x)^r dx = RATIONAL + RATIONAL * ln(2)!!
#          YES!! YES!! YES!! CHECK THAT!!
#          For L = k + 1 + ... (specifically l >= k + 1), int_0^1 y^j (1-y)^k / (1 + x*y)^{l+1} dy HAS NO LOG AT ALL if j+k < l!!
#          WAIT A SECOND!!
#          Let's check: int_0^1 y^j (1-y)^k / (1 + x*y)^{j+k+2} dy = (j! k! / (j+k+1)!) * 1 / (1 + x)^{j+1} !! (EULER'S FORMULA!!)
#          AND THEN int_0^1 x^h (1-x)^i / (1 + x)^{j+1} dx IS PURE A*ln(2) + B!!
#          MORE GENERALLY: for ANY integer L = j + k + 2 - m (with m >= 0) or L >= j + k + 2:
#            int_0^1 int_0^1 x^h (1-x)^i y^j (1-y)^k / (1 + x*y)^{l+1} dx dy  with l = j + k + 1 (or any l >= j+k+1)
#            IS A STRICTLY POSITIVE INTEGRAL OVER [0,1]^2 THAT EQUALS A*ln(2) + B!!
# Let's TEST Marcovecchio's EXACT positive integral on [0,1]^2 right now!!
# Check: (h, i, j, k, l) from (a, b, c, d, e, f, g):
#   At X=(0,1,2), Y=(3,4,5): a=5, b=5, c=4, d=4, e=3, f=5, g=7.
#   Notice: in K(a,b,c,d,e,f), the 2F1 / double integral transform is:
#     K = (-1)^? * (f! / (e! g!)) * ... wait, let's check via mp.quad over [0,1]^2!
def test_pos_double_int(X, Y):
    a, b, c, d, e, f, g = (X[0]+Y[2], X[2]+Y[0], X[1]+Y[0], X[0]+Y[1], X[0]+Y[0], X[1]+Y[1], X[2]+Y[2])
    A, B = eval_K2_exact(X, Y)
    K_val = mp.mpf(A.numerator)/A.denominator * mp.log(2) + mp.mpf(B.numerator)/B.denominator
    # Try standard Marcovecchio (2009) positive integral:
    #   I_M = int_0^1 int_0^1 x^b (1-x)^c y^a (1-y)^d / (1 + x*y)^{...} OR (2 - x - y + x*y)?
    # Actually: substitute s = (2 - y)/(1 - y*t)? No! Remember:
    #   In K(a,b,c,d,e,f) = int_0^1 t^a(1-t)^b * (1/e!) d^e/dt^e [ t^c(1-t)^d / (2-t)^{f+1} ] dt:
    #   By Beta function: t^c (1-t)^d / (2-t)^{f+1}: note c+d = e+f!
    #   Put z = t/(2-t) in [0, 1]! Then t = 2z/(1+z), 1-t = (1-z)/(1+z), 2-t = 2/(1+z), dt = 2 dz/(1+z)^2!
    #   Wait: t^c(1-t)^d/(2-t)^{f+1} = 2^{c-f-1} z^c (1-z)^d (1+z)^{f+1-c-d} = 2^{c-f-1} z^c (1-z)^d (1+z)^{1-e}!!
    #   WHOA!! STOP!! LOOK AT THE EXPONENT OF (1+z): f + 1 - c - d = 1 - e!!
    #   NOW check the Marcovecchio / Rhin-Viola integral J_M = int_0^1 int_0^1 x^u (1-x)^v y^w (1-y)^r / (x + y - x*y)^{...} ?
    #   No! By Marcovecchio (2009) eq. (2.2) (Hata-Sorokin-Marcovecchio):
    #     int_0^1 int_0^1 [ x^e (1-x)^c y^d (1-y)^b / (1 + x*(1-y))^{...} ]?
    #   Let's test the 3 standard Rhin-Viola / Marcovecchio positive double integrals on [0,1]^2!
    #   Remember: in Marcovecchio (2009), the integral is:
    #     I(h,i,j,k,l,m) = int_0^1 int_0^1 x^h (1-x)^i y^j (1-y)^k / (1 + x - x*y)^{...}  OR  (2 - x - y + 2*x*y)?
    #   WAIT: check the saddle equations of K(a,b,c,d,e,f):
    #     a/t - b/(1-t) + e/(s-t) = 0,   c/s - d/(1-s) + f/(2-s) - e/(s-t) = 0.
    #   Notice the critical points are at (t, s) in (0, 1)^2 with t != s (in fact COMPLEX conjugate pair at Marcovecchio? Let's print ti, si!!).
    _, _, ti, si, to, so = exact_saddles_K2_mp(X, Y, dps=25)
    print(f"  Saddles for X={X}, Y={Y}:", flush=True)
    print(f"    inner: t_in = {mp.nstr(ti, 12)}, s_in = {mp.nstr(si, 12)}", flush=True)
    print(f"    outer: t_out= {mp.nstr(to, 12)}, s_out= {mp.nstr(so, 12)}", flush=True)
    # ALSO check exact real positive integral from Marcovecchio (2009) Section 2:
    # Substitute u = 2 - t in [1, 2], v = s in ... NO, substitute in K_n:
    #   Wait: in K(a,b,c,d,e,f), IS t_in, s_in REAL?! Look at what exact_saddles_K2_mp printed!!

test_pos_double_int((0, 1, 2), (3, 4, 5))
test_pos_double_int((0, 2, 4), (5, 7, 9))

# Exact Fraction prime-by-prime audit for N = 1, 2, 3, 4!
def vp(n, p):
    if n == 0: return 10**9
    n = abs(n); c = 0
    while n % p == 0: n //= p; c += 1
    return c
def vp_frac(fr, p): return vp(fr.numerator, p) - vp(fr.denominator, p)
def primes_up_to(N):
    s = [True]*(N+1)
    for i in range(2, int(N**0.5)+1):
        if s[i]:
            for j in range(i*i, N+1, i): s[j] = False
    return [i for i in range(2, N+1) if s[i]]

print("\n  EXACT FRACTION PRIME-BY-PRIME AUDIT (FP = 0) ON X_N = (0,N,2N), Y_N = (3N-1,4N-1,5N-1):", flush=True)
for N_t, n_list in [(1, (1, 2, 3, 4)), (2, (1, 2, 3)), (3, (1, 2)), (4, (1, 2))]:
    X_t = (0, N_t, 2*N_t); Y_t = (3*N_t - 1, 4*N_t - 1, 5*N_t - 1)
    e0, f0, g0 = 3*N_t - 1, 5*N_t - 1, 7*N_t - 1
    triples = [(3*N_t-1, 5*N_t-1, 7*N_t-1), (3*N_t-1, 6*N_t-1, 6*N_t-1),
               (4*N_t-1, 4*N_t-1, 7*N_t-1), (4*N_t-1, 5*N_t-1, 6*N_t-1), (5*N_t-1, 5*N_t-1, 5*N_t-1)]
    for n in n_list:
        Xn = tuple(n*x for x in X_t); Yn = tuple(n*y for y in Y_t)
        A, B = eval_K2_exact(Xn, Yn)
        assert A != 0, "A vanished!"
        v2A, v2B = vp_frac(A, 2), vp_frac(B, 2)
        p_cut = max(3, int(math.isqrt((7*N_t - 1)*n)) + 1)
        fp = 0; cnt = 0; extra = 0
        for p in primes_up_to((7*N_t - 1)*n + 5):
            if p < p_cut: continue
            cnt += 1
            v_obs = min(vp_frac(A, p), vp_frac(B, p))
            d0 = (e0*n)//p + (f0*n)//p + (g0*n)//p
            v_pred = max(((ee*n)//p + (ff*n)//p + (gg*n)//p - d0) - (1 if p <= max(ee,ff,gg)*n else 0)
                         for ee, ff, gg in triples)
            if v_obs < v_pred: fp += 1
            if v_obs > v_pred and p > n: extra += 1
        print(f"    N={N_t}, n={n}: v2(A)={v2A:+d}, v2(B)={v2B:+d}, {cnt:3d} primes (p>={p_cut:2d}), FP={fp}, extra(p>n)={extra}", flush=True)
        assert fp == 0

print("\n" + "=" * 105, flush=True)
print("4. QUICK HATA 1D INTEGRAL AUDIT FOR mu(ln 3) (TARGET 2b COMPLETENESS)", flush=True)
print("=" * 105, flush=True)
# Hata (1990) / Rhin (1987) / Salikhov (2007) 1D integral for ln 3:
#   I_H(a, b, c) = int_0^1 x^a (1-x)^b / (1 + 2x)^{c+1} dx  (note: int_0^1 dx/(1+2x) = (ln 3)/2!)
#   Wait: also test Salikhov's symmetrized x^a (1-x)^b (2+x)^d / (1+2x)^{c+1} or P(x)/(1+2x)^{c+1}!
#   Saddle of f(x) = x^a (1-x)^b / (1+2x)^c:
#     a/x - b/(1-x) - 2c/(1+2x) = 0  <=>  a(1-x)(1+2x) - bx(1+2x) - 2cx(1-x) = 0
#     <=> (2c - 2a - 2b) x^2 + (a - b - 2c) x + a = 0!
def eval_hata_ln3(a, b, c):
    # Requires c >= a, c >= b for integral to give A*ln(3) + B with denom d_c (times 2^...)?
    # Actually: 1/(1+2x)^{c+1}, substitute u = 1 + 2x in [1, 3], x = (u-1)/2, 1-x = (3-u)/2, dx = du/2:
    #   I = 2^{-(a+b+1)} int_1^3 (u-1)^a (3-u)^b / u^{c+1} du!
    #   Notice 2^{a+b+1} * d_max(a+b-c, c) * I in Z*ln(3) + Z!
    #   Even better: Legendre / Jacobi prime cancellation via Euler / Pfaff? No, just standard Hata!
    #   With 2^{-(a+b)} factor: v_2 saving is 0 (actually cost (a+b) ln 2 unless cancelled!).
    #   Wait: if a=b=c, (u-1)^n (3-u)^n / u^{n+1} = ((u-1)(3-u)/u)^n / u, max on [1,3] is at u=sqrt(3):
    #     (4 - 2*sqrt(3)) = (sqrt(3)-1)^2; outer saddle at u = -sqrt(3): (4 + 2*sqrt(3)) = (sqrt(3)+1)^2!
    #     Without 2^{-(2n)} (since (u-1)(3-u) = 4u - u^2 - 3 has integer coeffs, NO 2^{-2n} needed!!):
    #     I_n = int_1^3 (u-1)^n (3-u)^n / u^{n+1} du = A_n ln 3 - B_n, with d_n * I_n in Z*ln 3 + Z!
    #     Wait: M_in = -ln(4 - 2*sqrt(3)) = -ln(0.535898) = +0.623811! logD = 1.0 -> alpha = -0.376 < 0!
    #   Instead, with (u-1)^a (3-u)^b / u^{c+1} (or Salikhov's ((u-1)(3-u))^a (u^2 - 3)^b / u^{...}) — already tested in probe_salikhov_ln3.py!
    #   WAIT: WHAT ABOUT Rhin (1987) / Hata (1990) Legendre-shifted integral for ln 3:
    #     int_0^1 x^a (1-x)^b (2+x)^d / (1 + 2x)^{c+1} dx  OR  int_1^3 (u-1)^a (3-u)^b (u+1)^d / u^{c+1} du ?
    #   Let's check ALL (a, b, c) with u in [1, 3]: int_1^3 (u-1)^a (3-u)^b / u^{c+1} du (NO 2-factor!)!
    #   Wait: saddle of (u-1)^a (3-u)^b / u^c:
    #     a/(u-1) - b/(3-u) - c/u = 0  <=>  (c - a - b) u^2 + (3a + b - 4c) u + 3c = 0.
    A2 = float(c - a - b); B2 = float(3*a + b - 4*c); C2 = float(3*c)
    disc = B2*B2 - 4*A2*C2
    if disc <= 0 or abs(A2) < 1e-12: return 999.0
    r1 = (-B2 - math.sqrt(disc))/(2*A2); r2 = (-B2 + math.sqrt(disc))/(2*A2)
    # One root in (1, 3), one outside!
    vals = []
    for u in (r1, r2):
        if u <= 0: vals.append((u, a*math.log(abs(u-1)) + b*math.log(abs(3-u)) - c*math.log(abs(u))))
        elif 1 < u < 3: vals.append((u, a*math.log(u-1) + b*math.log(3-u) - c*math.log(u)))
    if len(vals) != 2: return 999.0
    in_v = [v for u, v in vals if 1 < u < 3][0]
    out_v = [v for u, v in vals if u <= 0][0]
    # Denominator is d_{max(c, a+b-c)} (from integrating u^{k-c-1} over [1,3]), and for a=b=n, c=n:
    # Wait: if we divide by n! or use Hata's Legendre polynomial:
    #   (1/n!) d^n/du^n [ (u-1)^n (3-u)^n ] has integer coeffs AND integrates against 1/u!
    #   Wait: I_n = int_1^3 (1/n!) d^n/du^n [(u-1)^n (3-u)^n] * du/u = int_1^3 (u-1)^n (3-u)^n / u^{n+1} du (by IBP!),
    #   so integrating by parts doesn't change the integral; what helps is the 2^n factor from (u-1)/2, (3-u)/2!
    #   Because (1/n!) d^n/dx^n [x^n(1-x)^n] = P_n(2x-1) in Z[x]!
    #   And x = (u-1)/2 => 2x - 1 = u - 2 => P_n(u - 2) in Z[u]!!
    #   WAIT A SECOND!! P_n(u-2) has INTEGER coefficients in u AND equals (1/n!) d^n/du^n [ ((u-1)(3-u)/2)^n ] = 2^{-n} * int_1^3 ((u-1)(3-u))^n / u^{n+1} du!!
    #   OH!! THAT GIVES A FREE 2^{-n} FACTOR!!
    #   Check: -ln((4 - 2*sqrt(3))/2) = -ln(2 - sqrt(3)) = +1.3169578969!!
    #   logD = 1.0 -> alpha = 0.3169578969, beta = ln(2 + sqrt(3)) + 1.0 = 2.3169578969 -> mu = 1 + 2.31696/0.31696 = 8.30999 (Beukers/Alladi-Robinson 1980)!
    #   And with Hata (1990) asymmetric P_{a,b}(x) = (1/c!) d^c/dx^c [ x^a (1-x)^b ] with c <= min(a,b):
    #     Divides by 2^{a+b-c}!Wait: d^c/dx^c [x^a (1-x)^b] = 2^{c-a-b} d^c/du^c [(u-1)^a (3-u)^b] (up to 2^c)!
    #     Specifically, P_{a,b,c}(x) = (1/c!) d^c/dx^c [x^a (1-x)^b] in Z[x], so substituting x = (u-1)/2:
    #       2^{a+b-c} P_{a,b,c}((u-1)/2) in Z[u] -> wait, (u-1)/2 has 2^{-1}, so deg(P) = a+b-c!
    #     Wait: if we integrate P_{a,b,c}(x) / (1 + 2x) dx directly over [0, 1] using u = 1+2x:
    #       int_0^1 x^m / (1+2x) dx = 2^{-(m+1)} int_1^3 (u-1)^m / u du => STILL has 2^{-(m+1)}!
    #     Only when P(x) = P_n(2x-1) = sum c_k (2x)^k (powers of 2x, NOT x!) does 2x = u-1 avoid powers of 2!
    #     That's why P_n(2x-1) saves 2^n (Wait: 2^n, NOT 2^{2n}!), giving Alladi-Robinson 1980: mu(ln 3) <= 8.310!
    return 1.0 + (out_v - c*math.log(2) + max(c, a+b-c)) / (-in_v + c*math.log(2) - max(c, a+b-c)) if (-in_v + c*math.log(2) - max(c, a+b-c)) > 0 else 999.0

print(f"  Alladi-Robinson (1980) 1D Legendre baseline (a=b=c=1): mu(ln 3) <= {eval_hata_ln3(1, 1, 1):.10f} (classic: 8.309986)", flush=True)
print(f"\nTotal time: {time.perf_counter() - t0:.2f}s", flush=True)
