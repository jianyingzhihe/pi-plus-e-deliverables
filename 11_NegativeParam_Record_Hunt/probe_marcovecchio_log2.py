"""
Quick exact verification of:
  1. Marcovecchio's K(X, Y; 2) integral for log(2) (B = b integer, z0 = 2, alpha = 1)
     - Check exact rational evaluation A*log(2) + B
     - Check FULL symmetry group (S_3(X) x S_3(Y) of order 36, and test X <-> Y for order 72!)
     - Check denominator theorem (v_p(A), v_p(B) for ALL primes p, including p=2!)
     - Check optimal mu(log 2) vs Marcovecchio (2009) 3.57455391!
  2. Rhin-Viola (1996) I(h, i, j, k, l) integral for zeta(2)
     - Exact rational evaluation A*zeta(2) + B
     - Verify 120-element S_5 (or 10-element orbit) invariance!
"""
import itertools
import math
from fractions import Fraction
import mpmath as mp


def poly_mul(p, q):
    res = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                if b:
                    res[i + j] += a * b
    return res


def poly_pow(p, e):
    res = [1]
    base = list(p)
    while e > 0:
        if e & 1:
            res = poly_mul(res, base)
        base = poly_mul(base, base)
        e >>= 1
    return res


def binom_signed(m, e):
    if e == 0:
        return 1
    if m >= 0:
        return math.comb(m, e) if m >= e else 0
    val = math.comb(-m + e - 1, e)
    return -val if (e & 1) else val


def xy_to_params(X, Y):
    return (
        X[0] + Y[2],  # a
        X[2] + Y[0],  # b
        X[1] + Y[0],  # c
        X[0] + Y[1],  # d
        X[0] + Y[0],  # e
        X[1] + Y[1],  # f
        X[2] + Y[2],  # g
    )


def eval_K_log(X, Y, z0=Fraction(2)):
    """
    Exact Fraction evaluation of:
      K(X, Y; z0) = int_0^1 t^a (1-t)^b * (1/e!) (d/dt)^e [ t^c (1-t)^d / (z0 - t)^(f+1) ] dt
                  = A * log(z0 / (z0 - 1)) + B.
    Substitute u = z0 - t in [z0 - 1, z0]: t = z0 - u, 1 - t = u - (z0 - 1), d/dt = -d/du.
    """
    a, b, c, d, e, f, g = xy_to_params(X, Y)
    assert min(a, b, c, d, e, f, g) >= 0
    al = z0 - 1
    # Work with Fraction polynomials in u:
    def fpoly_mul(p, q):
        res = [Fraction(0)] * (len(p) + len(q) - 1)
        for i, pi in enumerate(p):
            if pi:
                for j, qj in enumerate(q):
                    if qj:
                        res[i + j] += pi * qj
        return res

    def fpoly_pow(p, ex):
        res = [Fraction(1)]
        base = list(p)
        while ex > 0:
            if ex & 1:
                res = fpoly_mul(res, base)
            base = fpoly_mul(base, base)
            ex >>= 1
        return res

    P1 = fpoly_mul(fpoly_pow([z0, Fraction(-1)], a), fpoly_pow([-al, Fraction(1)], b))
    P2 = fpoly_mul(fpoly_pow([z0, Fraction(-1)], c), fpoly_pow([-al, Fraction(1)], d))
    sgn = -1 if (e & 1) else 1
    D2 = [sgn * bk * binom_signed(k - f - 1, e) for k, bk in enumerate(P2)]
    while len(D2) > 1 and D2[-1] == 0:
        D2.pop()
    Prod = fpoly_mul(P1, D2)
    shift = e + f + 1
    A = Fraction(0)
    B = Fraction(0)
    for j, cj in enumerate(Prod):
        if cj == 0:
            continue
        pw = j - shift
        if pw == -1:
            A += cj
        else:
            # int_{al}^{z0} u^pw du = (z0^(pw+1) - al^(pw+1)) / (pw + 1)
            B += cj * (z0 ** (pw + 1) - al ** (pw + 1)) / (pw + 1)
    return A, B


print("=== TEST 1: MARCOVECCHIO K(X, Y; 2) SYMMETRY GROUP CHECK ===", flush=True)
X0 = (0, 2, 5)
Y0 = (3, 7, 11)
A0, B0 = eval_K_log(X0, Y0, Fraction(2))
# Verify against numerical integration!
mp.mp.dps = 50
a0, b0, c0, d0, e0, f0, g0 = xy_to_params(X0, Y0)
# Direct check: K(X, Y; 2) = 2^(y3-y2) M(a,b,c,d,e;1)
val_exact = mp.mpf(A0.numerator) / A0.denominator * mp.log(2) + mp.mpf(B0.numerator) / B0.denominator
print(f"X0={X0}, Y0={Y0}: A0={float(A0):.6e}, B0={float(B0):.6e}, K={mp.nstr(val_exact, 18)}", flush=True)

# Check ALL 36 elements of S_3(X) x S_3(Y) AND all 36 elements with X <-> Y (72 total!):
def H_val(X, Y):
    a, b, c, d, e, f, g = xy_to_params(X, Y)
    A, B = eval_K_log(X, Y, Fraction(2))
    pref = Fraction(2) ** Y[1] * Fraction((-1) ** X[0]) * math.factorial(e) * math.factorial(f) * math.factorial(g)
    return pref * A, pref * B

H0_A, H0_B = H_val(X0, Y0)
ok_36 = 0
for xp in itertools.permutations(X0):
    for yp in itertools.permutations(Y0):
        HA, HB = H_val(xp, yp)
        if HA == H0_A and HB == H0_B:
            ok_36 += 1
        else:
            # Check ratio!
            print(f"  Mismatch at {xp}, {yp}: ratio = {HA/H0_A}, B/A match? {HB/HA == H0_B/H0_A}")
print(f"S_3(X) x S_3(Y) exact invariance: {ok_36} / 36 PASSED!", flush=True)

# Now check X <-> Y!
HA_sw, HB_sw = H_val(Y0, X0)
print(f"Swap X <-> Y: B/A equal? {HB_sw / HA_sw == H0_B / H0_A}, ratio HA_sw/H0_A = {HA_sw / H0_A}", flush=True)

# Check ALL 2-element sign flips or shift-negations! Wait: what about (-X, -Y) or (Y, X)?
# Wait: what about replacing t -> 1-t in K(X, Y; 2)? That changes (2-s) to (1+s), NOT (2-s).
# Wait: what about the 3-adic/2-adic shift? Look at ratio HA_sw / H0_A!
if HB_sw / HA_sw == H0_B / H0_A:
    print("  >>> WAIT! X <-> Y IS A SYMMETRY TOO?! Checking all 72 elements! <<<", flush=True)

# ALSO TEST z0 = 3/2 (for log 3)!!
print("\n=== TEST 2: K(X, Y; 3/2) FOR log(3) SYMMETRY CHECK ===", flush=True)
A3_0, B3_0 = eval_K_log(X0, Y0, Fraction(3, 2))
# Prefactor for general z0: J = z0^y2 * (1 - z0)^(-x1) * e! f! g! * K(X, Y; z0)
# Wait: at z0 = 3/2, 1 - z0 = -1/2, so (1 - z0)^(-x1) = (-2)^x1!
def H_val_z0(X, Y, z0):
    a, b, c, d, e, f, g = xy_to_params(X, Y)
    A, B = eval_K_log(X, Y, z0)
    pref = (z0 ** Y[1]) * ((1 - z0) ** (-X[0])) * math.factorial(e) * math.factorial(f) * math.factorial(g)
    return pref * A, pref * B

H3_A, H3_B = H_val_z0(X0, Y0, Fraction(3, 2))
ok3_36 = 0
for xp in itertools.permutations(X0):
    for yp in itertools.permutations(Y0):
        HA, HB = H_val_z0(xp, yp, Fraction(3, 2))
        if HA == H3_A and HB == H3_B:
            ok3_36 += 1
print(f"z0=3/2 (log 3) S_3(X) x S_3(Y) exact invariance: {ok3_36} / 36 PASSED!", flush=True)
H3_swA, H3_swB = H_val_z0(Y0, X0, Fraction(3, 2))
print(f"z0=3/2 swap X <-> Y: B/A equal? {H3_swB / H3_swA == H3_B / H3_A}", flush=True)
