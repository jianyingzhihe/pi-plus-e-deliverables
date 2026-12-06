"""Exact period-coefficient tests in real quadratic singular-modulus fields.

The Fourier expansion constructs the classical prime-degree modular polynomial.
The tests use a modular derivative and the Chowla--Selberg product formula.
"""
from fractions import Fraction
from functools import cache

from flint import acb, arb, ctx, fmpq, fmpq_poly, fmpz_poly
from order_bounds import forms, singular_moduli


@cache
def modular_polynomial(p):
    """Symmetric Phi_p(X,Y), using the distinct pole orders p*a+b."""
    assert p in (2, 3, 5, 7, 11, 13)
    n = p*(p+1)
    # q*j = E4^3 / product(1-q^k)^24, through q^n.
    e4 = [1] + [0]*n
    inv_delta = [1] + [0]*n
    for k in range(1,n+1):
        for m in range(k,n+1,k):
            e4[m] += 240*k**3
        for _ in range(24):
            for m in range(k,n+1):
                inv_delta[m] += inv_delta[m-k]
    j = (fmpz_poly(e4)**3*fmpz_poly(inv_delta)).truncate(n+1)
    j_p = fmpz_poly([j[i//p] if i%p == 0 else 0 for i in range(n+1)])
    powers = [j.pow_trunc(i,n+1) for i in range(p+2)]
    powers_p = [j_p.pow_trunc(i,n+1) for i in range(p+2)]

    def expansion(a,b):
        work = (powers_p[a]*powers[b]).truncate(p*a+b+1).left_shift(n-p*a-b)
        if a != b:
            work += (powers_p[b]*powers[a]).truncate(p*b+a+1).left_shift(n-p*b-a)
        return work

    rem = expansion(p+1,0)
    terms = {(p+1,0): 1, (0,p+1): 1}
    for a in range(p,-1,-1):
        for b in range(a,-1,-1):
            c = -rem[n-p*a-b]
            if c:
                terms[a,b] = terms[b,a] = c
                rem += c*expansion(a,b)
    assert rem.is_zero()
    return terms


def rational_guess(ball):
    return Fraction(ball.str(530,radius=False)).limit_denominator(10**160)


def to_flint(value):
    return fmpq(value.numerator,value.denominator)


def quadratic_identity(disc, second_sign):
    """Prove T(j_i) = sign_i * CS(disc) E4/(pi Im(tau_i) E6)."""
    ctx.prec = 2048
    order = list(forms(disc))
    roots = list(singular_moduli(disc))
    assert len(order) == len(roots) == 2
    p = order[1][0]
    assert order[0][0] == 1 and (order[1][1]-order[0][1]) % 2 == 0
    ys = []
    deltas = []
    for a,b,_ in order:
        assert b in (0,a) and -disc > (4 if b == 0 else 3)*a*a
        y = arb(-disc).sqrt()/(2*a)
        ys.append(y)
        deltas.append(abs(acb(-arb(b)/(2*a), y).modular_delta()))
    # On these two open boundary rays E4/E6 is positive (its first
    # zero or pole occurs at an endpoint). Delta = eta^24.
    cs_over_pi = 4*arb(-disc).sqrt() * (
        ys[0]*ys[1]*(deltas[0]*deltas[1]).root(6)).sqrt()
    periods = [cs_over_pi/y*(j*j/(abs(j-1728)**3*d)).root(6)
               for j,y,d in zip(roots,ys,deltas)]
    periods[1] *= second_sign
    slope = (periods[0]-periods[1])/(roots[0]-roots[1])
    # Guessing speeds up discovery. All accept/reject steps below are exact
    # apart from two certified real-root sign tests.
    t = fmpq_poly([to_flint(rational_guess(periods[0]-slope*roots[0])),
                   to_flint(rational_guess(slope))])
    h = fmpq_poly(fmpz_poly.hilbert_class_poly(disc))
    x = fmpq_poly([0,1])
    y = -h[1]-x
    s = (t[0] + t[1]*y) % h
    terms = modular_polynomial(p)
    def evaluate(dx,dy):
        total = fmpq_poly()
        for (i,j),c in terms.items():
            if i >= dx and j >= dy:
                total += c*(i if dx else 1)*(j if dy else 1)*(
                    x**(i-dx) * y**(j-dy) % h)
        return total % h
    px, py = evaluate(1,0), evaluate(0,1)
    assert evaluate(0,0).is_zero() and not px.is_zero() and not py.is_zero()
    assert ((second_sign*t*y*py + s*x*px) % h).is_zero()
    # (T1 T2)^6 = (16 |D|)^6 * |N(j)^2 / N(j-1728)^3|.
    norm_t = (s*t) % h
    assert norm_t.degree() == 0
    assert norm_t[0]**6 * abs(h(1728))**3 == (16*abs(disc))**6 * h[0]**2
    assert arb(t[0]) + arb(t[1])*roots[0] > 0
    assert second_sign*(arb(t[0]) + arb(t[1])*roots[1]) > 0
    return t


if __name__ == "__main__":
    for disc, sign in [(-40,1),(-51,1),(-88,-1),(-115,-1),(-235,-1),
                       (-427,1),(-52,1),(-123,1),(-148,1),(-232,1),(-267,1)]:
        print(disc, quadratic_identity(disc,sign), flush=True)
