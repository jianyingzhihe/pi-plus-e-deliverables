"""Identify the period coefficient at selected higher-conductor CM points."""
from fractions import Fraction
from math import gcd, isqrt
from flint import arb, ctx, fmpq, fmpq_poly as Poly, fmpz_poly
from order_bounds import forms, singular_moduli
from quadratic_periods import modular_polynomial, quadratic_identity


def inverse(value, modulus):
    g, s, _ = value.xgcd(modulus)
    assert g == 1
    return s % modulus


def period_ratio(p, x, y, modulus):
    terms = modular_polynomial(p)
    def derivative(dx,dy):
        return sum(c*(i if dx else 1)*(j if dy else 1)
                   * (x**(i-dx)*y**(j-dy) % modulus)
                   for (i,j),c in terms.items() if i >= dx and j >= dy) % modulus
    assert derivative(0,0).is_zero()
    return -x*derivative(1,0)*inverse(y*derivative(0,1)%modulus,modulus) % modulus


def quadratic_parent(x, modulus, parent_disc):
    """Find the unique degree-two neighbour whose j satisfies the parent polynomial."""
    parent = Poly(fmpz_poly.hilbert_class_poly(parent_disc))
    assert parent.degree() == 2
    variable = Poly([0,1])
    coefficients = [Poly(), Poly()]
    for (i,j),c in modular_polynomial(2).items():
        r = variable**j % parent
        for k in range(2):
            coefficients[k] += c*(x**i % modulus)*r[k]
    numerator, denominator = (v % modulus for v in coefficients)
    y = -numerator*inverse(denominator,modulus) % modulus
    assert ((y*y+parent[1]*y+parent[0]) % modulus).is_zero()
    return y


def evaluate(poly, ball):
    value = arb(0)
    for c in reversed(poly.coeffs()):
        value = value*ball+arb(c)
    return value


def transport(disc):
    ctx.prec = 1536
    # Check each upper-triangular change of variable as an equality of CM
    # points, including translations. The square-root coefficients refer
    # to the same fundamental discriminant on both sides.
    parent, fundamental, maps = {
        -64: (-16,-4,[(2,0,1),(1,-1,2)]),
        -72: (-8,-8,[(3,0,1)]),
        -99: (-11,-11,[(3,1,1)]),
        -288: (-72,-8,[(2,0,1),(1,-1,2)]),
        -352: (-88,-88,[(2,0,1),(1,-1,2)]),
    }[disc]
    def point(order, index):
        f = isqrt(order//fundamental)
        assert order == fundamental*f*f
        a,b,_ = list(forms(order))[index]
        return Fraction(-b,2*a), Fraction(f,2*a)
    re0, im0 = point(parent,0)
    for i,(a,b,c) in enumerate(maps):
        assert a*c in (2,3) and gcd(a,gcd(b,c)) == 1
        assert point(disc,i) == ((a*re0+b)/c, a*im0/c)
    modulus = Poly(fmpz_poly.hilbert_class_poly(disc))
    roots = list(singular_moduli(disc))
    x = Poly([0,1])
    if disc in (-72,-99):
        fundamental = -8 if disc == -72 else -11
        y = Poly([8000 if disc == -72 else -32768])
        period = Poly([fmpq(20 if disc == -72 else 16,7)])
        assert period[0]**6*abs(y[0]-1728)**3 == (16*abs(fundamental))**3*y[0]**2
        value = period_ratio(3,x,y,modulus)*period % modulus
        selected = [0]
    elif disc == -64:
        value = fmpq(88,63)*period_ratio(2,x,Poly([66**3]),modulus) % modulus
        selected = [0,1]
    elif disc in (-288,-352):
        parent_disc = -72 if disc == -288 else -88
        y = quadratic_parent(x,modulus,parent_disc)
        if disc == -288:
            period = fmpq(20,7)*period_ratio(3,y,Poly([8000]),modulus)
        else:
            t = quadratic_identity(-88,-1)
            period = t[0]+t[1]*y
        value = period_ratio(2,x,y,modulus)*period % modulus
        selected = [0,1]
        parent_roots = list(singular_moduli(parent_disc))
        for index in selected:
            parent_image = evaluate(y,roots[index])
            assert parent_image.overlaps(parent_roots[0])
            assert not parent_image.overlaps(parent_roots[1])
    else:
        raise ValueError(disc)
    for index in selected:
        assert evaluate(value,roots[index]) > 0
    return value


if __name__ == "__main__":
    for disc in (-64,-72,-99,-288,-352):
        print(disc, transport(disc))
