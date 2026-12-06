"""Certified transfer constants. Run with python-flint 0.9.0.

The selected embeddings are inputs. This verifies the analytic rate arithmetic
at exact singular moduli. Matching a period coefficient requires a separate proof.
"""
from math import gcd, isqrt

from flint import acb, arb, ctx, fmpz_poly

ctx.prec = 448


def forms(disc):
    for a in range(1, isqrt(abs(disc) // 3) + 1):
        for b in range(-a + 1, a + 1):
            c, rem = divmod(b*b - disc, 4*a)
            if rem or a > c or (a == c and b < 0) or gcd(a, gcd(b, c)) != 1:
                continue
            yield a, b, c


def singular_moduli(disc):
    polynomial = fmpz_poly.hilbert_class_poly(disc)
    roots = polynomial.complex_roots()
    seen = set()
    for a, b, _ in forms(disc):
        tau = acb(-b, arb(-disc).sqrt()) / (2*a)
        value = tau.modular_j()
        matches = [i for i, (r, _) in enumerate(roots) if r.overlaps(value)]
        assert len(matches) == 1 and matches[0] not in seen
        seen.add(matches[0])
        root, multiplicity = roots[matches[0]]
        assert multiplicity == 1 and root.imag.is_zero()
        yield root.real
    assert len(seen) == polynomial.degree()


def rates(j):
    correction = 12 - arb.pi()*arb(3).sqrt() - 4*arb(2).log() - 3*arb(3).log()
    x = 1728/j
    if x > 1:
        return correction + arb(432).log(), None
    assert x < 1
    t = (1 + (1-x).sqrt())/2
    small = abs(x)/(4*t)
    base = correction + abs(j).log()
    return base + 2*t.log(), base + 2*small.log()


def transfer(disc, selected):
    data = [rates(j) for j in singular_moduli(disc)]
    assert all(data[i][1] is not None for i in selected)
    gap = -sum(r if i in selected else a for i, (a, r) in enumerate(data))
    assert gap > 0
    exponents = [len(data)*(data[i][0]-data[i][1])/gap for i in selected]
    largest = max(exponents, key=lambda z: float(z.mid()))
    assert all(other is largest or largest > other for other in exponents)
    return largest


# Form order is (a,b,c) in increasing lexicographic order.
CASES = [
    (-3,-27,[0]), (-4,-64,[0,1]), (-7,-28,[0]), (-8,-72,[0]),
    (-8,-288,[0,1]), (-11,-99,[0]), (-19,-19,[0]), (-43,-43,[0]),
    (-67,-67,[0]), (-163,-163,[0]), (-15,-60,[0,1]), (-40,-40,[0,1]),
    (-51,-51,[0,1]), (-52,-52,[0,1]), (-88,-88,[0]), (-88,-352,[0,1]),
    (-115,-115,[0]), (-123,-123,[0,1]), (-148,-148,[0,1]),
    (-232,-232,[0,1]), (-235,-235,[0]), (-267,-267,[0,1]),
    (-427,-427,[0,1]), (-35,-315,[0,2,3]), (-120,-120,[0,1,3]),
    (-280,-280,[0,2,3]), (-312,-312,[0,1,2,3]), (-340,-340,[0,1,2,3]),
    (-520,-520,[0,2]), (-760,-760,[0,1]),
]


def upper_string(value):
    integer = int((value*10000).ceil().unique_fmpz())
    assert value < arb(integer)/10000
    return f"{integer//10000}.{integer%10000:04d}"


if __name__ == "__main__":
    print("target_D,order_D,transfer_exponent,upward_bound")
    for target, disc, selected in CASES:
        value = transfer(disc, selected)
        print(f"{target},{disc},{value.str(14)},{upper_string(value)}")
