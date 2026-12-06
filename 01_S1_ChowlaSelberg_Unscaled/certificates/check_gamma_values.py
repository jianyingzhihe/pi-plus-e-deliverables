"""Cross-check the exact period certificates against the defining gamma product."""
from flint import acb, arb, ctx, fmpq, fmpz
from conductor_periods import evaluate, transport
from order_bounds import forms, singular_moduli
from quadratic_periods import quadratic_identity


def character(d, n):
    value = 1
    while n % 2 == 0:
        if d % 2 == 0:
            return 0
        if d % 8 in (3, 5):
            value = -value
        n //= 2
    return value * int(fmpz(d).jacobi(n))


def gamma_product(d):
    h = len(list(forms(d)))
    w = 4 if d == -4 else 2
    product = arb(1)
    for r in range(1, -d):
        chi = character(d,r)
        if chi:
            product *= arb.gamma_fmpq(fmpq(r,-d))**chi
    return (product**w).root(2*h)


def check(d, disc, coeff, signs):
    ctx.prec = 768
    cs = gamma_product(d)
    for (a,b,_),j,sign in zip(forms(disc),singular_moduli(disc),signs,strict=True):
        if not sign:
            continue
        y = arb(-disc).sqrt()/(2*a)
        tau = acb(-arb(b)/(2*a),y)
        delta = abs(tau.modular_delta())
        z = (j**2/(abs(j-1728)**3*delta)).root(6)
        residual = cs*z/(arb.pi()*y) - sign*evaluate(coeff,j)
        assert residual.contains(0) and abs(residual) < arb(10)**-150
    print(f"{d:4d} {disc:4d}  checked {sum(bool(s) for s in signs)} evaluations")


if __name__ == "__main__":
    for d,sign in [(-40,1),(-51,1),(-88,-1),(-115,-1),(-235,-1),(-427,1),
                   (-52,1),(-123,1),(-148,1),(-232,1),(-267,1)]:
        check(d,d,quadratic_identity(d,sign),[1,sign])
    for d,disc,signs in [(-4,-64,[1,1]),(-8,-72,[1,0]),(-11,-99,[1,0]),
                         (-8,-288,[1,1,0,0]),(-88,-352,[1,1,0,0])]:
        check(d,disc,transport(disc),signs)
