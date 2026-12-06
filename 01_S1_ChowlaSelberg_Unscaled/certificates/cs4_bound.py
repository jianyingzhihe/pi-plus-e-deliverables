"""Enclose the exponent in the two-embedding estimate using rational arithmetic."""
from fractions import Fraction as F
from math import isqrt

SCALE = 1 << 144


def down(x):
    return F((x * SCALE).__floor__(), SCALE)


def up(x):
    return -down(-x)


class Interval:
    def __init__(self, lo, hi=None):
        self.lo = down(F(lo))
        self.hi = up(F(lo if hi is None else hi))
        assert self.lo <= self.hi

    def __add__(self, other):
        other = as_interval(other)
        return Interval(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-as_interval(other))

    def __rsub__(self, other):
        return as_interval(other) + (-self)

    def __mul__(self, other):
        other = as_interval(other)
        values = [a * b for a in (self.lo, self.hi) for b in (other.lo, other.hi)]
        return Interval(min(values), max(values))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = as_interval(other)
        assert other.lo * other.hi > 0
        return self * Interval(1 / other.hi, 1 / other.lo)

    def __rtruediv__(self, other):
        return as_interval(other) / self

    def sqrt(self):
        assert self.lo >= 0
        def floor_root(x):
            return isqrt((x * SCALE**2).__floor__())
        return Interval(F(floor_root(self.lo), SCALE), F(floor_root(self.hi) + 1, SCALE))

    def abs(self):
        if self.lo >= 0:
            return self
        if self.hi <= 0:
            return -self
        return Interval(0, max(-self.lo, self.hi))

    def log(self):
        return Interval(log_point(self.lo).lo, log_point(self.hi).hi)


def as_interval(x):
    return x if isinstance(x, Interval) else Interval(x)


def log_unit(x):
    """Use the positive atanh series for 1 <= x <= 2."""
    assert 1 <= x <= 2
    t = (x - 1) / (x + 1)
    partial = sum(2 * t**(2*k + 1) / (2*k + 1) for k in range(54))
    tail = 2 * t**109 / (109 * (1 - t*t))
    return Interval(partial, partial + tail)


LOG2 = log_unit(F(2))


def log_point(x):
    assert x > 0
    k = x.numerator.bit_length() - x.denominator.bit_length()
    y = x / F(2)**k
    if y < 1:
        k -= 1
        y *= 2
    return log_unit(y) + k * LOG2


def atan_inverse(m):
    """Consecutive alternating-series sums enclose atan(1/m)."""
    x = F(1, m)
    partial = sum((-1)**k * x**(2*k + 1) / (2*k + 1) for k in range(40))
    return Interval(partial, partial + x**81 / 81)


def rates(j):
    x = 1728 / j
    t = (1 + (1 - x).sqrt()) / 2
    tm = x / (4 * t)
    return j.abs().log() + 2*t.log(), j.abs().log() + 2*tm.abs().log()


def main():
    pi = 16 * atan_inverse(5) - 4 * atan_inverse(239)
    rem = 12 - pi * Interval(3).sqrt() - 4 * LOG2 - 3 * Interval(3).log()
    root = Interval(2).sqrt()
    a1, r1 = rates(41113158120 + 29071392966 * root)
    a2, r2 = rates(41113158120 - 29071392966 * root)
    a1, a2, e1, b2 = a1 + rem, a2 + rem, -(r1 + rem), r2 + rem
    gap = e1 - b2
    terms = [2 + 2*(a1+b2)/gap, 2 + 2*(a2-e1)/gap, 1 + (a1+a2)/gap]
    assert gap.lo > F("6.3986")
    assert F("11.91766864") < max(t.lo for t in terms)
    assert max(t.hi for t in terms) < F("11.91766866")
    print("6.3986 < E1-B2; 11.91766864 < exponent < 11.91766866 < 11.9177")


if __name__ == "__main__":
    main()
