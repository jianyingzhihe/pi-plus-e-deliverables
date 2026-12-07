"""Outward-rounded bounds on the two contour integrals used for log(2)."""

from fractions import Fraction

from mpmath import iv


def interval(left, right=None):
    def endpoint(value):
        value = Fraction(value)
        return iv.mpf(value.numerator) / value.denominator

    return iv.mpf([endpoint(left).a, endpoint(left if right is None else right).b])


def modulus_squared(z):
    return z.real**2 + z.imag**2


def phase_arguments(t, s):
    return (t, 1 - t, s, 1 - s, s - t, 2 - s)


def upper_phase(t, s, weights):
    result = iv.mpf(0)
    for z, weight in zip(phase_arguments(t, s), weights):
        norm = modulus_squared(z)
        if weight > 0 and norm.b > 0:
            result += weight * iv.log(norm.b) / 2
        elif weight < 0 and norm.a > 0:
            result += weight * iv.log(norm.a) / 2
        else:
            return None
    return result


def derivatives(t, s, weights):
    directions = ((1, 0), (-1, 0), (0, 1), (0, -1), (-1, 1), (0, -1))
    gt = gs = htt = hts = hss = iv.mpc(0)
    for z, w, (dt, ds) in zip(phase_arguments(t, s), weights, directions):
        first = iv.mpc(w) / z
        second = -first / z
        gt += dt * first
        gs += ds * first
        htt += dt**2 * second
        hts += dt * ds * second
        hss += ds**2 * second
    return gt, gs, htt, hts, hss


def circle(radius):
    def path(x):
        theta = iv.pi * x
        radial = radius * iv.mpc(iv.cos(theta), iv.sin(theta))
        return 2 + radial, iv.mpc(0, iv.pi) * radial, -(iv.pi**2) * radial

    return path


def arc(x_star, y_star):
    product = x_star * (1 - x_star)
    slope = -(1 - 2*x_star) * y_star / product**2
    intercept = y_star / product - slope * x_star
    assert (intercept.a > 0 and (intercept + slope).a > 0) or (
        intercept.b < 0 and (intercept + slope).b < 0
    )

    def path(x):
        v = intercept + slope*x
        h = x*(1-x)
        return (iv.mpc(x, h*v), iv.mpc(1, (1-2*x)*v + h*slope),
                iv.mpc(0, -2*v + 2*(1-2*x)*slope))

    return path, intercept, slope


def corner_upper(t_path, s_path, t_coeffs, s_coeffs, weights, width, at_one):
    r = interval(width)
    x = interval(1 - width, 1) if at_one else interval(0, width)
    # Both coordinates vanish at the endpoint after translating by 0 or 1.
    # Imaginary parts have opposite signs, so |s-t| is bounded below by
    # 2 sqrt(t_slope*s_slope*x_local*y_local), even when the real parts coincide.
    remaining = x if at_one else 1 - x
    t_slope = remaining * abs(t_coeffs[0] + t_coeffs[1]*x)
    s_slope = remaining * abs(s_coeffs[0] + s_coeffs[1]*x)
    assert t_slope.a > 0 and s_slope.a > 0
    t_factor = iv.sqrt(1 + t_slope**2)
    s_factor = iv.sqrt(1 + s_slope**2)
    t, _, _ = t_path(x)
    s, _, _ = s_path(x)
    a, b, c, d, minus_e, minus_f = weights
    e = -minus_e
    a, b = (b, a) if at_one else (a, b)
    c, d = (d, c) if at_one else (c, d)
    assert (a - e/2).a > 0 and (c - e/2).a > 0
    other_t = abs(t if at_one else 1 - t)
    other_s = abs(s if at_one else 1 - s)
    return (a*iv.log(t_factor.b) + c*iv.log(s_factor.b) + (a+c-e)*iv.log(r)
            + b*iv.log(other_t.b) + d*iv.log(other_s.b)
            - e*iv.log(2*iv.sqrt(t_slope.a*s_slope.a))
            + minus_f*iv.log((2-x).a))


def certify_partition(t_path, s_path, weights, grid, saddle, target, corners=()):
    def evaluate(box):
        x0, x1, y0, y1 = box
        x, y = interval(x0, x1), interval(y0, y1)
        t, t1, t2 = t_path(x)
        s, s1, s2 = s_path(y)
        return x, y, t, t1, t2, s, s1, s2

    def contains(region, box):
        return (region[0] <= box[0] <= box[1] <= region[1]
                and region[2] <= box[2] <= box[3] <= region[3])

    edges_x = sorted(set(grid) | {saddle[0], saddle[1]} |
                     {x for c in corners for x in c[:2]})
    edges_y = sorted(set(grid) | {saddle[2], saddle[3]} |
                     {y for c in corners for y in c[2:]})
    stack = [(ax, bx, ay, by, 0) for ax, bx in zip(edges_x, edges_x[1:])
             for ay, by in zip(edges_y, edges_y[1:])]
    cover = hessians = 0
    while stack:
        *box, depth = stack.pop()
        if any(contains(corner, box) for corner in corners):
            continue
        x, y, t, t1, t2, s, s1, s2 = evaluate(box)
        regular = all(modulus_squared(z).a > 0 for z in phase_arguments(t, s))
        if contains(saddle, box):
            if regular:
                gt, gs, htt, hts, hss = derivatives(t, s, weights)
                a = (htt*t1**2 + gt*t2).real
                b = (hts*t1*s1).real
                d = (hss*s1**2 + gs*s2).real
                if a.b < 0 and (a*d - b**2).a > 0:
                    hessians += 1
                    continue
        else:
            direct = upper_phase(t, s, weights)
            if direct is not None and direct.b < target.a:
                cover += 1
                continue
            if regular:
                xc = interval((box[0]+box[1])/2)
                yc = interval((box[2]+box[3])/2)
                gt, gs, *_ = derivatives(t, s, weights)
                center = upper_phase(t_path(xc)[0], s_path(yc)[0], weights)
                centered = center + (gt*t1).real*(x-xc) + (gs*s1).real*(y-yc)
                if centered.b < target.a:
                    cover += 1
                    continue
        if depth >= 12:
            raise ArithmeticError(f"Unable to certify contour cell {box!r}")
        x0, x1, y0, y1 = box
        xm, ym = (x0+x1)/2, (y0+y1)/2
        stack.extend((ax, bx, ay, by, depth+1) for ax, bx in ((x0, xm), (xm, x1))
                     for ay, by in ((y0, ym), (ym, y1)))
    return cover, hessians


def certify_log2_contours(parameters, inner, outer, inner_exponent, outer_exponent):
    """Certify the global contour maxima and the local negative Hessians."""
    a, b, c, d, e, f = parameters
    scale = max(parameters)
    weights = [iv.mpf(n)/scale for n in (a, b, c, d, -e, -f)]
    outer_t, outer_s = (x-2 for x in outer)
    assert outer_t.a > outer_s.b and outer_s.a > 0
    assert min(a, b, c, d) > e
    circle_grid = [Fraction(i, 16) for i in range(-16, 17)]
    r = Fraction(1, 64)
    outer_counts = certify_partition(
        circle(outer_t), circle(outer_s), weights, circle_grid, (-r, r, -r, r),
        outer_exponent/scale,
    )

    tr, ti, sr, si = inner
    t_path, t_intercept, t_slope = arc(tr, ti)
    s_path, s_intercept, s_slope = arc(sr, si)
    width = Fraction(1, 32)
    left = (0, width, 0, width)
    right = (1-width, 1, 1-width, 1)
    target = -inner_exponent/scale
    for at_one in (False, True):
        bound = corner_upper(t_path, s_path, (t_intercept, t_slope), (s_intercept, s_slope),
                             weights, width, at_one)
        assert bound.b < target.a
    saddle = tuple(Fraction(x, 128) for x in (69, 72, 81, 84))
    assert tr.a > interval(saddle[0]).b and tr.b < interval(saddle[1]).a
    assert sr.a > interval(saddle[2]).b and sr.b < interval(saddle[3]).a
    inner_counts = certify_partition(
        t_path, s_path, weights, [Fraction(i, 32) for i in range(33)], saddle, target,
        (left, right),
    )
    return outer_counts, inner_counts
