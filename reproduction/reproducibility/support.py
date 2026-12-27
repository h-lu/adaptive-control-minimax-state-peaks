"""Outward-rounded operations for the planar switch. The mesh size is 1/S."""
S = 1_000_000
Q = (S//2, 3*S//4)
UNIT = (0, S)


def ceil(n, d):
    """Round a signed numerator upwards with a positive divisor."""
    return -((-n)//d)


def negative(a):
    return -a[1], -a[0]


def determinant(x, y, sx, v, w, sv):
    """Enclose the determinant at scale S**2."""
    p = (x[0]*w[0], x[1]*w[1])
    n = (y[0]*v[0], y[1]*v[1])
    if sv < 0:
        p = negative(p)
    if sx < 0:
        n = negative(n)
    return p[0]-n[1], p[1]-n[0]


def length_lower(a, b, v, w, sign):
    """Lower bound for |a*v-sign*b*w|, returned at scale S."""
    if sign < 0:
        return (a[0]*v[0]+b[0]*w[0])//S
    return max(0, a[0]*v[0]-b[1]*w[1], b[0]*w[0]-a[1]*v[1])//S


def narrow(v, a, w, b, sign, upper):
    """Tighten v given |a*v-sign*b*w| <= upper. All variables unsigned."""
    lo, hi = v
    if sign > 0:
        if a[1]:
            lo = max(lo, (w[0]*b[0]-S*upper)//a[1])
        if a[0]:
            hi = min(hi, ceil(S*upper+w[1]*b[1], a[0]))
    elif a[0]:
        hi = min(hi, ceil(S*upper-w[0]*b[0], a[0]))
    return lo, hi


def contract(v, w, a, b, sign, upper):
    # The four updates use the latest intervals. Return None if empty.
    v = narrow(v, a, w, b, sign, upper)
    if v[0] > v[1]:
        return None
    w = narrow(w, b, v, a, sign, upper)
    if w[0] > w[1]:
        return None
    a = narrow(a, v, b, w, sign, upper)
    if a[0] > a[1]:
        return None
    b = narrow(b, w, a, v, sign, upper)
    if b[0] > b[1]:
        return None
    return v, w, a, b


def support(x, y, z, t, det, m, a=S, b=S):
    """Upper bound for |f X| with coordinate caps a,b and |f Z|<=m."""
    best = ceil(a*x[1]+b*y[1], S)
    if z[0]:
        best = min(best, ceil(m*x[1]*S+b*det, S*z[0]))
    if t[0]:
        best = min(best, ceil(m*y[1]*S+a*det, S*t[0]))
    return best


def directed(axes, cross, lower, sign, initial, m, a=S, b=S):
    """Bound sign*f X from f V>=lower by eliminating with each axis.
    The first two numerators/denominators have scale S; the third has S**2.
    """
    best = initial
    for (num, den), cap, unit in zip(axes, (b, a, m), (S, S, 1), strict=True):
        if den[1] < 0:
            den, num = negative(den), negative(num)
        if den[0] <= 0:
            continue
        if sign > 0:
            num = negative(num)
        if num[0] < 0:
            continue
        n = cross*cap-lower*(num[0] if lower >= 0 else num[1])*unit
        best = min(best, ceil(n, unit*(den[0] if n >= 0 else den[1])))
    return best


def norm_floor(x, y, floor):
    if x[1] < floor:
        y = max(y[0], floor), y[1]
    if y[1] < floor:
        x = max(x[0], floor), x[1]
    return x, y


def along(coord, den, c, e, other, cross, size):
    """Bounds for ((c+e)*coord + other*cross)/den in real units.

    At den=0 the constraint is absent. If the interval of den contains
    zero, only use the numerator sign or a full box lower bound.
    """
    low = c[0]+e
    high = c[1]+e
    m = low*(coord[0] if low >= 0 else coord[1])*S+other*cross[0]
    if not den[0]:
        return (-size if m < 0 else 0), size
    n = high*(coord[1] if high >= 0 else coord[0])*S+other*cross[1]
    return (m//(S*(den[1] if m >= 0 else den[0])),
            ceil(n, S*(den[0] if n >= 0 else den[1])))


def measured(v, w, z, t, cross, sign, c, a=S, b=S, e=S):
    """Enclose the support on (v,sv*w) with |f Z-c|<=e.

    sign is sv*sz. Bounds a,b on components and e on the residual
    are fixed here. Only the upper endpoint is used if a,b,e are
    outer bounds for a smaller box or a narrower slab.
    """
    size = ceil(a*v[1]+b*w[1], S)
    x = along(v, z, c, e, b, cross, size)
    y = along(w, t, c if sign > 0 else negative(c), e, a, cross, size)
    return (max(-size, min((a*v[0]+b*w[0])//S, x[0], y[0])),
            min(size, x[1], y[1]))


def projection(a, b, z, t, sign, limit):
    p, n = (a[0]*z[0], a[1]*z[1]), (b[0]*t[0], b[1]*t[1])
    if sign > 0:
        lo, hi = max(0, p[0]-n[1], n[0]-p[1]), max(p[1]-n[0], n[1]-p[0])
    else:
        lo, hi = p[0]+n[0], p[1]+n[1]
    return lo//S, min(limit, ceil(hi, S))
