"""Certificate for the second prediction with a normalized regressor.

All numerical operations in the certificate are integer or rational.
The two scalar multipliers are computed on each leaf, then substituted
back into every nonnegativity test. Indices and zones start at zero.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from exact_poly import (bisect, cone, coordinates, cut, degree4, dot, integral,
                        linear, powers, region, variables)

P, K, U, V, ONE = coordinates(4)
ZERO = 0*ONE
L = ONE+K+P
ORIENTATIONS = ((1, 1), (-1, 1), (-1, -1))
FAMILIES = ("capped", "large", "full", "wide")


def branches(name, sign, zone, index):
    """Each output contains a base cell, the two response intervals,
    the two caps for the loss term and the lower endpoint of q.
    """
    sigma, e = sign
    a = e*(U+sigma*V)
    h, limit = (a, ZERO) if sigma == 1 else (U, V) if e == 1 else (V, U)
    limits = (ZERO, ZERO) if zone == 0 else (limit, ZERO) if index == 0 else (ZERO, limit)
    planes = (K-U, P-V, a, ONE-a)
    caps = [L, L]
    caps[index] = L-2*h
    floors = [ZERO, ZERO]
    if name == "large":
        floors = [2*P+2*ONE-caps[1], 2*P+2*ONE-caps[0]]
        rules = [((K-h, ONE+K-h-2*P), (1, 2))]
    else:
        planes += (ONE-2*P,)
        if name == "capped":
            planes += (K+P-ONE,)
            caps[1-index] = L-2*P
            for side in (h-P, P-h):
                cell = region(4, planes+(side,))
                if cell:
                    top = list(caps)
                    if side == P-h:
                        top[index] = L-2*P
                    yield cell, tuple(zip(floors, top)), limits, (0, 1)
            return
        rules = [((), (1, 1))]
        if name == "wide" and sigma == 1 and zone == 0:
            w = K-P
            rules = [((4*w-3*ONE, ONE-4*P), (1, 1)),
                     ((3*ONE-4*w, 2*w-ONE, 2*ONE-5*P), (8, 7)),
                     ((ONE-2*w, 4*w-ONE, 3*ONE-8*P), (4, 3)),
                     ((ONE-4*w, 5*ONE-16*P), (8, 5))]
    for extra, lower in rules:
        cell = region(4, planes+extra)
        if cell:
            yield cell, tuple(zip(floors, caps)), limits, lower


def coefficients(point, zone, response, loss_cap):
    """Return 2p N, 2k mu, 2 times the loss parameter, in point units."""
    p, k, _, _, one = point
    c = one+k+p-response
    highest = min(2*one, 2*(p+k), c)
    other = min(2*k, c)
    noise = min(2*p, c)
    loss = max(0, min(2*loss_cap, k+p-one+response))
    return ((noise, other, loss), (noise, highest-noise, loss),
            (highest-other, other, loss))[zone]


def pieces(cell, zone, interval, limit):
    """Consider each possible adjacent pair of breakpoints, including
    interval endpoints. Every other breakpoint must lie outside the pair.
    """
    floor, cap = interval
    cuts = ((L-2*K, L-2*P), (L-2*P, ONE-K-P, L-2*ONE),
            (L-2*K, ONE-K-P, L-2*ONE))[zone]
    if limit != ZERO:
        cuts += (2*ONE-L, 2*ONE-L+2*limit)
    tests = list(dict.fromkeys((floor, cap)+cuts))

    def descriptors(part, lo, hi):
        # Select the affine formulas at an interior point. At every
        # vertex of the parameter cell and each endpoint, check against
        # the min/max definitions, including ties.
        middle = lo+hi
        z = tuple(map(sum, zip(*part[1])))
        c = 2*L-middle
        def le(f, g):
            return dot(g-f, z) >= 0
        def smaller(a, b, da, db):
            return a if le(da, db) else b
        def values(x):
            t = L-x
            h = smaller(2*ONE, 2*(P+K), ONE, P+K)
            h = smaller(h, t, 2*h, c)
            n = smaller(2*P, t, 4*P, c)
            m = smaller(2*K, t, 4*K, c)
            if zone == 1:
                m = h-n
            elif zone == 2:
                n = h-m
            d = 2*(K+P-ONE)+middle
            r = ZERO if le(d, ZERO) else smaller(2*limit, K+P-ONE+x, 4*limit, d)
            for w in part[1]:
                assert tuple(dot(f, w) for f in (n, m, r)) == coefficients(
                    w, zone, dot(x, w), dot(limit, w))
            return x, n, m, r
        return tuple(map(values, (lo, hi)))

    def outside(part, lo, hi, rest):
        if not part:
            return
        if not rest:
            yield part, descriptors(part, lo, hi)
            return
        yield from outside(cut(part, lo-rest[0]), lo, hi, rest[1:])
        yield from outside(cut(part, rest[0]-hi), lo, hi, rest[1:])

    for lo in tests:
        if lo == cap:
            continue
        part = cut(cell, lo-floor)
        for hi in tests:
            if hi == floor or hi == lo:
                continue
            box = cut(cut(part, cap-hi), hi-lo)
            yield from outside(box, lo, hi, [h for h in tests if h not in (lo, hi)])


def roots(name, sign, zone, index):
    for cell, bounds, limits, q_min in branches(name, sign, zone, index):
        wx, wy = (hi-lo for lo, hi in bounds)
        total = sum(integral(t, wx, wy) for t in cone(*cell, 4))
        assert total > 0
        tally = 0
        for half in (K+P-ONE, ONE-K-P) if zone else (ZERO,):
            start = cut(cell, half)
            if not start:
                continue
            for part, x in pieces(start, zone, bounds[0], limits[0]):
                for sub, y in pieces(part, zone, bounds[1], limits[1]):
                    for t in cone(*sub, 4):
                        tally += integral(t, x[1][0]-x[0][0], y[1][0]-y[0][0])
                        yield t, x, y, q_min
        assert tally == total


def allowed_signs(sign, zone):
    sigma, e = sign
    if zone == 0 and sigma < 0:
        return 0, -1
    if zone == 1 and sigma > 0:
        return 0, 1
    if e != (-1 if zone == 2 else 1):
        return 0, e
    return 0, 1, -1



def forms(name, sign, zone, index, alternative, coords, x, y, first):
    """Polarize only in x. The coefficients of N, mu and the loss use
    the first argument. All remaining x factors use the second argument.
    The result is affine in q, s and |s| before the choice of sign.
    """
    p, k, u, v, t = coords
    _, nx, mx, rx = first
    y, ny, my, ry = y
    sigma, e = sign
    eps = -1 if zone == 2 else 1
    tau = -1 if zone == 0 else 1
    a = e*(u+sigma*v)
    ka = k*a if index == 0 else u*t
    m = 2 if name == "wide" else 1
    r = rx if index == 0 else ry
    dx, dy = (r, 0*t) if alternative else (0*t, r)
    # The first and second entries in each pair multiply 1 and s.
    a0, a1 = -e*tau*sigma*eps*v*y*t, e*tau*k*p
    b0, b1 = -tau*sigma*v*x*t, tau*p*t
    h0, h1 = (a0, a1) if index == 0 else (b0, b1)
    # 2kp times the weighted radii, the support loss, and the target.
    r0 = (k*a*nx+u*t*ny)*x+mx*a0+my*b0
    r1 = mx*a1+my*b1
    d0 = 2*ka*(v-dx)*x+2*(u-dy)*h0
    d1 = 2*(u-dy)*h1
    c0 = 4*k*p*t*t
    c1 = 2*p*(2*k*t-k*a-u*t)
    aim = m*(c0-r0)+d0, m*c1, d1-m*r1, 2*(2*m-1)*ka*p
    # The transfer vanishes at every true evaluation.
    transfer = 2*p*(e*k*a*x-eps*u*y*t), -2*k*p*p
    additional = []
    if name == "large":
        gap = 2*(t+p)-x-y
        big0, big1 = 2*p*t, 2*p-x-y
        additional.append((gap*t*t*t, 0*c1, 0*c1))
        for factor in (t*t, k*p):
            additional.append((big0*factor, big1*factor, 0*c1))
    if name == "wide" and not (sigma == 1 and zone == 0):
        n, mu = (nx, mx) if index == 0 else (ny, my)
        # 2kp b times (2 - R_i), using p b eta in the radius.
        low = 4*p*u*t-(u*n-tau*sigma*v*mu)*x
        slope = tau*p*mu
        additional.append((p*low+8*p*u*t*t, -4*u*t*t, -p*slope))
        additional.append((low*t+8*p*u*t*t, 0*c1, -t*slope))
    return aim+transfer+tuple(z for arr in additional for z in arr)


def generate(name, sign, zone, index, alternative, simplex, xx, yy, q_min):
    coords = variables(simplex)
    p, *_, t = coords
    headers = ((q_min[0]*p, q_min[1]), (t, 2))
    X = [tuple(linear(simplex, a) for a in item) for item in xx]
    for row in yy:
        y = tuple(linear(simplex, a) for a in row)
        def f(i, j):
            return forms(name, sign, zone, index, alternative, coords, X[j][0], y, X[i])
        cross = tuple(a+b for a, b in zip(f(0, 1), f(1, 0)))
        for base, dq, ds, dr, transfer, step, *extra in (f(0, 0), f(1, 1), cross):
            for ss in allowed_signs(sign, zone):
                slope = dq+ss*ds+abs(ss)*dr
                for q, denom in headers:
                    values = [denom*base+q*slope, denom*transfer+ss*q*step]
                    for i in range(0, len(extra), 3):
                        values.append(denom*extra[i]+q*(extra[i+1]+ss*extra[i+2]))
                    yield values



def multipliers(data, column):
    """Seek unrestricted d and nonnegative z with f+d g+z h >= 0.

    At each candidate z=N/D select the controlling lower and upper bounds
    on d. A conflicting pair either excludes all larger z or requires a
    strict increase of z to a new intersection. Do the same for g=0.
    """
    num, den = 0, 1
    while True:
        lower = upper = bad = None
        for key, row in data:
            f, g, h = row[0], row[1], row[column] if column else 0
            value = den*f+num*h
            if g > 0:
                if lower is None or value*lower[1] < lower[3]*g:
                    lower = f, g, h, value, key
            elif g < 0:
                if upper is None or value*upper[1] > upper[3]*g:
                    upper = f, g, h, value, key
            elif value < 0:
                if h <= 0:
                    return None, (key,)
                bad = f, h
            if not column and lower and upper and upper[0]*lower[1] < lower[0]*upper[1]:
                return None, (lower[4], upper[4])
        if bad:
            num, den = -bad[0], bad[1]
            continue
        if lower and upper:
            c = upper[0]*lower[1]-lower[0]*upper[1]
            b = upper[2]*lower[1]-lower[2]*upper[1]
            if c*den+b*num < 0:
                if b <= 0:
                    return None, (lower[4], upper[4])
                num, den = -c, b
                continue
        active = lower or upper or (0, 1, 0, 0)
        d = Fraction(-active[3], active[1]*den)
        return (d, Fraction(num, den)), ()


def certify(evaluations):
    rows = []
    for values in evaluations:
        masks = set().union(*values)
        assert masks <= degree4(5)
        rows.extend((k, tuple(f.get(k, 0) for f in values)) for k in sorted(masks))
    assert rows
    for column in (0, *range(2, len(rows[0][1]))):
        pair, info = multipliers(rows, column)
        if not column:
            conflict = info
        if pair:
            d, z = pair
            assert z >= 0
            a, b, c = (d.denominator*z.denominator, d.numerator*z.denominator,
                       d.denominator*z.numerator)
            assert all(a*row[0]+b*row[1]+c*row[column] >= 0 for _, row in rows)
            return column, ()
    return None, conflict


def selected_edge(conflict):
    """Take the two most different exponent positions if possible."""
    exps = [powers(k, 5) for k in conflict]
    if len(exps) == 2 and exps[0] != exps[1]:
        dif = [a-b for a, b in zip(*exps)]
        return dif.index(max(dif)), dif.index(min(dif))
    pos = [j for j, x in enumerate(exps[0]) if x]
    return tuple(pos[:2]) if len(pos) > 1 else None


def check_family(name, depth=8, diagnostic=False):
    stats = Counter()
    for sign, zone, index in product(ORIENTATIONS, range(3), range(2)):
        args = name, sign, zone, index
        partial = Counter()
        for t, xx, yy, q_min in roots(*args):
            stats["roots"] += 1
            stack = [(t, 0)]
            while stack:
                sub, level = stack.pop()
                for alt in range(1+int(zone == 2 and sign[0] < 0)):
                    col, info = certify(generate(*args, alt, sub, xx, yy, q_min))
                    if col is not None:
                        break
                if col is not None:
                    stats["leaves"] += 1
                    stats["depth"] = max(stats["depth"], level)
                    stats["aux"] += int(col != 0)
                    partial[level, col] += 1
                    continue
                if level == depth:
                    raise ArithmeticError((args, xx, yy, sub, info))
                use_edge = name == "capped"
                pair = selected_edge(info) if use_edge else None
                stack.extend((child, level+1) for child in bisect(sub, pair))
        assert partial
        if diagnostic:
            print(*args, dict(partial), flush=True)
    assert stats["leaves"] >= stats["roots"] > 0
    return tuple(stats[x] for x in ("roots", "leaves", "depth", "aux"))


def verify():
    for name in FAMILIES:
        print("Section bounds", name, check_family(name), flush=True)


if __name__ == "__main__":
    verify()

