"""Independent rational probes of the formulas used in the polynomial proofs.

Support comparisons use direct vertex enumeration. Interpolation checks
include points away from the equation used by the free multiplier.
These probes test the implementation, not the underlying inequalities.
"""
from fractions import Fraction as Q
from itertools import product
from math import prod
from random import Random

from rational import vertices
from exact_poly import dot, powers
import sections
import scalars


def radius_data(p, k, x, y, zone, loss_cap):
    total = 1+p+k
    def row(response, lim):
        c = (total-response)/2
        n = min(1, c/p)
        mu = min(1, c/k)
        if zone == 1:
            mu = max(0, min(1, (1-p)/k, (c-p)/k))
        if zone == 2:
            n = max(0, min(1, (1-k)/p, (c-k)/p))
        loss = max(0, min(lim, total-c-1))
        return n, mu, loss
    return row(x, loss_cap[0]), row(y, loss_cap[1])


def geometry(gen):
    """Generate a pair and compare the two true support losses with D."""
    total = 0
    for sign, zone, index in product(sections.ORIENTATIONS, range(3), range(2)):
        sigma, e = sign
        eps = -1 if zone == 2 else 1
        for j in range(64):
            p = Q(gen.randrange(1, 101), 100)
            k = Q(gen.randrange(1, 101), 100)
            b = Q(gen.randrange(101), 100)
            g = Q(gen.randrange(101), 100)
            if j % 8 == 0:
                b = 1
            if j % 5 == 0:
                g = 1
            u, v = k*b, p*g
            if sigma == -1 and e*(u-v) < 0:
                if e == 1:
                    v = u
                else:
                    u = v
            if sigma == 1 and u+v > 1:
                v = 1-u
            b, g, a = u/k, v/p, e*(u+sigma*v)
            h = max(a, u, v)
            cap = 1+p+k
            x = (cap-2*h*(index == 0))*Q(gen.randrange(101), 100)
            y = (cap-2*h*(index == 1))*Q(gen.randrange(101), 100)
            if j % 4 == 0:
                x, y = cap-2*h*(index == 0), cap-2*h*(index == 1)
            if zone == 0:
                x = min(x, y/k)
            if zone == 1:
                y = min(y, k*x)
            eta = abs(k*x-eps*y)/p
            z, vec = (1/p, k/p), (x/p, eps*y/p)
            limit = [0, 0]
            if sigma < 0 and zone:
                limit[index] = min(u, v)
            coeff = radius_data(p, k, x, y, zone, limit)
            for i in (0, 1):
                n, mu, loss = coeff[i]
                c = vec[i]
                endpoints = [dot(f, vec) for f in vertices(
                    2, (1, 1), slabs=[(z, c-1, c+1)])]
                radius = (max(endpoints)-min(endpoints))/2
                assert radius == n*x+mu*eta
                if i == index:
                    centers = [dot(f, vec) for f in vertices(
                        2, (1-a, 1-b), slabs=[(z, c-1+g, c+1-g)])]
                    shrink = min(max(endpoints)-max(centers), min(centers)-min(endpoints))
                    assert shrink >= g*x+(b-2*loss/k)*eta
                    if zone == 2:
                        assert shrink >= (g-2*loss/p)*x+b*eta
            total += 1
    return total


def evaluate_form(poly, at, table):
    for idx in poly:
        if idx not in table:
            table[idx] = prod(v**j for v, j in zip(at, powers(idx, 5)))
    return sum(table[i]*c for i, c in poly.items())


def interpolate(args, root, alt, gen):
    """Compare the complete polarized expansion at a rational test point."""
    name, sign, zone, index = args
    t, xx, yy, low = root
    sigma, e = sign
    eps = -1 if zone == 2 else 1
    tau = -1 if zone == 0 else 1
    m = 2 if name == "wide" else 1
    at = [gen.randrange(1, 8) for _ in t]
    den = sum(c*w[-1] for c, w in zip(at, t))
    p, k, u, v, one = z = tuple(Q(dot(at, w), den) for w in zip(*t))
    a, b, g = e*(u+sigma*v), u/k, v/p
    assert one == 1
    l, r, w, h = [Q(gen.randrange(1, 11), 11) for _ in range(4)]
    def point(pair, c):
        return (1-c)*dot(pair[0][0], z)+c*dot(pair[1][0], z)
    x, y = point(xx, l), point(yy, r)
    q = w/2+(1-w)*p*Q(*low)
    signs = sections.allowed_signs(sign, zone)
    s = h*q*signs[-1]
    weights = product((1-r, r), ((1-l)**2, l*l, l*(1-l)),
                      (1-h, h) if len(signs) == 2 else (1-h, 0, h),
                      ((1-w)/low[1], w/2))
    basis = sections.generate(*args, alt, *root)
    accum = None
    cache = {}
    for factors, row in zip(weights, basis, strict=True):
        scale = prod(factors)/den**4
        if not scale:
            continue
        if accum is None:
            accum = [0]*len(row)
        for i, poly in enumerate(row):
            accum[i] += scale*evaluate_form(poly, at, cache)
    gap = e*a*x-eps*b*y-p*s
    eta = tau*(k*x-eps*y)/p
    da, db = e*tau*k*gap/p, tau*gap/p
    alpha = (a, b)[index]
    limb = [0, 0]
    if sigma < 0 and zone:
        limb[index] = min(u, v)
    co = radius_data(p, k, x, y, zone, limb)
    radii = [n*x+mu*eta for n, mu, _ in co]
    loss = co[index][2]
    gx, beta = (g-2*loss/p, b) if alt else (g, b-2*loss/k)
    shrink = gx*x+beta*eta
    target = 2+(2-a-b)*q
    f = m*(target-a*radii[0]-b*radii[1])+alpha*(shrink+(2*m-1)*abs(s))
    f += m*(co[0][1]*da+co[1][1]*db)-beta*(da, db)[index]
    expected = [2*k*p*f, 2*k*p*gap]
    if name == "large":
        big = 2*p-q*(x+y-2*p)
        expected.extend((2+2*p-x-y, big, k*p*big))
    if name == "wide" and not (sigma == 1 and zone == 0):
        rb = b*radii[index]-co[index][1]*db
        expected.extend((2*k*p*p*(b*(2+4/p-2*q/(p*p))-rb), 2*k*p*(6*b-rb)))
    assert accum == expected, (args, alt, accum, expected)


def expansions(gen):
    total = 0
    for args in product(sections.FAMILIES, sections.ORIENTATIONS, range(3), range(2)):
        _, sign, zone, _ = args
        roots = list(sections.roots(*args))
        for alt in range(1+int(zone == 2 and sign[0] < 0)):
            for root in gen.sample(roots, min(len(roots), 4)):
                interpolate(args, root, alt, gen)
                total += 1
    return total



def scalar_probes(gen):
    count = 0
    for case in scalars.PIVOT:
        for sig, kind, ks, vertices3 in scalars.endpoints(case):
            weights = [gen.randrange(1, 83) for _ in vertices3]
            point = tuple(Q(dot(weights, col), dot(weights, [w[-1] for w in vertices3]))
                          for col in zip(*vertices3))
            a, b, u, one = point
            r = sig*u
            assert a*b*u > 0 and one == 1
            if kind in ("zero", "one"):
                den, p = b, int(kind == "one")
                k = (p*r-a)/b
            else:
                den, k = u, {"left": -1, "center": 0, "right": 1}[kind]
                p = (a+b*k)/r
            assert 0 <= p <= 1 and -1 <= k <= 1
            for signs in product((-1, 1), repeat=6):
                value = scalars.pivot_form(case, sig, kind, ks, point, signs)
                h, m, e, f, w, y = signs
                if case[0] == "1":
                    h, m, w = h*(1-a), m*(1-b), w*(1-u)
                    c = 2-b
                else:
                    e, f, y = e*(1-a), f*(1-b), y*(1-u)
                    c = 2-a
                if case == "2-S":
                    h = h if h == 1 else b-a
                    m = min(m, 0) if ks == 1 else max(m, 0)
                    w = min(w, 0)
                L = (h*f-m*e)*r+(a*f-b*e)*w+(b*h-a*m)*y
                theta = h+m*k+p*w
                ps = a*theta+b*(e+f*k+p*y)
                slope = h+f-theta-c
                delta = {"1+L": ps/2, "1-L": 0, "2+L": ps, "2+S": ps,
                         "2-L": b*(1-u)*(1+theta)/2,
                         "2-S": -(1-b)*ps if ks > 0 else 0}[case]
                rhs = (2+(L if case[1] == "+" else -L)-(slope+delta)/2)
                assert rhs >= 0 and 4*den*rhs == value
                count += 1
    for group in ("short", "long"):
        for args in scalars.positive_cases(group):
            _, j, e, s, test = args
            for _ in range(8):
                z = [Q(gen.randrange(1, 206), 207) for _ in range(4)]
                x, b, H, R = z
                F = H*R
                m = s*(1-b)
                if group == "short":
                    den, A = 2, (x+j)/2
                    star = (2*A-1)*b
                else:
                    den = (1+b if test == 3 else 1)
                    A = ((x if j == 0 else 1+b*x)/den if test == 3 else x)
                    star = A*(1+b)-1
                a = A*b
                h, f = 1-b+(b-a)*H, 1-(b-a)*F
                P = e-A*(2-b-h)
                D = 2-b-f-A*m
                B = b*e+a*(h-f)-a*A*m
                r = [-1, 0, a, star][test]
                cap = min(2*(b-a), b-r) if group == "short" else (0 if test == 0 else b-r)
                gap = 2-(H-F)*B*cap-(P*m-D*f)*r-b*abs(P)*(1-abs(r))-b*D
                assert gap >= 0 and den**3*gap == scalars.positive_form(*args, z)
                count += 1
    return count


def verify():
    gen = Random(64)
    print("Independent checks of section expansions", expansions(gen))
    print("Section support comparisons by vertex enumeration", geometry(gen))
    print("Scalar formula comparisons", scalar_probes(gen))


if __name__ == "__main__":
    verify()

