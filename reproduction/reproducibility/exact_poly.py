"""Exact half-space cuts, simplices and homogeneous polynomials.

A rational point is a primitive integer vector with positive last
coordinate. A linear form uses its last entry for the constant term.
Only full-dimensional cells are needed. All simplices are closed.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import gcd, prod


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def primitive(x):
    divisor = gcd(*x)
    if divisor <= 1:
        return x
    return tuple(t//divisor for t in x)


def rank(rows):
    pivots = {}
    for v in rows:
        while any(v):
            i = next(j for j, a in enumerate(v) if a)
            if i not in pivots:
                pivots[i] = v
                break
            u = pivots[i]
            v = primitive(tuple(u[i]*a-v[i]*b for a, b in zip(v, u)))
    return len(pivots)


class Form(tuple):
    def __add__(self, other):
        return Form(a+b for a, b in zip(self, other, strict=True))

    def __neg__(self):
        return Form(-x for x in self)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, n):
        return Form(a*n for a in self)

    __rmul__ = __mul__


def coordinates(n):
    return tuple(Form(int(i == j) for i in range(n+1)) for j in range(n+1))


def cube(n):
    *a, one = coordinates(n)
    planes = tuple(a+[one-v for v in a])
    return planes, tuple(w+(1,) for w in product((0, 1), repeat=n))


def cut(cell, plane):
    """Intersect with plane >= 0 using every crossing edge."""
    if not cell:
        return None
    planes, vertices = cell
    values = {x: dot(x, plane) for x in vertices}
    if min(values.values()) >= 0:
        return cell
    if max(values.values()) <= 0:
        return None
    pos = [x for x in vertices if values[x] > 0]
    neg = [x for x in vertices if values[x] < 0]
    new = {x for x in vertices if values[x] >= 0}
    active = {x: set(f for f in planes if dot(x, f) == 0) for x in vertices}
    for x, y in product(pos, neg):
        common = active[x] & active[y]
        if len(common) >= len(plane)-2 and rank(common) == len(plane)-2:
            new.add(primitive(tuple(values[x]*b-values[y]*a for a, b in zip(x, y))))
    return planes+(plane,), tuple(sorted(new))


@lru_cache(None)
def region(n, planes):
    if not planes:
        return cube(n)
    return cut(region(n, planes[:-1]), planes[-1])


def cone(planes, vertices, dim):
    """Triangulate by coning from the first vertex to all opposite facets."""
    assert rank(vertices) == dim+1
    if len(vertices) == dim+1:
        yield vertices
        return
    facets = set()
    for f in planes:
        if dot(f, vertices[0]) == 0:
            continue
        face = tuple(v for v in vertices if dot(f, v) == 0)
        if len(face) >= dim and face not in facets and rank(face) == dim:
            facets.add(face)
            for sub in cone(planes, face, dim-1):
                yield (vertices[0],)+sub
    assert facets


@lru_cache(None)
def determinant(rows):
    if not rows:
        return 1
    return sum((-1)**i * a * determinant(tuple(v[:i]+v[i+1:] for v in rows[1:]))
               for i, a in enumerate(rows[0]) if a)


def volume(t):
    """Dimension factorial times simplex volume."""
    numerator = abs(determinant(t))
    assert numerator != 0
    return Fraction(numerator, prod(x[-1] for x in t))


def integral(t, f, g):
    """(dim+2)! times the integral of the product of affine forms f and g."""
    a = tuple(Fraction(dot(f, x), x[-1]) for x in t)
    b = tuple(Fraction(dot(g, x), x[-1]) for x in t)
    assert min(a) >= 0 and min(b) >= 0
    return volume(t)*(sum(a)*sum(b)+dot(a, b))


def midpoint(x, y):
    return primitive(tuple(u*y[-1]+v*x[-1] for u, v in zip(x, y)))


def bisect(t, pair=None):
    def squared_distance(ij):
        u, v = (t[i] for i in ij)
        return Fraction(sum((x*v[-1]-y*u[-1])**2 for x, y in zip(u, v)),
                        (u[-1]*v[-1])**2)
    i, j = pair or max(combinations(range(len(t)), 2), key=squared_distance)
    m = midpoint(t[i], t[j])
    return tuple(t[:h]+(m,)+t[h+1:] for h in (i, j))


# A monomial uses one base-16 digit per variable. There is no carry
# in a product of total degree at most four.
def powers(index, n):
    return tuple((index >> (4*i)) & 15 for i in range(n))


class Poly(dict):
    def __add__(self, other):
        z = Poly(self)
        for i, c in other.items():
            z[i] = z.get(i, 0)+c
        return z

    def __neg__(self):
        return Poly({i: -c for i, c in self.items()})

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        if isinstance(other, int):
            return Poly({i: c*other for i, c in self.items()})
        z = Poly()
        for i, a in self.items():
            if a:
                for j, b in other.items():
                    if b:
                        z[i+j] = z.get(i+j, 0)+a*b
        return z

    __rmul__ = __mul__


def linear(t, f):
    return Poly({16**j: dot(f, v) for j, v in enumerate(t) if dot(f, v)})


def variables(t):
    return tuple(Poly({16**j: x for j, x in enumerate(col) if x})
                 for col in zip(*t))


@lru_cache(None)
def degree4(n):
    return frozenset(sum(16**i for i in j) for j in product(range(n), repeat=4))

