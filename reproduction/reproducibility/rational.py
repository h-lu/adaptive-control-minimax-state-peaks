"""Small rational polyhedra by enumeration of active hyperplanes.

This is intentionally a reference implementation. Its complexity is
combinatorial in the dimension and in the number of cuts.
"""
from fractions import Fraction as Q
from itertools import combinations, product

from plane import dot


def axis(j, n):
    return tuple(Q(i == j) for i in range(n))


def echelon(n, equations):
    """Return independent reduced equations (pivot, row) or None if infeasible."""
    a = [list(map(Q, row)) + [Q(b)] for row, b in equations]
    assert all(len(row) == n + 1 for row in a)
    pivots = []
    for j in range(n):
        k = len(pivots)
        l = next((i for i in range(k, len(a)) if a[i][j]), None)
        if l is None:
            continue
        a[k], a[l] = a[l], a[k]
        a[k] = [q / a[k][j] for q in a[k]]
        for i, r in enumerate(a):
            if i != k and r[j]:
                a[i] = [x-r[j]*y for x, y in zip(r, a[k], strict=True)]
        pivots.append(j)
    if any(row[-1] for row in a[len(pivots):]):
        return None
    return list(zip(pivots, a[:len(pivots)], strict=True))


def unique(n, equations):
    a = echelon(n, equations)
    if a is not None and len(a) == n:
        return tuple(row[-1] for _, row in a)
    return None


def vertices(n, bounds, equalities=(), slabs=()):
    """Intersect |p_i|<=bounds[i], p x=b, and lo<=p x<=hi.

    Degeneracies, including point and segment posteriors, are allowed.
    """
    if len(bounds) != n or any(b < 0 for b in bounds):
        raise ValueError("Invalid bounds")
    eq = list(equalities)
    sides = list(slabs) + [(axis(i, n), -b, b) for i, b in enumerate(bounds)]
    eq.extend((x, a) for x, a, b in sides if a == b)
    sides = [(x, a, b) for x, a, b in sides if a != b]
    basic = echelon(n, eq)
    if basic is None:
        return []
    eq = [(tuple(row[:-1]), row[-1]) for _, row in basic]
    result = set()
    for active in combinations(sides, n-len(eq)):
        for ends in product((1, 2), repeat=len(active)):
            fixed = [(r[0], r[j]) for r, j in zip(active, ends, strict=True)]
            v = unique(n, eq + fixed)
            if v is not None and all(a <= dot(v, x) <= b for x, a, b in sides):
                result.add(v)
    return sorted(result)


def endpoints(points, x):
    if not points:
        raise ValueError("Empty polytope")
    return min(points, key=lambda v: dot(v, x)), max(points, key=lambda v: dot(v, x))
