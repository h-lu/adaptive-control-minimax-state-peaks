"""Exact small-dimensional implementations of Sections 5 to 7.

The enumeration in this file is for reproducibility, not speed. There is
no floating-point linear programming, stochastic plant, or noise oracle.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, factorial

from attacks import determinant
from plane import apply, dot, minus, norm, plus, scaled, sign
from rational import axis, endpoints, unique, vertices


def sum_vectors(n, vectors):
    result = (Q(0),)*n
    for v in vectors:
        result = plus(result, v)
    return result


def squared(x):
    return dot(x, x)


def active_points(n, planes):
    """Intersections of n independent hyperplanes with optional offset choices."""
    for active in combinations(planes, n):
        for offsets in product(*(choices for _, choices in active)):
            point = unique(n, [(row, c) for (row, _), c in
                               zip(active, offsets, strict=True)])
            if point is not None:
                yield point


def projection(n, d, slabs):
    """Project zero on a closed row polytope using its affine faces."""
    sides = [(axis(i, n), -d, d) for i in range(n)] + list(slabs)
    best = None
    for m in range(n+1):
        for active in combinations(sides, m):
            rows = [row for row, lo, hi in active]
            gram = [tuple(dot(row, v) for v in rows) for row in rows]
            for offsets in product(*({lo, hi} for row, lo, hi in active)):
                coeff = unique(m, list(zip(gram, offsets, strict=True)))
                if coeff is None:
                    continue
                point = sum_vectors(n, (scaled(c, r) for c, r in
                                        zip(coeff, rows, strict=True)))
                if best is not None and squared(point) >= squared(best):
                    continue
                if all(lo <= dot(point, row) <= hi for row, lo, hi in sides):
                    best = point
                    if not squared(point):
                        return best
    if best is None:
        raise ValueError("Empty row set")
    return best


def capped(x, observed, bounds, d):
    """Solve the capped interpolation problem twice, in primal and dual form.

    Each objective is affine on the cells cut out by its box and its break
    hyperplanes. Therefore testing their vertices includes an optimum, even
    for degenerate data. observed consists of pairs (x_j, y_j).
    """
    n, m = len(x), len(observed)
    assert len(bounds) == m and all(b > 0 for b in bounds)
    primal_planes = [(axis(i, m), (-b, 0, b)) for i, b in enumerate(bounds)]
    primal_planes += [(tuple(v[i] for v, y in observed), (x[i],))
                      for i in range(n)]
    candidates = []
    for lam in active_points(m, primal_planes):
        if any(abs(c) > b for c, b in zip(lam, bounds, strict=True)):
            continue
        fitted = sum_vectors(n, (scaled(c, v) for c, (v, y) in
                                 zip(lam, observed, strict=True)))
        cost = d*sum(map(abs, minus(x, fitted))) + sum(map(abs, lam))
        candidates.append((cost, lam))
    optimum, lam = min(candidates)
    prediction = sum_vectors(n, (scaled(c, y) for c, (v, y) in
                                 zip(lam, observed, strict=True)))

    def penalty(row):
        return sum(b*max(0, abs(dot(row, v))-1)
                   for b, (v, y) in zip(bounds, observed, strict=True))

    dual_planes = [(axis(i, n), (-d, d)) for i in range(n)]
    dual_planes += [(v, (-1, 1)) for v, y in observed]
    value, row = max((dot(z, x)-penalty(z), z)
                     for z in active_points(n, dual_planes) if norm(z) <= d)
    assert optimum == value and value >= 0
    return prediction, value, lam, row


def constants(n):
    ell = n+1
    b = factorial(n)*ell**(n*n)
    j = 4*(n+1)*factorial(n)**2
    k = 2*j
    alpha = max(8*n*b, 2*j*ell**(n+2))
    delta = min(Q(1, 2*(1+n*k)*factorial(n)), Q(1, 4*(n+1)*factorial(n)))
    return k, alpha, delta


def polynomial(n, d):
    """A safe polynomial cap. Above order five use the Leibniz bound k!."""
    if n < 1:
        raise ValueError("Positive dimension required")
    H = (1, 1, 2, 4, 16, 48) + tuple(factorial(k) for k in range(6, n+2))
    return sum(comb(n, j)*H[j+1]*H[j]*d**j for j in range(n+1))


class GeneralController:
    """Exact row polytopes, minimum norm or capped prediction with a switch."""

    def __init__(self, n, d, law):
        if n < 1 or d < 0 or law not in ("full", "window", "projection", "capped"):
            raise ValueError("Invalid dimension, radius or law")
        if law == "capped" and (n < 2 or d <= 0):
            raise ValueError("Capped law requires n>=2, D>0")
        self.n, self.d, self.law = n, Q(d), law
        self.zero = (Q(0),)*n
        self.matrix = (self.zero,)*n
        self.energy = Q(0)
        self.states = []
        self.observed = []
        self.switched = False
        self.last_reset = 0
        self.mode = law
        self.k, self.alpha, self.threshold = constants(n)

    def row_slabs(self, i):
        pairs = self.observed[-self.n:] if self.law == "window" else self.observed
        return [(v, y[i]-1, y[i]+1) for v, y in pairs]

    def midpoint(self, x):
        p = []
        for i in range(self.n):
            points = vertices(self.n, (self.d,)*self.n, slabs=self.row_slabs(i))
            lo, hi = endpoints(points, x)
            p.append((dot(lo, x)+dot(hi, x))/2)
        return tuple(p)

    def least_norm(self, x):
        n, d = self.n, self.d
        old = self.matrix
        new = tuple(projection(n, d, self.row_slabs(i)) for i in range(n))
        self.energy += sum(squared(minus(b, a)) for a, b in zip(old, new, strict=True))
        for a, b in zip(old, new, strict=True):
            assert dot(a, minus(b, a)) >= 0
        assert self.energy <= sum(map(squared, new)) <= (n*d)**2
        self.matrix = new
        return apply(new, x)

    def bounded_prediction(self, x):
        n, d = self.n, self.d
        t = len(self.states)-1
        if not self.switched and t+1 >= n:
            normalized = [scaled(1/max(Q(1), norm(z)), z) for z in self.states[-n:]]
            self.switched = abs(determinant(normalized)) >= self.threshold
        if self.switched:
            self.mode = "after switch"
            self.cap_certificate = None
            return self.midpoint(x)
        if norm(x) <= self.k/d:
            self.last_reset = t
            self.mode = "reset"
            self.cap_certificate = None
            return self.zero
        start = max(self.last_reset+1, t-n-1)
        bounds = [self.alpha*d**(t-j) for j in range(start, t)]
        p, value, lam, row = capped(x, self.observed[start:], bounds, d)
        self.cap_certificate = (value, row, bounds, self.observed[start:])
        self.mode = "interpolation"
        return p

    def act(self, state):
        x = tuple(map(Q, state))
        assert len(x) == self.n
        if self.states:
            self.observed.append((self.states[-1], minus(x, self.action)))
        elif x != self.zero:
            raise ValueError("Initial state must be zero")
        self.states.append(x)
        if self.law == "projection":
            p = self.least_norm(x)
        elif self.law == "capped":
            p = self.bounded_prediction(x)
        else:
            p = self.midpoint(x)
        self.action = scaled(-1, p)
        return self.action

    def audit_next(self, successor):
        n, d = self.n, self.d
        if self.law in ("full", "window") and n <= 4:
            assert norm(successor) <= polynomial(n, d)
        if self.law == "capped" and self.cap_certificate is not None:
            value, row, bounds, observations = self.cap_certificate
            x = self.states[-1]
            gain = max(Q(1), norm(successor))-1
            assert gain <= value <= dot(row, x)
            z = scaled(gain/dot(row, x), row) if gain else self.zero
            assert dot(z, x) == gain and norm(z) <= d
            assert all(abs(dot(z, v)) <= 1 + (gain+1)/b for
                       b, (v, _) in zip(bounds, observations, strict=True))


def simulate(n, d, law, matrix, noise):
    ctl = GeneralController(n, d, law)
    matrix = tuple(tuple(map(Q, row)) for row in matrix)
    assert len(matrix) == n and all(len(r) == n and norm(r) <= d for r in matrix)
    history = [ctl.zero]
    modes = []
    for w in noise:
        w = tuple(map(Q, w))
        assert len(w) == n and norm(w) <= 1
        u = ctl.act(history[-1])
        if law == "projection":
            for true, estimated in zip(matrix, ctl.matrix, strict=True):
                assert squared(minus(true, estimated)) <= squared(true)
        nxt = plus(plus(apply(matrix, history[-1]), u), w)
        ctl.audit_next(nxt)
        history.append(nxt)
        modes.append(ctl.mode)
    return history, modes
