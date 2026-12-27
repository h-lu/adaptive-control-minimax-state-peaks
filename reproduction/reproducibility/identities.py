"""Bounded exact examples for the reformulated arguments in Sections 2, 3 and 6."""
from fractions import Fraction as Q
from itertools import product
from random import Random

import plane
import verify


def dot(u, v):
    return sum(a*b for a, b in zip(u, v, strict=True))


def det(matrix):
    """Gaussian elimination in Q. Accept a square list of rows or columns."""
    rows = [list(map(Q, row)) for row in matrix]
    n = len(rows)
    assert all(len(row) == n for row in rows)
    value = Q(1)
    for j in range(n):
        pivot = next((i for i in range(j, n) if rows[i][j]), None)
        if pivot is None:
            return Q(0)
        if pivot != j:
            rows[pivot], rows[j] = rows[j], rows[pivot]
            value = -value
        value *= rows[j][j]
        for i in range(j+1, n):
            if rows[i][j]:
                ratio = rows[i][j]/rows[j][j]
                for k in range(j+1, n):
                    rows[i][k] -= ratio*rows[j][k]
    return value


def windows():
    rng = Random(6501)
    total = degenerate = 0
    for n in range(1, 7):
        for run in range(48):
            def scalar():
                return Q(rng.randint(-9, 9), rng.randint(1, 5))
            rows = [[scalar() for _ in range(n)] for _ in range(n+1)]
            states = [[scalar() for _ in range(n)] for _ in range(n+1)]
            radii = [None] + [1+abs(scalar()) for _ in range(n+1)]
            if run % 4 == 0:
                states[-1] = [Q(0)]*n
            if run % 5 == 0:
                rows[0] = rows[-1]
            if run % 6 == 0:
                states[0] = [Q(0)]*n
            columns = [[dot(d, x) for d in rows] for x in states]
            assert det(columns) == 0
            terms = []
            for j in range(n+1):
                p = [(radii[j+1] if i == j else 0)-columns[j][i]
                     for i in range(j, n+1)]
                wz = [[x/radii[k] for x in columns[k][j:]]
                      for k in range(j+1, n+1)]
                terms.append(det([p]+wz))
            assert sum(terms) == radii[n+1]

            # Leading term and the extra-observation column replacement.
            p = [radii[1]-columns[0][0]] + [-x for x in columns[0][1:]]
            joined = [p]+[list(col) for col in zip(*rows)]
            z = [[v/radii[k] for v in states[k]] for k in range(1, n+1)]
            leading = det(joined)
            assert terms[0] == leading*det(z)
            degenerate += terms[0] == 0
            v = [scalar() for _ in range(n)]
            if not any(v):
                v[0] = Q(1)
            k = max(range(n), key=lambda i: abs(v[i]))
            joined[k+1] = [dot(row, v) for row in rows]
            assert det(joined) == leading*v[k]
            total += 1
    assert 0 < degenerate < total
    print("Window expansion, leading factorization and column replacement",
          total, "rational windows in dimensions 1..6,", degenerate, "zero leading terms.")


def pairs():
    """Realize the two candidate plants for both signs, with fixed controls."""
    tested = endpoints = 0
    for D, t, r in product(map(Q, ("0.1", "0.4", "0.5", "1", "1.5", "3", "9")),
                           map(Q, (1, "1.2", "1.5", 2)), range(7)):
        s = t+Q(r, 4)
        L = 1+D*(s+t)
        lo, hi = t/s, min(Q(1), (t+1/D)/s)
        for alpha in sorted({lo, (lo+hi)/2, hi}):
            d = (D*alpha, -D)
            F = (1+alpha)*L-2*D*alpha**2*s
            if alpha == lo:
                assert F == 1+t/s+D*(s+2*t-t*t/s)
            if alpha == 1:
                assert F == 2+2*D*t
            endpoints += D*(alpha*s-t) == 1
            for u in ((Q(0), Q(0)), (Q(-2), Q(3, 4)), (Q(3), Q(1, 7))):
                values = []
                for sign in (1, -1):
                    y = (sign*(L-2*D*alpha*s), -sign*L)
                    x2 = tuple(a+b for a, b in zip(u, y))
                    values.append(abs(dot(d, x2)))
                    for choice in (1, -1):
                        A = ((sign*D*(1-alpha)+choice*d[0], choice*d[1]),
                             (-sign*D, -sign*D))
                        assert max(abs(v) for row in A for v in row) <= D
                        w1 = tuple(v-dot(row, (s, t)) for v, row in zip(y, A))
                        assert max(map(abs, w1)) <= 1
                        assert tuple(dot(row, (s, t))+a+b for row, a, b in
                                     zip(A, u, w1)) == x2
                        tested += 1
                assert max(values) == abs(dot(d, u))+D*F
    assert endpoints > 0
    print("Planar pair family", tested, "plant histories including",
          endpoints, "parameter choices with saturated noise allowance.")


def parity():
    cases = 0
    for n, D in product(range(3, 9), map(Q, ("0.25", "1/3", "1", "2", "3", "5"))):
        p = D if n % 2 == 0 else min(D, 1, (1+D)/4)
        target = min(abs(p+D*sum(signs))
                     for signs in product((-1, 1), repeat=n-1))
        assert target == (D-p if n % 2 == 0 else p)
        if n % 2:
            expected = D-D*D if D <= Q(1, 3) else ((1+D)**2/8 if D <= 3 else D-1)
            assert p*(1+D-2*p) == expected
        cases += 1
    print("Corner signed sums and the odd-dimensional quadratic", cases,
          "dimension-radius choices.")


def passive():
    total = 0
    for D in map(Q, ("0.1", "0.5", "1", "1.25", "4/3", "2", "7", "100")):
        for scale in (8, 101, 10**7):
            eps = 1/(scale*(1+D)**2)
            states, matrix, noise = plane.passive_witness(D, eps)
            assert states[1] == (eps, eps)
            assert states[2] == (1, 1-2*D*eps)
            assert states[3] == (-1-D+4*D**2*eps, 1+2*D-2*D**2*eps)
            assert plane.norm(states[4]) >= 1+2*D+3*D**2-6*D**3*eps
            assert max(plane.norm(row) for row in matrix) <= D
            assert max(plane.norm(w) for w in noise) <= 1
            total += 1
    print("Functional midpoint, near-sharp fixed-plant fourth states", total)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use unoptimized Python for the checks.")
    pairs()
    parity()
    passive()
    windows()
    verify.check_initial()
    verify.check_analytic_bounds()
    print("All bounded identity and example checks passed.")
