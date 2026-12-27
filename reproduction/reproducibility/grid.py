"""Rational lattice safety game with a continuous prior.

States, actions and observation coordinates are stored in integer lattice
units. Posterior rows are identified by sorted tuples of rational vertices.
The exact algorithm is intended only for small examples. Each trial
returns either a closed stationary policy or a list of eliminated nodes,
in order of elimination. Both certificates are rechecked.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import ceil, floor

from general import polynomial
from plane import dot, plus, scaled
from rational import vertices


class Lattice:
    def __init__(self, n, delta, h):
        if h <= 0 or delta < 0 or n <= 0:
            raise ValueError("Expected h>0, D>=0, n>=1")
        self.n = n
        self.d, self.h = Q(delta), Q(h)
        self.r = 1+(1+n*self.d)*self.h/2
        self.c = self.r+self.h/2
        root = tuple(vertices(n, (self.d,)*n))
        self.cuts = {root: ()}
        self.initial = (0,)*n, (root,)*n
        self.row_options = lru_cache(maxsize=None)(self._row_options)

    def _row_options(self, row, x):
        """Return all possible scalar observations and the updated row."""
        v = scaled(self.h, x)
        low = min(dot(p, v) for p in row)
        high = max(dot(p, v) for p in row)
        lo = ceil((low-self.r)/self.h)
        hi = floor((high+self.r)/self.h)
        result = []
        assert lo <= hi
        for j in range(lo, hi+1):
            y = self.h*j
            if y-self.r <= low and high <= y+self.r:
                child = row
            else:
                cuts = self.cuts[row]+((v, y-self.r, y+self.r),)
                child = tuple(vertices(self.n, (self.d,)*self.n, slabs=cuts))
                assert child
                self.cuts.setdefault(child, cuts)
            result.append((j, child))
        return tuple(result)

    def options(self, node):
        x, rows = node
        return tuple(self.row_options(row, x) for row in rows)

    def actions(self, node, cap):
        """All integer translations keeping every immediate successor safe."""
        ranges = []
        for opts in self.options(node):
            a, b = opts[0][0], opts[-1][0]
            rng = range(-cap-a, cap-b+1)
            ranges.append(sorted(rng, key=lambda u: (abs(2*u+a+b), abs(u), u)))
        return product(*ranges)

    def successors(self, node, action):
        for combined in product(*self.options(node)):
            y, rows = zip(*combined, strict=True)
            yield plus(action, y), rows

    def trial(self, cap):
        """On failure delete one provably losing state and restart exploration."""
        losing = {}
        while self.initial not in losing:
            pending, plan = [self.initial], {}
            while pending:
                node = pending.pop()
                if node in plan:
                    continue
                for action in self.actions(node, cap):
                    children = list(self.successors(node, action))
                    if not any(s in losing for s in children):
                        plan[node] = action
                        pending.extend(s for s in children if s not in plan)
                        break
                else:
                    losing[node] = len(losing)
                    break
            else:
                return True, plan
        return False, losing

    def check(self, cap, win, cert):
        assert self.initial in cert
        for node, choice in cert.items():
            assert max(map(abs, node[0])) <= cap
            if win:
                assert choice in self.actions(node, cap)
                assert all(child in cert for child in self.successors(node, choice))
            else:
                for action in self.actions(node, cap):
                    assert any(child in cert and cert[child] < choice
                               for child in self.successors(node, action))

    def solve(self):
        """The first winning multiple, both bounds, and certificate sizes."""
        top = ceil(self.c*polynomial(self.n, self.d)/self.h)
        report = []
        for cap in range(top+1):
            won, cert = self.trial(cap)
            self.check(cap, won, cert)
            report.append((cap, won, len(cert)))
            if won:
                w = cap*self.h
                return w, w/self.c, w+self.h/2, report, cert
        raise AssertionError("The polynomial bound supplied no winning cap")


if __name__ == "__main__":
    for case in [(1, 1, 1), (1, 2, 1), (2, Q(1, 4), 1)]:
        print(case, Lattice(*case).solve()[:-1])
