"""Replay of the four-dimensional lower construction over the rationals.

The first three nonzero states are s, D*z and D**2*v in signed coordinates.
The final row center and other row extrema are recovered by independent
linear feasibility in the cube. No time-varying matrices are used.
"""
from fractions import Fraction as Q
from itertools import product

from attacks import cofactor, conjugate, largest_minor, normal, start
from plane import dot, minus, norm, plus, scaled, sign
from rational import axis, endpoints, vertices

ZERO = (Q(0),) * 4
ONE = (Q(1),) * 4
TARGET = Q(16)
E = tuple(axis(i, 4) for i in range(4))


def lower(delta):
    d = Q(delta)
    return 1+d+d**2+d**3+TARGET*d**4


def sum_vectors(vectors):
    return tuple(sum(col) for col in zip(*vectors, strict=True))


def perpendicular(p, q, v):
    """Annihilate v and saturate a generator of a two-dimensional section."""
    a, b = dot(p, v), dot(q, v)
    if not a and not b:
        return p
    return scaled(1 / max(abs(a), abs(b)), minus(scaled(b, p), scaled(a, q)))


class Four:
    def __init__(self, delta, policy):
        self.delta = Q(delta)
        assert self.delta > 0
        self.policy = policy
        order, signs, sizes, _, _ = start(policy, 4)
        self.order, self.signs, self.sizes = order, signs, sizes
        self.q = 1/self.delta
        self.tau = self.q**2
        self.goal = lower(self.delta)
        self.w1 = self.w2 = ZERO
        self.count = sum(x > 2 for x in sizes)

    def original(self, x):
        p = self.order
        return tuple(self.signs[p.index(j)]*x[p.index(j)] for j in range(4))

    def action(self, *states):
        d = self.delta
        history = (ZERO,) + tuple(self.original(scaled(d**j, x))
                                  for j, x in enumerate(states))
        u = self.policy(history)
        return tuple(Q(u[j])*c/d**len(states)
                     for j, c in zip(self.order, self.signs, strict=True))

    def set_first(self, s):
        self.s = tuple(map(Q, s))
        assert norm(minus(self.s, self.sizes)) <= 1
        self.total = sum(self.s)
        self.u = self.action(self.s)

    def finish(self, label, z, v, d, holders):
        """Find a center for the held row and the extreme fourth projections."""
        assert norm(d) <= 1 <= sum(map(abs, d)) and all(dot(d, x) == 0 for x in (self.s, z, v))
        assert max(norm(self.w1), norm(self.w2)) <= 1
        y1 = minus(minus(z, self.u), scaled(self.q, self.w1))
        y2 = minus(minus(v, self.action(self.s, z)), scaled(self.tau, self.w2))
        eq = [[(self.s, y1[j]), (z, y2[j])] for j in range(4)]
        choices = [endpoints(vertices(4, ONE, eq[j]), v) for j in range(4)]
        margins = tuple(1-abs(x) for x in d)
        candidates = []
        best = Q(0)
        u3 = self.action(self.s, z, v)
        for i in holders:
            centers = vertices(4, margins, eq[i])
            assert centers, (label, i, d, margins)
            for side, line in product((-1, 1), repeat=2):
                rows = [pair[int(side*d[j] > 0)] for j, pair in enumerate(choices)]
                rows[i] = plus(centers[0], scaled(line, d))
                assert all(dot(rows[j], self.s) == y1[j] and
                           dot(rows[j], z) == y2[j] for j in range(4))
                t = plus(u3, tuple(dot(row, v) for row in rows))
                best = max(best, abs(dot(d, t)))
                matrix = [scaled(self.delta, row) for row in rows]
                for noise in (-1, 1):
                    w3 = tuple(Q(sign(dot(d, t))*sign(h)) for h in d)
                    w = [minus(self.s, self.sizes), self.w1, self.w2, w3, scaled(noise, E[i])]
                    candidates.append((matrix, w))
        assert (best+self.q**3*sum(map(abs, d))
                >= TARGET+self.q+self.tau+self.q**3), (label, best)
        result = conjugate(self.policy, self.delta, self.order, self.signs,
                           candidates, self.goal)
        return label, result

    def high(self, k, orientation):
        self.w1 = scaled(orientation, E[k])
        return plus(self.u, scaled(self.total+self.q, self.w1))

    def minor_finish(self, label, k, z, j=None):
        s = self.s
        b, _ = largest_minor((s, z), 4)
        if j is None:
            m, idx = largest_minor((s, z), 4, (k,))
            assert m == b
            i = next(t for t in range(4) if t not in idx)
        else:
            m, idx = abs(s[k]*z[j]-s[j]*z[k]), (k, j)
            i = max((t for t in range(4) if t not in idx),
                    key=lambda t: abs(s[j]*z[t]-s[t]*z[j]))
        q = endpoints(vertices(4, ONE, [(s, 0)]), z)[1]
        c = cofactor((s, z), idx + (i,), 4)
        row = scaled(self.w1[k], ONE)
        baseline = plus(self.action(s, z), scaled(dot(row, z), E[k]))
        orientation = sign(dot(c, baseline))
        self.w2 = tuple(orientation*sign(h) for h in c)
        v = sum_vectors((baseline, scaled(orientation*sign(c[i])*dot(q, z), E[i]),
                         scaled(self.tau, self.w2)))
        assert m*dot(q, z) >= (TARGET+self.q)*b
        assert sum(map(abs, c)) >= b
        assert abs(dot(c, v)) >= (TARGET+self.q+self.tau)*b
        d = normal((s, z, v), 4)
        # The normalized cofactor is largest at a possibly different index.
        # Hold the unused row inside idx, which continues to have zero data.
        held = next(j for j in idx if j != k)
        return self.finish(label, z, v, d, (held,))

    def high_minor(self, j, label):
        assert self.s[j] == max(self.s)
        f = minus(self.u, scaled(self.u[j]/self.s[j], self.s))
        k = max((t for t in range(4) if t != j), key=lambda t: abs(f[t]))
        assert self.total+abs(f[k]) >= TARGET
        return self.minor_finish(label, k, self.high(k, sign(f[k])), j)

    def stage(self, k, orientation):
        z = self.high(k, orientation)
        v0 = plus(self.action(self.s, z), scaled(orientation*sum(z), E[k]))
        return z, v0

    def cube(self, k, qk, q, holder):
        """Three independent coefficients with two coordinate generators."""
        z, v0 = self.stage(k, sign(dot(qk, self.u)))
        top = dot(qk, z)
        l, m = tuple(q)
        K, B = abs(top), abs(dot(q[l], z)) + abs(dot(q[m], z))
        assert 2*K >= TARGET+self.q
        if K <= B:
            assert largest_minor((self.s, z), 4, (k,))[0] == largest_minor((self.s, z), 4)[0]
            return self.minor_finish("cube, large spread", k, z)
        r = {j: minus(q[j], scaled(dot(q[j], z)/top, qk)) for j in (l, m)}
        if abs(dot(r[l], v0)) < abs(dot(r[m], v0)):
            l, m = m, l
        a_l, a_m = sign(dot(r[l], v0)), sign(dot(r[m], v0))
        self.w2 = plus(scaled(a_l, E[l]), scaled(a_m, E[m]))
        v = sum_vectors((v0, scaled(a_l*(K+B+self.tau), E[l]),
                         scaled(a_m*(K-B+self.tau), E[m])))
        assert abs(dot(r[l], v)) >= abs(dot(r[m], v))
        assert abs(dot(r[l], v))+abs(dot(r[m], v)) >= 2*(K+self.tau)
        d = perpendicular(r[l], r[m], v)
        assert abs(d[m]) == 1
        label = "cube, high member of pair" if k == 0 else "cube, small coordinate"
        return self.finish(label, z, v, d, (holder,))

    def one_maximum(self):
        a = self.s[0]
        q = {i: minus(E[i], scaled(self.s[i]/a, E[0])) for i in (1, 2, 3)}
        k = max((j for j in q if self.s[j] == 1), key=lambda j: abs(dot(q[j], self.u)))
        if self.total + abs(dot(q[k], self.u)) >= 8:
            qk = q.pop(k)
            return self.cube(k, qk, q, 0)

        # Keep the entire square in all three rows.
        assert self.count == 1
        qk = q.pop(k)
        z, v0 = self.stage(k, sign(dot(qk, self.u)))
        top = dot(qk, z)
        R = abs(top)-sum(abs(dot(p, z)) for p in q.values())
        assert R >= 4+self.q
        r = {j: minus(q[j], scaled(dot(q[j], z)/top, qk)) for j in q}
        l, m = tuple(r)
        self.w2 = plus(scaled(sign(dot(r[l], v0)), E[l]), scaled(sign(dot(r[m], v0)), E[m]))
        v = plus(v0, scaled(R+self.tau, self.w2))
        d = perpendicular(r[l], r[m], v)
        assert max(abs(d[l]), abs(d[m])) == 1
        support = abs(dot(r[l], v))+abs(dot(r[m], v))
        assert support*(abs(d[l])+abs(d[m])) >= 4*(R+self.tau)
        return self.finish("three square sections", z, v, d, (0,))

    def two_equal(self):
        a = self.s[0]
        b = 1-1/a
        h = scaled(b, minus(E[0], E[1]))
        q = {j: minus(E[j], scaled(1/(2*a), plus(E[0], E[1]))) for j in (2, 3)}
        if abs(self.u[0]-self.u[1]) >= 4:
            return self.cube(0, h, q, 1)
        k, l = sorted(q, key=lambda j: -abs(dot(q[j], self.u)))
        z, v0 = self.stage(k, sign(dot(q[k], self.u)))
        top = dot(q[k], z)
        R = abs(top)-abs(dot(h, z))-abs(dot(q[l], z))
        assert R >= Q(16, 3)+self.q
        r = minus(h, scaled(dot(h, z)/top, q[k]))
        p = minus(q[l], scaled(dot(q[l], z)/top, q[k]))
        self.w2 = scaled(sign(dot(r, v0)), minus(E[0], E[1]))
        R += self.tau
        v = plus(v0, scaled(R, self.w2))
        other = scaled(sign(dot(p, v)), E[l])
        self.w2 = plus(self.w2, other)
        v = plus(v, scaled(R, other))
        assert abs(dot(r, v)) >= 2*b*R and abs(dot(p, v)) >= R
        d = perpendicular(r, p, v)
        held, mid, hi = sorted((0, 1, l), key=lambda i: abs(d[i]))
        gain = (abs(dot(r, v))+abs(dot(p, v)))*(abs(d[mid])+abs(d[hi]))
        assert gain >= Q(7, 2)*R
        return self.finish("equalized pair", z, v, d, (held,))

    def equal_triple(self):
        total = self.total-1
        b = 1-2/total
        common = scaled(1/total, sum_vectors(E[:3]))
        q = minus(E[3], common)
        middle = (max(self.u[:3])+min(self.u[:3]))/2
        c = tuple(min(Q(1), max(Q(-1), middle-u)) for u in self.u[:3])+(Q(0),)
        adjusted = plus(self.u, c)
        orientation = sign(dot(q, adjusted))
        z = plus(self.high(3, orientation), c)
        top = dot(q, z)
        R = abs(top)-b*(max(z[:3])-min(z[:3]))
        assert R >= Q(62, 9)+self.q
        v0 = sum_vectors((self.action(self.s, z), scaled(dot(common, z), c),
                          scaled(orientation*sum(z), E[3])))
        j = min(range(3), key=lambda i: z[i]/top)
        weight = minus(scaled(3, E[j]), sum_vectors(E[:3]))
        p = minus(weight, scaled(dot(weight, z)/top, q))
        self.w2 = tuple(Q(sign(dot(p, v0))*sign(val)) for val in weight[:3])+(Q(0),)
        v = plus(v0, scaled(R+self.tau, self.w2))
        assert abs(dot(p, v)) >= 4*(R+self.tau)
        reduced = minus(v, scaled(dot(q, v)/top, z))
        i, h, k = sorted(range(3), key=reduced.__getitem__)
        span = reduced[k]-reduced[i]
        assert span > 0
        lam = (reduced[h]-reduced[i])/span
        p = scaled(b, minus(E[h], plus(scaled(1-lam, E[i]), scaled(lam, E[k]))))
        d = minus(p, scaled(dot(p, z)/top, q))
        held, mid, hi = sorted(range(3), key=lambda i: abs(d[i]))
        assert (abs(d[mid])+abs(d[hi]))*b*span >= 4*b*b*(R+self.tau)
        return self.finish("equalized triple", z, v, d, (held,))

    def three_large(self):
        a, t, c, _ = self.s
        if a == c:
            return self.equal_triple()
        assert 12 < self.total < 16 and a-c > 2
        # A largest two-row minor necessarily involves the row k.
        polygon = vertices(4, ONE, [(self.s, 0), (E[3], 0)])
        vertex = endpoints(polygon, self.u)[1]
        if dot(vertex, self.u) >= TARGET-self.total:
            k = next(i for i in (1, 2) if abs(vertex[i]) == 1)
            z = self.high(k, sign(vertex[k]))
            return self.minor_finish("triple, large spread", k, z)

        b = 1-1/(self.total-1)
        q = minus(E[3], scaled(1/(self.total-1), sum_vectors(E[:3])))
        z, v0 = self.stage(3, sign(dot(q, self.u)))
        top = dot(q, z)
        R = abs(top)-b*(TARGET-self.total)
        assert R > 8+self.q
        h = scaled(b, minus(E[2], scaled(c/t, E[1])))
        r = minus(h, scaled(dot(h, z)/top, q))
        self.w2 = scaled(sign(dot(r, v0)), minus(E[2], E[1]))
        v = plus(v0, scaled(R+self.tau, self.w2))
        g = scaled(b, minus(E[1], scaled(t/a, E[0])))
        p = minus(g, scaled(dot(g, z)/top, q))
        d = perpendicular(r, p, v)
        # The same offset was added to each of the first three coordinates.
        preimage = tuple(x+d[3]/(self.total-1) for x in d[:3])
        d = scaled(b/norm(preimage), d)
        lo, held, hi = sorted(range(3), key=d.__getitem__)
        assert d[hi]-d[lo] >= b*(1+c/(self.total-1-c)) >= 1
        assert abs(dot(r, v))*(d[hi]-d[lo]) >= TARGET+self.q+self.tau
        return self.finish("unequal triple", z, v, d, (held,))

    def equal_first(self):
        # A single unequal component is allowed after a diagonal change of scale.
        scales = tuple(self.s[-1]/s for s in self.s)
        assert scales[0] > Q(3, 5) and scales[1:] == ONE[1:]

        def rescale(v):
            return tuple(a*x for a, x in zip(scales, v, strict=True))

        u = rescale(self.u)
        k, l, m, r = sorted(range(4), key=lambda j: -u[j])
        orientation = 1
        if u[k]-u[l] < u[m]-u[r]:
            k, l, m, r, orientation = r, m, l, k, -1
        w = scaled(orientation, u)
        g, h, f = w[k]-w[l], w[l]-w[m], w[m]-w[r]
        rho = min(scales[i] for i in (l, m, r))
        P0 = scales[k]*(self.total+self.q)
        P = P0+g
        K, C = P+2*h+f, P-f
        z, vbase = self.stage(k, orientation)
        v0 = scaled(1/rho, rescale(vbase))
        slopes = {m: h/P, r: (h+f)/P}
        b = {i: plus(minus(E[i], E[l]), scaled(slopes[i], minus(E[k], E[l]))) for i in slopes}

        def complete(label, v, noise, d, held):
            assert norm(d) == 1 and sum(d) == 0
            self.w2 = tuple(rho*x/z for x, z in zip(noise, scales, strict=True))
            original_v = tuple(rho*x/z for x, z in zip(v, scales, strict=True))
            return self.finish("balanced signs, "+label, z, original_v, rescale(d), (held,))

        if K+C >= 4*P0:
            i, j = sorted((m, r), key=lambda u: abs(dot(b[u], v0)))
            direction = sign(dot(b[j], v0))
            noise = scaled(direction, minus(E[j], E[i]))
            v = plus(v0, scaled(direction, minus(scaled(K+self.tau, E[j]),
                                                 scaled(C+self.tau, E[i]))))
            d = perpendicular(b[j], b[i], v)
            assert max(abs(d[i]), abs(d[l])) == norm(d)
            d = scaled(1/norm(d), d)
            return complete("spread", v, noise, d, l if abs(d[i]) == 1 else i)

        B = slopes[r]
        assert B <= 1 and 2*B <= 1+slopes[m]
        C += self.tau
        offset = scaled(-sign(dot(b[r], v0)), E[l])
        vl = plus(v0, scaled(C, offset))
        i, j = sorted((m, r), key=lambda u: abs(dot(b[u], vl)))
        direction = sign(dot(b[j], vl))
        noise = plus(offset, scaled(direction, minus(E[j], E[i])))
        v = plus(v0, scaled(C, noise))
        X, Y = direction*dot(b[j], v), direction*dot(b[i], v)
        assert X >= (2+B)*C and X-Y >= 2*C and abs(Y) <= X
        t = Y/X
        R = 1+slopes[i]-(1+slopes[j])*t
        label = ("opposite slopes" if t < 0 else "middle dominant" if R >= 1
                 else "outer dominant")
        if (t >= 0 and R <= 1 and
                (1+max(t, R))*(X-Y*slopes[j]/(1+slopes[i])) < 4*C):
            assert slopes[j] > Q(1, 3) and slopes[i] < Q(4, 27)
            noise = plus(noise, scaled(2*direction, E[i]))
            v = plus(v0, scaled(C, noise))
            Y += 2*C
            t = Y/X
            assert 1 >= t > Q(23, 24) and t-slopes[i]/(1+slopes[j]) > Q(8, 9)
            R = 1+slopes[i]-(1+slopes[j])*t
            assert abs(R) <= 1
            label = "changed response"
        d = minus(b[i], scaled(t, b[j]))
        assert norm(d) == max(1, abs(R))
        d = scaled(1/norm(d), d)
        held, other, high = sorted((i, j, l), key=lambda idx: abs(d[idx]))
        support = max(X-Y, X-Y*slopes[j]/(1+slopes[i]), Y-X*slopes[i]/(1+slopes[j]))
        assert support*(abs(d[other])+abs(d[high])) >= 4*C
        return complete(label, v, noise, d, held)

    def run(self):
        n = self.count
        first = tuple(q+1 if q > 2 else Q(1) for q in self.sizes)
        if sum(first) >= TARGET:
            self.set_first(first)
            return self.high_minor(0, "large first sum")
        if n in (0, 4):
            self.set_first((max(first[-1], first[0]-2),)+(first[-1],)*3)
            return self.equal_first()
        if 2 <= n <= 3 and first[0]-first[n-1] <= 2:
            first = (first[n-1],)*n + ONE[n:]
        self.set_first(first)
        for j in range(4):
            if self.s[j] != self.s[0]:
                continue
            for k in range(4):
                if k != j and abs(self.u[k]-self.u[j]*self.s[k]/self.s[j]) >= TARGET-self.total:
                    return self.high_minor(j, "large action gap")
        if n == 1 or n == 2 and first[0] != first[1]:
            return self.one_maximum()
        return self.two_equal() if n == 2 else self.three_large()


def four_attack(delta, policy):
    return Four(delta, policy).run()
