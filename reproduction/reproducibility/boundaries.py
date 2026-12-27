"""Exact boundary cases for (1.7) and Appendix A.

Reconstruct every transition of the returned lower witnesses here, independently
of the replay routine in attacks.py. These are examples testing the constructions.
"""
from collections import Counter
from fractions import Fraction as R
from itertools import product
from random import Random

import four
from attacks import strict_first_attack
from plane import Controller

EPS = R(1, 10**24)
ZERO = (R(0),)*4


def fixed(history_data, policy, d, exact_steps=None):
    matrix, disturbances, history = history_data
    n = len(matrix)
    assert len(disturbances)+1 == len(history)
    if exact_steps is not None:
        assert len(disturbances) == exact_steps
    assert all(len(row) == n and all(abs(c) <= d for c in row) for row in matrix)
    x = (R(0),)*n
    checked = [x]
    assert history[0] == x
    for noise, required in zip(disturbances, history[1:], strict=True):
        assert max(map(abs, noise)) <= 1 and len(noise) == n
        action = policy(tuple(checked))
        x = tuple(sum(matrix[i][j]*x[j] for j in range(n)) + action[i] + noise[i]
                  for i in range(n))
        assert x == required
        checked.append(x)
    return max(map(abs, x))


def exercise(counts, d, initial, normalized1, normalized2, wanted=None):
    def law(history):
        k = len(history)-1
        if k == 0:
            return initial
        if k == 1:
            return tuple(t*d for t in normalized1)
        if k == 2:
            return tuple(t*d**2 for t in normalized2)
        # Depend discontinuously on both past columns as well as x_k.
        return tuple(R(((j+2*k)*7) % 11, 9)*d**k *
                     (-1 if history[-1][j] < history[-2][(j+1)%4] else 1)
                     + history[1][(j+3)%4] / (3+j) for j in range(4))

    label, data = four.four_attack(d, law)
    if wanted:
        assert label == wanted, (label, d, initial, normalized1, normalized2)
    last = fixed(data, law, d, 5)
    assert last >= 1+d+d**2+d**3+16*d**4
    counts[label] += 1
    return data[2]


def flip(counts):
    # L_m = L_r = 2C immediately before choosing the last two signs.
    # Thus t=1/3 and t'=1 exactly, with a zero middle gap or just above.
    for d, scaled, k, distance, width in product(
            [R(1, 10**5), R(1, 7), R(1), R(23, 11), R(10**6)],
            range(3), range(4), [EPS, R(1, 200)], [R(0), EPS/2]):
        first = (ZERO, (6-4*EPS,)+(2+EPS,)*3, (4+2*EPS,)+(2+EPS,)*3)[scaled]
        a = 1 if scaled == 0 else 3+EPS
        b = a if scaled == 0 else first[0]-1
        s = (b, a, a, a)
        scale = (R(a, b), R(1), R(1), R(1))
        other = [i for i in range(4) if i != k]
        l, m, r = other
        rho = min(scale[i] for i in other)
        base = scale[k]*(sum(s)+1/d)
        g = base*(1-distance)
        h = base*width
        U = [R(0)]*4
        U[k], U[l], U[m], U[r] = g+h, h, R(0), -g
        U = tuple(u/t for u, t in zip(U, scale, strict=True))
        z = list(U)
        z[k] += sum(s)+1/d
        B = (g+h)/(base+g)
        A = h/(base+g)
        C = base+1/d**2
        pre = [R(0)]*4
        pre[m], pre[r] = (1-A)*C, (1-B)*C
        W = [u*rho/t for u, t in zip(pre, scale, strict=True)]
        W[k] -= sum(z)
        history = exercise(counts, d, first, U, tuple(W),
                           "balanced signs, changed response")
        assert history[1] == s and history[2] == tuple(w*d for w in z)
        V = [u*t/(rho*d**2) for u, t in zip(history[3], scale, strict=True)]
        X = V[r]+B*V[k]-(1+B)*V[l]
        Y = V[m]+A*V[k]-(1+A)*V[l]
        assert X == Y == 3*C


def branches(counts):
    rng = Random(9231)
    e = EPS
    near = 2+e
    for d, shift in product((R(1, 10**5), R(1, 7), R(1), R(23, 11), R(10**6)),
                            (-e, R(0), e)):
        # Both sides of the cutoffs for the number and spread of large entries.
        cases = [
            ((2+shift, 0, 0, 0), (0, 0, 0, 0)),
            ((near, 0, 0, 0), (0, 2-e+shift, 0, 0)),
            ((near, 0, 0, 0), (0, 8, 8, 8)),
            ((4+e+shift, near, 0, 0), (0, 4+shift, 0, 0)),
            ((4+e+shift, near, near, 0), (0, 2+shift, -2, 0)),
            ((4+e+shift, near, near, 0), (0, 1+shift, -1, 0)),
            ((near, near, near, 0), (3-3*e+shift, -3, 0, 0)),
            ((near, near, near, 0), (1+shift, -1, 0, 0)),
            ((5-3*e+shift, near, near, near), (1, 0, 0, 0)),
            ((6-3*e+shift, near, near, near), (1, 0, 0, 0)),
            ((6-3*e+shift, near, near, near), (0, 1, 0, 0)),
            ((near, near, 0, 0), (0, 4+shift, 3, -3)),
            ((near, near, 0, 0), (0, 4+shift, 0, 0)),
            ((near, near, near, near), (0, 4+shift, 0, -4)),
        ]
        for first, u in cases:
            first = tuple(map(R, first))
            u = tuple(map(R, u))
            w = tuple(R(rng.randrange(-10, 11), 3) for _ in range(4))
            exercise(counts, d, first, u, w)
    # Nearly equal coefficients and tied pivot signs with arbitrary orientation.
    for index in range(200):
        d = (R(1, 10**4), R(1), R(10000))[index % 3]
        first = [R(2)+EPS]*3+[R(rng.randrange(-3, 4), 3)]
        first[0] += 2+EPS
        rng.shuffle(first)
        first = tuple(t*rng.choice((-1, 1)) for t in first)
        u = tuple(R(rng.randint(-6, 6), 3) for _ in range(4))
        w = tuple(R(rng.randint(-3, 3), 2) for _ in range(4))
        exercise(counts, d, first, u, w)


def planar(counts):
    for d in (R(0), EPS, R('0.27429188517743175'), R('0.27429188517743177'),
              R(1, 2)-EPS, R(1, 2), R(1, 2)+EPS, R(10**4)):
        length = R(0) if d == 0 else min(2*d, max(R(0), 1-2*d)/(3*d))
        for i, s, other in product((0, 1), (-1, 1), (-EPS, R(0), EPS)):
            first = [R(0)]*2
            first[i] = (length + (0 if other and length else EPS))*s
            first[1-i] = other
            first = tuple(first)

            def law(inputs):
                if len(inputs) == 1:
                    return first
                # Deliberately use tiny continuations below the first excess.
                return tuple(EPS**5*x for x in inputs[-1])
            value = fixed(strict_first_attack(d, law), law, d)
            assert value > 1+2*d+2*d*d
            counts["strict first"] += 1
        for i, s, short in product((0, 1), (-1, 1), (False, True)):
            first = (length*s, R(0))
            matrix = ((d, -d), (-d, -d))
            noise = [(1, 1), (1-2*d*length, -1), (1, 0)]
            if s == -1:
                matrix = ((d, d),(d, -d))
                noise = [(-a, b) for a, b in noise]
            if i:
                first = first[::-1]
                matrix = tuple(r[::-1] for r in matrix[::-1])
                noise = [v[::-1] for v in noise]
            law = Controller(d, initial=first, bounded=short)
            x = (R(0),)*2
            assert all(abs(t) <= d for row in matrix for t in row)
            for move in noise:
                assert max(map(abs, move)) <= 1
                action = law.act(x)
                x = tuple(sum(matrix[j][k]*x[k] for k in range(2)) + action[j]+move[j]
                          for j in range(2))
            assert max(map(abs, x)) == 1+2*d+2*d**2
            counts["equal first"] += 1


def run():
    counts = Counter()
    planar(counts)
    flip(counts)
    branches(counts)
    assert counts["strict first"] == 96 and counts["equal first"] == 64
    assert counts["balanced signs, changed response"] == 240
    assert sum(counts.values()) == 810
    print("Extra boundary checks of first actions, equality / strict:", 64, 96)
    print("Extra four-dimensional replays, total / ties after reversal:", 650, 240)


if __name__ == "__main__":
    run()

