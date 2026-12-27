"""Fixed-matrix lower witnesses. All operations use rational arithmetic.

The feedback passed as policy is a deterministic function of the state
history only. A construction may inspect the function at successive
histories. replay() subsequently uses only a single completed matrix
and a fixed disturbance string, starting at zero.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod

from plane import apply, dot, minus, norm, plus, scaled, sign


def determinant(matrix):
    if not matrix:
        return Q(1)
    rows = [list(map(Q, row)) for row in matrix]
    result = Q(1)
    for j in range(len(rows)):
        pivot = next((i for i in range(j, len(rows)) if rows[i][j]), None)
        if pivot is None:
            return Q(0)
        if pivot != j:
            rows[j], rows[pivot] = rows[pivot], rows[j]
            result = -result
        a = rows[j][j]
        result *= a
        for i in range(j + 1, len(rows)):
            m = rows[i][j] / a
            for k in range(j + 1, len(rows)):
                rows[i][k] -= m * rows[j][k]
    return result


def cofactor(columns, indices, n):
    """Coefficients of the determinant as a function of its last column."""
    assert len(columns) + 1 == len(indices)
    result = [Q(0)] * n
    for j, k in enumerate(indices):
        sub = [[x[i] for x in columns] for i in indices if i != k]
        result[k] = (-1)**(j + len(columns)) * determinant(sub)
    return tuple(result)


def normal(columns, all_n):
    d = cofactor(columns, tuple(range(all_n)), all_n)
    assert norm(d) > 0
    return scaled(1 / norm(d), d)


def largest_minor(columns, n, active=()):
    choices = []
    for indices in combinations(range(n), len(columns)):
        if set(active).issubset(indices):
            minor = determinant([[v[i] for v in columns] for i in indices])
            choices.append((abs(minor), indices))
    return max(choices)


def replay(policy, matrix, disturbances, delta):
    n = len(matrix)
    assert all(len(row) == n and norm(row) <= delta for row in matrix)
    states = [(Q(0),) * n]
    for w in disturbances:
        assert norm(w) <= 1
        u = tuple(map(Q, policy(tuple(states))))
        states.append(plus(plus(apply(matrix, states[-1]), u), w))
    return states


def successive_rows(n, delta, policy):
    """The maximal-minor attack, with an additive disturbance in each row."""
    d = Q(delta)
    assert d > 0 and n >= 2
    zero = (Q(0),) * n
    a = [zero] * n
    u0 = tuple(map(Q, policy((zero,))))
    w = [tuple(Q(sign(z)) for z in u0)]
    states = [zero, plus(u0, w[0])]
    active = []
    for t in range(1, n + 1):
        u = tuple(map(Q, policy(tuple(states))))
        columns = states[1:]
        if t == 1:
            v = tuple(Q(sign(q)) for q in columns[0])
        else:
            bt, indices = largest_minor(columns, n)
            prev, _ = largest_minor(columns[:-1], n)
            v = cofactor(columns[:-1], indices, n)
            v = scaled(sign(dot(v, columns[-1])) / prev, v)
            assert dot(v, columns[-1]) == bt / prev
        assert norm(v) <= 1 and all(dot(v, x) == 0 for x in columns[:-1])
        if t < n:
            mt, indices = largest_minor(columns, n, active)
            k = next(i for i in range(n) if i not in indices)
            target = cofactor(columns, indices + (k,), n)
            assert abs(target[k]) == mt
        else:
            k = next(i for i in range(n) if i not in active)
            target = tuple(Q(i == k) for i in range(n))
        baseline = plus(u, apply(a, columns[-1]))
        orientation = sign(dot(baseline, target))
        a[k] = scaled(orientation * sign(target[k]) * d, v)
        w.append(tuple(Q(orientation * sign(vj)) for vj in target))
        states.append(plus(plus(u, apply(a, columns[-1])), w[-1]))
        active.append(k)
    assert replay(policy, a, w, d) == states
    assert norm(states[-1]) >= 1 + n*d**n + (2 if d >= 1 else 1)*d**(n-1)
    return tuple(a), w, states


def conjugate(policy, delta, order, signs, candidates, target):
    """Convert a signed-coordinate witness into the original coordinates."""
    n = len(order)

    def original(v):
        return tuple(signs[order.index(j)] * v[order.index(j)] for j in range(n))

    def convert(a):
        return tuple(scaled(signs[order.index(j)], original(a[order.index(j)]))
                     for j in range(n))

    best = None
    for a, w in candidates:
        A = convert(a)
        W = [original(v) for v in w]
        states = replay(policy, A, W, delta)
        if best is None or norm(states[-1]) > norm(best[2][-1]):
            best = A, W, states
    assert best is not None and norm(best[2][-1]) >= target
    return best


def start(policy, n, desired=None):
    u0 = tuple(map(Q, policy(((Q(0),)*n,))))
    order = tuple(sorted(range(n), key=lambda j: -abs(u0[j])))
    signs = tuple(sign(u0[j]) for j in order)
    initial = tuple(abs(u0[j]) for j in order)
    state = desired if desired is not None else tuple(a + 1 for a in initial)
    w0 = minus(state, initial)
    assert norm(w0) <= 1
    return order, signs, initial, state, w0


def plane_attack(delta, policy):
    d = Q(delta)
    assert d > 0
    order, signs, _, x, w0 = start(policy, 2)
    a, b = x
    row = (d, -d) if d*(a-b) <= 1 else (d*b/a, -d)
    gap = 1 - abs(dot(row, x))
    assert gap >= 0
    candidates = []
    for s, line, kick in product((-1, 1), repeat=3):
        A = (scaled(line, row), (-s*d, -s*d))
        w = [w0, (s*gap - dot(A[0], x), Q(-s)), (Q(kick), Q(0))]
        candidates.append((A, w))
    return conjugate(policy, d, order, signs, candidates, 1 + 2*d + 2*d*d)


def strict_first_attack(delta, policy):
    """Witness a strict excess for any first action outside (1.7)."""
    d = Q(delta)
    assert d >= 0
    order, signs, _, x, w0 = start(policy, 2)
    s, t = x
    target = 1+2*d+2*d*d
    assert (s > 1 and
            (t > 1 or s-1 > 2*d or 3*d*s > 1+d)), "Optimal first action"
    if not d:
        zeros = (Q(0), Q(0))
        cases = [((zeros, zeros), [w0])]
    elif s+t > 2+2*d:
        cases = [(((z*d, z*d), (0, 0)), [w0, (z, 0)]) for z in (-1, 1)]
    elif 2*d < 1 and t > 1:
        result = plane_attack(d, policy)
        assert norm(result[-1][-1]) > target
        return result
    else:
        if 2*d >= 1:
            a = t/s
        else:
            # Stay inside (1/s, 1) and no farther left than the vertex.
            assert t == 1 and 3*d*s > 1+d
            a = max((1+1/s)/2, (1+d*(s+1))/(4*d*s))
            assert 1/s < a < 1
        cases = []
        for z, flip, kick in product((-1, 1), repeat=3):
            row = (d*(z*(1-a)+flip*a), -d*flip)
            center = z*(1+d*(1-a)*s-d*abs(a*s-t))
            w1 = (center-dot(row, x), -z)
            cases.append(((row, (-z*d, -z*d)), [w0, w1, (kick, 0)]))
    result = conjugate(policy, d, order, signs, cases, target)
    assert norm(result[-1][-1]) > target
    return result


def unit(j, n=3):
    return tuple(Q(i == j) for i in range(n))


def three_attack(delta, policy):
    """Four cases cover arbitrary first inputs. Returns fixed plant, noise and states."""
    d = Q(delta)
    assert d > 0
    order, signs, sizes, _, _ = start(policy, 3)
    count = sum(v > 2 for v in sizes)
    target = 1 + 8*d**3 + (2 if d >= 1 else 1)*d**2 + d
    if count == 3 or (count == 2 and sizes[0]-sizes[1] > 2):
        result = successive_rows(3, d, policy)
        assert norm(result[2][-1]) >= target
        return "large sum", result
    zero = (Q(0),) * 3
    ones = (Q(1),) * 3
    if count == 0:
        x = ones
    elif count == 1:
        x = (sizes[0]+1, Q(1), Q(1))
    else:
        x = (sizes[1]+1, sizes[1]+1, Q(1))
    w0 = minus(x, sizes)
    x_original = tuple(signs[order.index(j)] * x[order.index(j)] for j in range(3))
    u_actual = policy((zero, x_original))
    u = tuple(Q(u_actual[j])*s for j, s in zip(order, signs, strict=True))
    result = []

    def add_pair(A, j, center, v, w1):
        assert all(dot(z, v) == 0 for z in (x, x2))
        for s, h, k in product((-1, 1), repeat=3):
            matrix = list(A)
            matrix[j] = plus(center, scaled(d*s, v))
            w2 = tuple(Q(h*sign(z)) for z in v)
            result.append((matrix, [w0, w1, w2, scaled(Q(k), unit(j))]))

    if count == 0:
        kind = "simplex"
        k, l, m = sorted(range(3), key=lambda i: -u[i])
        s = 1
        if u[k]-u[l] < u[l]-u[m]:
            k, m, s = m, k, -1
        w1 = tuple(Q(s if j == k else -s) for j in range(3))
        x2 = plus(u, tuple(s*(3*d+1) if i == k else -s*(d+1) for i in range(3)))
        alpha = (x2[l]-x2[m])/(x2[k]-x2[m])
        mixture = plus(scaled(alpha, unit(k)), scaled(1-alpha, unit(m)))
        v = minus(unit(l), mixture)
        def row(p):
            return scaled(s*d, minus(scaled(2, p), ones))
        for held, active in ((l, m), (m, l)):
            a = [zero]*3
            a[k] = scaled(s*d, ones)
            a[active] = row(unit(k))
            center = row(scaled(Q(1, 2), plus(unit(l), mixture)))
            add_pair(a, held, center, v, w1)
    elif count == 1:
        kind = "one large input"
        s = sign((u[1]+u[2])/2-u[0]/x[0])
        k, l = sorted((1, 2), key=lambda j: -s*u[j])
        w1 = scaled(Q(s), minus(unit(k), unit(l)))
        x2 = plus(plus(u, w1), scaled(s*d, minus(scaled(sum(x), unit(k)),
                                                scaled(x[0], unit(l)))))
        z = scaled(s, x2)
        t = z[0]/x[0]
        q = (t-z[l])/(z[k]-t)
        v = plus(plus(unit(l), scaled(q, unit(k))),
                 scaled(-(1+q)/x[0], unit(0)))
        for j in (k, l):
            a = [zero]*3
            a[k] = scaled(s*d, ones)
            a[l] = scaled(s*d, minus(scaled(2, unit(j)), ones))
            add_pair(a, 0, zero, v, w1)
    else:
        kind = "two equal large coordinates"
        s = sign(u[0]-u[1])
        w1 = (Q(s), Q(-s), Q(0))
        x2 = plus(u, (s*(1+d*sum(x)), -s*(1+d), Q(0)))
        v = normal([x, x2], 3)
        margin = tuple(1-abs(z) for z in v)
        assert dot(margin, x) >= 1
        center = scaled(-s*d/dot(margin, x), margin)
        _, pair = largest_minor([x, x2], 3)
        q = scaled(1/x[0], cofactor([x], pair, 3))
        for h in (-1, 1):
            a = [scaled(s*d, ones), zero, scaled(h*d, q)]
            add_pair(a, 1, center, v, w1)
    return kind, conjugate(policy, d, order, signs, result, target)

def third_value(n, delta):
    if n < 2 or delta < 0:
        raise ValueError("Expected n>=2 and nonnegative radius")
    d = Q(delta)
    p = min(d, Q(1), (1+d)/4)
    extra = p*(1+d-2*p) if n % 2 else d
    return 1 + (n-1)*d*(1+n*d) + extra


def third_attack(n, delta, policy):
    """Exact three-step lower construction in all dimensions n>=2."""
    d = Q(delta)
    assert n >= 2 and d > 0
    order, signs, sizes, s, w0 = start(policy, n)
    q = sum(s)-n
    ones = (Q(1),)*n
    # The first coordinate is maximal after ordering.
    if (n-1)*d*q >= 1:
        kind = "outward"
        r = Q(0)
        others = []
        for z in s[1:]:
            others.append(-d*sign(r))
            r += others[-1]*z
        v = (-r/s[0], *others)
        assert norm(v) == d and dot(v, s) == 0
        center = y = Q(0)
    elif n % 2 == 0:
        kind = "even"
        v = tuple(d*(-1)**i for i in range(n))
        center = Q(0)
        y = 1-abs(dot(v, s))
    else:
        kind = "odd"
        others = tuple(d*(-1)**i for i in range(n-1))
        others = scaled(-sign(dot(others, s[1:])), others)
        b = min(d, Q(1), (1+d)/4, 1/s[0])
        v = (b, *others)
        center = d-b
        y = center*s[0]+1-abs(dot(v, s))
    candidates = []
    for sig, side, last in product((-1, 1), repeat=3):
        first = plus(scaled(sig*center, unit(0, n)), scaled(side, v))
        matrix = (first, *(scaled(sig*d*sign(z), ones) for z in v[1:]))
        w1 = (sig*y-dot(first, s), *(sig*sign(z) for z in v[1:]))
        candidates.append((matrix, [w0, w1, scaled(last, unit(0, n))]))
    return kind, conjugate(policy, d, order, signs, candidates, third_value(n, d))


def grouped_attack(n, k, delta, policy, attack):
    """Apply a lower construction to a controller induced on block averages."""
    d = Q(delta)
    m = n//k
    assert m >= 1

    def average(x):
        return tuple(sum(x[i*m:(i+1)*m], Q(0))/m for i in range(k))

    def induced(small_history):
        large = [(Q(0),)*n]
        u = tuple(map(Q, policy(tuple(large))))
        for x in small_history[1:]:
            avg = average(u)
            reconstructed = tuple(x[i//m]+u[i]-avg[i//m] for i in range(k*m))
            large.append(reconstructed+u[k*m:])
            u = tuple(map(Q, policy(tuple(large))))
        return average(u)

    b, w, states = attack(m*d, induced)
    a = tuple(tuple(b[i//m][j//m]/m if max(i, j) < k*m else Q(0)
                    for j in range(n)) for i in range(n))
    noise = [tuple(y[j//m] if j < k*m else Q(0) for j in range(n)) for y in w]
    full = replay(policy, a, noise, d)
    assert [average(x) for x in full] == states
    assert norm(full[-1]) >= norm(states[-1])
    return a, noise, full
