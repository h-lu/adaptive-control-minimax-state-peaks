"""Exact rational controllers for the two-state constant-matrix problem.

Only the Python standard library is required. A row belief is a closed
convex polygon, possibly a point or a segment. On-line controllers see
states only. They learn the previous observation by subtracting their
own previous action.
"""
from fractions import Fraction as Q
from itertools import product

ZERO = (Q(0), Q(0))
NULL = (ZERO, ZERO)


def plus(x, y):
    return tuple(a + b for a, b in zip(x, y, strict=True))


def scaled(c, x):
    return tuple(c * a for a in x)


def minus(x, y):
    return plus(x, scaled(-1, y))


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def norm(x):
    return max(map(abs, x))


def apply(matrix, x):
    return tuple(dot(row, x) for row in matrix)


def box(d):
    d = Q(d)
    if d < 0:
        raise ValueError("Negative uncertainty")
    if not d:
        return [ZERO]
    return [(d, d), (-d, d), (-d, -d), (d, -d)]


def cut(vertices, x, b):
    """Intersect the polygon with row dot x <= b, without tolerances."""
    result = []
    for p, q in zip(vertices, vertices[1:] + vertices[:1], strict=True):
        a = dot(p, x) - b
        c = dot(q, x) - b
        if a <= 0:
            result.append(p)
        if a * c < 0:
            result.append(plus(p, scaled(Q(a, a - c), minus(q, p))))
    return list(dict.fromkeys(result))


def sliced(vertices, x, left, right):
    """Intersect a polygon with a closed strip, allowing zero width."""
    result = cut(cut(vertices, x, right), scaled(-1, x), -left)
    if not result:
        raise ValueError("Inconsistent history")
    return result


def slab(vertices, x, y):
    return sliced(vertices, x, y-1, y+1)


def rectangle(vertices):
    (left, right), (bottom, top) = [(min(v), max(v)) for v in zip(*vertices)]
    return list(dict.fromkeys(((left, bottom), (right, bottom),
                               (right, top), (left, top))))


def interval(vertices, x):
    values = [dot(p, x) for p in vertices]
    return min(values), max(values)


def midpoint(vertices, x):
    lo, hi = interval(vertices, x)
    return (lo + hi) / 2


def coefficient_center(vertices):
    return tuple((min(column) + max(column)) / 2 for column in zip(*vertices))


def widths(row):
    return tuple(max(col)-min(col) for col in zip(*row))


def sign(x):
    return 1 if x >= 0 else -1


def certify_translation(rows, nominal, d):
    for i, polygon in enumerate(rows):
        assert all(norm(minus(a, nominal[i])) <= d for a in polygon)


def correction(d, previous, state, earlier, rows):
    """Return the correction to the prediction, computed before the observation."""
    if 2*d**3 <= d*d+d+1:
        return ZERO
    for i in (0, 1):
        j = 1-i
        s, t = abs(state[i]), abs(state[j])
        m, n = d*abs(previous[i]), d*abs(previous[j])
        orient = state[i]*state[j]*previous[j]
        if (orient*previous[i] <= 0 or s > Q("1.4") or not 3 <= t <= 4
                or m*t < n*s or max(widths(rows[j])) > Q(".32")*d):
            continue
        support = dot(widths(earlier[i]), tuple(map(abs, previous)))/2
        bound = Q(".20")+(1+support-s)*t/(2*n)
        if bound > Q("4.466"):
            continue
        linear, square = Q(".812")+bound+Q(".53")*s, m*t/n
        vertex = min(Q(1), max(Q(0), linear/(2*square)))
        if vertex*(linear-square*vertex) > Q("3.5"):
            continue
        return tuple(sign(orient)*d/5 if i == k else Q(0) for k in (0, 1))
    return ZERO


def initial_action(d, previous, x):
    """Choose a switch or a scalar correction at the first departure.

    A matrix return value is in the original units of A. None requests
    immediate centering on the most recent observation.
    """
    z = scaled(d, previous)
    k = 0 if abs(z[0]) >= abs(z[1]) else 1
    M = abs(z[k])
    delta = M-abs(z[1-k])
    if sum(map(abs, x)) > 2+2*d:
        return None, "large sum"
    if M <= 1:
        return NULL, "short zero"
    theta = x[k]/z[k]
    if delta >= 1:
        mode = "pivot"
    elif M <= 2:
        small = min(map(abs, x))
        if x[0]*x[1]*z[0]*z[1] <= 0 or small <= 1-delta:
            return NULL, "split zero"
        theta *= 1-(1-delta)/small
        mode = "split"
    elif norm(x) <= sum(map(abs, z))-1:
        return None, "capped"
    else:
        return NULL, "long zero"
    gain = max(Q(-1), min(Q(1), theta))
    if not gain:
        return NULL, mode
    nominal = tuple(tuple(d*gain*xi/x[k] if j == k else Q(0) for j in range(2))
                    for xi in x)
    assert apply(nominal, x) == scaled(d*gain, x)
    return nominal, mode


def first_radius(delta):
    """Half-length of the two segments of optimal first actions in (1.7)."""
    d = Q(delta)
    if d < 0:
        raise ValueError("Negative uncertainty")
    if not d or 2*d >= 1:
        return Q(0)
    return min(2*d, (1-2*d)/(3*d))


class Controller:
    """One instance per trajectory. Call act(x_t) starting with x_0.

    The default chooses the optimal law. At overlapping endpoints it
    uses the smaller-parameter law at 4/3 and the larger one at 2.
    Set bounded=True for the finite storage variant in Section 3.
    With the default law, initial may be any first action in (1.7).
    """

    def __init__(self, delta, policy="optimal", *, bounded=False, initial=ZERO):
        self.bounded = bounded
        self.strips = [[], []]
        self.offset = list(NULL)
        self.delta = Q(delta)
        if self.delta < 0:
            raise ValueError("Negative uncertainty")
        self.initial = tuple(map(Q, initial))
        if (len(self.initial) != 2 or all(self.initial)
                or norm(self.initial) > first_radius(self.delta)):
            raise ValueError("First action outside the optimal set")
        if policy != "optimal" and self.initial != ZERO:
            raise ValueError("Use the optimal policy to specify the first action")
        if policy == "optimal":
            policy = ("corrected" if self.delta <= Q(4, 3) else
                      "intermediate" if self.delta < 2 else "large")
        if policy not in ("coefficients", "corrected", "functional", "large",
                          "intermediate"):
            raise ValueError(policy)
        if policy == "corrected" and self.delta > Q(4, 3):
            raise ValueError("The corrected controller requires D <= 4/3")
        if policy == "large" and self.delta < 2:
            raise ValueError("The large-parameter law requires D >= 2")
        if policy == "intermediate" and not Q(4, 3) <= self.delta <= 2:
            raise ValueError("The intermediate controller requires 4/3 <= D <= 2")
        self.policy = policy
        self.rows = [box(self.delta), box(self.delta)]
        self.previous = None
        self.action = ZERO
        self.nominal = NULL
        self.phase = "initial"
        self.corrected = False
        self.mode = policy

    def update_rows(self, z, y):
        """Observe y on z. Only bounded mode forgets old strips here."""
        if not self.bounded:
            self.rows = [slab(row, z, y[i]) for i, row in enumerate(self.rows)]
            return
        coefficient = self.policy in ("coefficients", "corrected")
        centered = self.policy == "functional" or self.phase == "functional"
        updated = []
        for i, row in enumerate(self.rows):
            lo, hi = y[i]-1, y[i]+1
            if centered:
                left, right = interval(row, z)
                lo, hi = max(lo, left), min(hi, right)
            strips = self.strips[i]+[(z, lo, hi)]
            limit = 3 if centered else 2
            if coefficient and 2*self.delta < 1:
                limit = 1
            self.strips[i] = strips[-limit:]
            if coefficient:
                polygon = rectangle(row)
            else:
                polygon = [plus(point, self.offset[i]) for point in box(self.delta)]
            for x, left, right in self.strips[i]:
                polygon = sliced(polygon, x, left, right)
            assert len(polygon) <= 4+2*len(self.strips[i])
            updated.append(polygon)
        self.rows = updated

    def center(self, x):
        return tuple(midpoint(row, x) for row in self.rows)

    def select(self, x, z):
        """Retain one observation unless its radius exceeds the target."""
        d = self.delta
        keep = []
        y = minus(x, self.action)
        for i in range(2):
            prior = [plus(p, self.nominal[i]) for p in box(d)]
            last = slab(prior, z, y[i])
            lo, hi = interval(last, x)
            keep.append(hi-lo > 2*d*(2+2*d))
            if not keep[-1]:
                self.rows[i] = last
                if self.bounded:
                    self.offset[i] = self.nominal[i]
                    self.strips[i] = self.strips[i][-1:]
        self.mode = "switch" if not any(keep) else "switch with history"
        self.phase = "functional"
        return self.center(x)

    def after_zero(self, x, z, audit):
        d = self.delta
        if self.phase == "functional":
            self.mode = "functional"
            return self.center(x)
        if self.phase == "translated":
            return self.select(x, z)
        assert self.action == ZERO
        if self.policy == "intermediate":
            if (norm(x) <= 1+1/(2*d) or sum(map(abs, x)) <= 2 or
                    (d*norm(z) <= 1 and sum(map(abs, x)) <= 2+2*d)):
                self.mode = "zero"
                return ZERO
            return self.select(x, z)
        assert norm(z) <= 1
        G, self.mode = initial_action(d, z, x)
        if G is None:
            self.phase = "functional"
            return self.center(x)
        self.phase = "translated"
        self.nominal = G
        if audit:
            certify_translation(self.rows, self.nominal, d)
        return apply(G, x)

    def act(self, state, audit=True):
        x = tuple(map(Q, state))
        d = self.delta
        z = self.previous
        earlier = self.rows
        if z is not None:
            y = minus(x, self.action)
            self.update_rows(z, y)
        elif x != ZERO:
            raise ValueError("Initial state must be zero")
        else:
            z = ZERO

        if self.policy in ("coefficients", "corrected"):
            self.nominal = tuple(map(coefficient_center, self.rows))
            prediction = apply(self.nominal, x)
            self.mode = "coefficients"
            if self.policy == "corrected" and not self.corrected:
                shift = correction(d, z, x, earlier, self.rows)
                if shift != ZERO:
                    self.corrected = True
                    self.mode = "one correction"
                    prediction = plus(prediction, shift)
        elif self.policy == "functional":
            self.mode = "functional"
            prediction = self.center(x)
        elif norm(x) <= 1 and (self.policy == "large" or self.phase == "functional"):
            self.mode = "restart" if self.phase != "initial" else "zero"
            self.phase = "initial"
            self.nominal = NULL
            self.offset = list(NULL)
            self.strips = [[], []]
            self.rows = [box(d), box(d)]
            prediction = ZERO
        else:
            prediction = self.after_zero(x, z, audit)

        if self.previous is None and self.initial != ZERO:
            prediction = scaled(-1, self.initial)
            self.mode = "initial action"

        if audit and (self.policy in ("corrected", "intermediate", "large") or
                      self.policy == "coefficients" and 2*d**3 <= d**2+d+1):
            cap = 2*d*d+2*d
            for k, row in enumerate(self.rows):
                assert all(abs(dot(a, x)-prediction[k]) <= cap for a in row)
                if self.policy in ("coefficients", "corrected"):
                    assert dot(widths(row), tuple(map(abs, x))) <= 2*cap
        self.previous = x
        self.action = scaled(-1, prediction)
        return self.action



def simulate(delta, policy, matrix, disturbances, *, bounded=False, initial=ZERO):
    """Replay a fixed matrix and a predetermined disturbance list."""
    d = Q(delta)
    matrix = tuple(tuple(map(Q, r)) for r in matrix)
    assert len(matrix) == 2 and all(len(row) == 2 and norm(row) <= d for row in matrix)
    controller = Controller(d, policy, bounded=bounded, initial=initial)
    state = ZERO
    history = [state]
    modes = []
    for w in disturbances:
        w = tuple(map(Q, w))
        assert norm(w) <= 1
        u = controller.act(state)
        modes.append(controller.mode)
        state = plus(plus(apply(matrix, state), u), w)
        history.append(state)
    return history, modes


def passive_witness(d, h):
    d, h = Q(d), Q(h)
    assert d > 0 and 0 < h < min(1, 1 / (2 * d), 1 / (2 * d * d))
    # Both row alternatives give the same observed prefix through x_3.
    runs = []
    for sigma in (-1, 1):
        a = (scaled(sigma, (d, -d)), (d, d))
        w = [(h, h), (Q(1), 1 - 4 * d * h),
             (-1 + (1 - sigma) * 2 * d * d * h, Q(1)), (Q(-sigma), Q(0))]
        history, _ = simulate(d, "functional", a, w)
        assert history[2] == (1, 1 - 2 * d * h)
        assert history[3] == (-1 - d + 4 * d * d * h, 1 + 2 * d - 2 * d * d * h)
        runs.append((history, a, w))
    assert runs[0][0][:4] == runs[1][0][:4]
    run = max(runs, key=lambda item: abs(item[0][4][0]))
    assert abs(run[0][4][0]) >= 1 + 2 * d + 3 * d * d - 6 * d**3 * h
    return run


def prescribed_corner_tests(d):
    for entries in product((-d, d), repeat=4):
        a = (entries[:2], entries[2:])
        for w in product(tuple(product((-1, 1), repeat=2)), repeat=3):
            yield a, w


def coefficient_witness(d, q):
    """A rational instance of the coefficient-center obstruction.

    The full symbolic maximizer in the paper can be irrational. The test
    takes any rational q satisfying the exact feasibility inequalities.
    """
    d, q = Q(d), Q(q)
    h = q/d
    length = 1+2*q
    c = (2*q-1)*length/(1+4*q)
    assert Q(1, 2) < q <= d and 0 < c <= 1
    rows = ((-d, d), (d, d-2*d*c/length))
    runs = []
    for i, row in enumerate(rows):
        matrix = row, (d, d)
        noise = [(h, h), (c-dot(row, (h, h)), Q(1)), (1, -1), (2*i-1, 0)]
        states, modes = simulate(d, "coefficients", matrix, noise)
        assert states[2] == (c, length)
        assert states[3] == (1+d*(length-c), -1)
        runs.append((states, matrix, noise))
    assert runs[0][0][:4] == runs[1][0][:4]
    attack = max(runs, key=lambda t: abs(t[0][4][0]))
    bound = 1+d+d*d*(length-c)+d*c/length
    assert abs(attack[0][4][0]) >= bound
    assert bound == 1+2*d+2*d*d+d*((4*q*q-2*q)*d-2*q-2)/(1+4*q)
    return attack
