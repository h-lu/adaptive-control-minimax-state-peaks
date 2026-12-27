"""Short exact probes for the operative conventions in the proofs.

These use the same entry points as the large certificates but do not call
a complete tree traversal. Assertions are required. No external packages.
"""
from fractions import Fraction as Q
from itertools import combinations, product
import inspect
import sys

import boxes
import exact_poly
import plane
import sections


def vertices(d, samples):
    """Intersect pairs of supporting lines independently of polygon clipping."""
    constraints = [(i, j, Q(d)) for i, j in [(1, 0), (-1, 0), (0, 1), (0, -1)]]
    for (x, y), value in samples:
        constraints += [(x, y, value+1), (-x, -y, 1-value)]
    result = set()
    for (a, b, c), (p, q, r) in combinations(constraints, 2):
        den = a*q-b*p
        if den:
            x, y = Q(c*q-b*r, den), Q(a*r-c*p, den)
            if all(i*x+j*y <= k for i, j, k in constraints):
                result.add((x, y))
    assert result
    return result


def coordinate_action(polygon, state):
    return -sum(v*(max(axis)+min(axis))/2
                for v, axis in zip(state, zip(*polygon), strict=True))


def feedback():
    d = Q(5, 4)
    old, matrix, noise = plane.coefficient_witness(d, d)
    assert old[4][0] == -Q(853, 128)
    # An extra zero transition at rest delays the same trigger. Conjugating
    # the system and transforming all disturbances tests the other signs.
    count = 0
    for delay, order, signs in product((0, 1, 4), ((0, 1), (1, 0)), product((-1, 1), repeat=2)):
        def change(v):
            return tuple(s*v[j] for s, j in zip(signs, order, strict=True))

        plant = [plane.scaled(signs[i], change(matrix[order[i]])) for i in range(2)]
        controller = plane.Controller(d)
        data = [[], []]
        state = plane.ZERO
        shifts = []
        for k, w in enumerate([plane.ZERO]*delay + [change(v) for v in noise]):
            action = controller.act(state)
            raw = []
            for i in range(2):
                polygon = vertices(d, data[i])
                assert set(controller.rows[i]) == polygon
                raw.append(coordinate_action(polygon, state))
            difference = plane.minus(action, raw)
            if difference != plane.ZERO:
                shifts.append((k, difference))
            obs = plane.plus(plane.apply(plant, state), w)
            for i in range(2):
                data[i].append((state, obs[i]))
            state = plane.plus(action, obs)
        assert shifts == [(delay+2, change((-d/5, Q(0))))]
        assert state == change((-Q(813, 128), 0))
        count += 1

    # The actual action and a hypothetical uncorrected action give different
    # inferred observations on the same *observed* history.
    first, second, third = (Q(1), Q(1)), (Q(7, 8), Q(7, 2)), (Q(129, 32), Q(-1))
    actual = vertices(d, [(first, second[0]), (second, third[0]+d/5)])
    guessed = vertices(d, [(first, second[0]), (second, third[0])])
    assert coordinate_action(actual, third) == Q(15, 16)
    assert actual != guessed and coordinate_action(guessed, third) != Q(15, 16)
    print(f"Correction: {count} signed paths, at times 2, 3, 6. One component per path.")
    print("Untransformed path: x_3=(129/32,-1), u_{3,1}=15/16, fourth norm 813/128.")

    for k in (5, 50, 125):
        eps = Q(1, 2**k)
        history, _, _ = plane.passive_witness(d, eps)
        tri = vertices(d, [(history[1], Q(1))])
        assert tri == {(-d, d), (d, -d), (d, d)}
        assert plane.midpoint(tri, history[2]) == d-2*d*d*eps
    assert len(vertices(d, [(plane.ZERO, Q(1))])) == 4
    print("Positive epsilon gives three vertices, zero gives four. Three exact fourth-state tests.")

    for d, policy in ((Q(4, 3), "intermediate"), (Q(7, 4), "intermediate"),
                      (Q(2), "large"), (Q(6), "large")):
        assert set(plane.simulate(d, policy, plane.NULL, [plane.ZERO]*12)[1]) <= {"zero", "restart"}
    for sign in (-1, 1):
        v = (Q(2*sign), Q(2*sign))
        nominal, branch = plane.initial_action(Q(2), (Q(1), Q(3, 4)), v)
        assert branch == "split"
        assert plane.apply(nominal, v) == plane.scaled(Q(3*sign, 2), v)
    print("Waiting: four zero histories. The scalar gains include -3/4 and 3/4.")


def horizon():
    # For n=2, D=64 the threshold K/D is 1/2 and eta D = 8.
    d, K = Q(64), Q(32)
    rho = 1+K/d
    cap = 1+2*d+2*d*d
    # Deviating on the all-zero history only at the final action is safe
    # through x_9. With x_9 = cap e_1, the first row is still unrestricted.
    assert vertices(d, [(plane.ZERO, Q(0))]*8 + [(plane.ZERO, Q(1))]) == vertices(d, [])
    assert 1+d*cap > rho*cap
    assert Q(5, 4)*rho == Q(15, 8)
    x1 = (Q(1), Q(0))  # w_0 = (-7/8,0), w_1 = 0, A_11 = 1, u_1 = 0
    assert 1 == rho*Q(5, 4)-Q(7, 8) and 1 >= K/d
    full = vertices(d, [(x1, Q(1))])
    divided = vertices(d, [(plane.scaled(1/rho, x1), 1/rho)])
    assert plane.interval(full, x1) == (0, 2)
    assert plane.interval(divided, x1) == (1-rho, 1+rho)
    assert plane.interval(vertices(d, []), x1) == (-d, d)
    assert 1 <= d/8 < d
    # A signed restart is always legal when both components are small.
    for first, state in product(product((-1, Q(1, 3), 0), repeat=2),
                                product((-Q(1, 4), Q(1, 4), 0), repeat=2)):
        signed = tuple(abs(z) if u >= 0 else -abs(z) for z, u in zip(state, first))
        assert plane.norm(plane.minus(signed, first)) <= 1
    print("Value versus prefix at D=64: 1+D P > (1+32/D)P.")
    print("Switch example: retained, divided and empty data give [0,2], [-1/2,5/2], [-64,64].")


def projection():
    # Check the shift in Appendix G in a second group, with nonzero old
    # increment, control, known image and new image. Indices here start at 0.
    n, t, s = 32, 16, 17
    d, h = Q(2), 8
    scale = h*d/(2*n)
    def vector(entries):
        return tuple(Q(entries.get(i, 0)) for i in range(n))

    def project(offset, v):
        return (Q(0),)*offset + v[offset:]

    def add(*items):
        return tuple(map(sum, zip(*items, strict=True)))

    def old(v):
        return vector({0:v[0]/2, 18:v[0]})

    x = vector({0:2, t:3, s:4})
    u = vector({2:4, 16:1, 19:2, 20:-1})
    r = x[s]
    known = vector({t:3, 19:6})
    assert r == 4 and scale*r == 1
    shift = plane.scaled(1/(scale*r), project(t, add(old(x), u, plane.scaled(scale, known))))
    assert shift == vector({16:Q(7, 4), 18:2, 19:Q(7, 2), 20:-1})
    for sign in (1, -1):
        col = vector({t:sign, 17:1, 21:-sign})
        image = add(known, plane.scaled(r, col))
        successor = add(old(x), u, plane.scaled(scale, image))
        assert project(s+1, successor) == plane.scaled(scale*r, project(s+1, add(col, shift)))
    print("Completion: the projected shift identity holds for both new images in a 32D example.")

def observe(fn, *args):
    """Read locals and visit counts without substituting an arithmetic test."""
    start = inspect.getsourcelines(fn)[1]
    rows = inspect.getsourcelines(fn)[0]
    seen = []
    output = {}

    def observer(frame, event, value):
        if frame.f_code is not fn.__code__:
            return None
        if event == "line":
            seen.append(rows[frame.f_lineno-start].strip())
        elif event == "return":
            output.update(frame.f_locals)
        return observer

    original = sys.gettrace()
    try:
        sys.settrace(observer)
        result = fn(*args)
    finally:
        sys.settrace(original)
    return result, output, seen


def rational_boxes():
    d, q = Q(4, 3), Q(3, 4)
    p = 1+2*d*(1+d)
    end = d*p
    for e, s, passes, m, n in [
        (Q(1), Q(3, 4), 0, Q(4, 3), Q(19, 12)),
        (Q(1), Q(1), 0, Q(4, 3), Q(4, 3)),
        (Q(1, 2), Q(1), 0, Q(28, 9), Q(56, 9)),
        (Q(4, 5), Q(6, 5), 2, Q(992, 639), Q(4321, 1917)),
        (Q(1, 2), Q(6, 5), 2, Q(271, 90), Q(271, 45)),
    ]:
        point = tuple((u, u) for u in (Q(1), e, s, Q(1)))
        _, env, seen = observe(boxes.high, point)
        assert (env["M"], env["N"]) == (m, n)
        assert seen.count("z = h-(s-1)/M") == passes
        assert seen.count("N = min(N, (1+M-s)/(2*e-1))") == int(2*e > 1)
    assert boxes.high(((Q(0), Q(0)),)*4) == "small"
    print("B.2: both loop guards, strict N test, two-pass refresh and zero divisors.")

    top = (end, end, p, p, Q(1))
    for m, n, t in product((0, 1), (0, 2), (0, 4)):
        cell = tuple(zip((Q(m), Q(n), Q(0), Q(t), Q(".64")), top, strict=True))
        result, env, _ = observe(boxes.low, cell, True)
        assert result is None and (env["m"], env["n"], env["t"]) == (m, n, t)
        candidates = [Q(2)]
        if t:
            candidates.append((q+2+2*d)/t)
        if t*m*n:
            candidates.append(q/t+(1+env["J"]-t)*(Q(1, n)+env["S"]/(t*m))/2)
        assert env["r"] == min(candidates)
        assert ("offset" in env) == bool(n)
        if (m, n, t) == (0, 2, 4):
            wrong = q/t+(1+env["J"]-t)/(2*n)
            assert wrong == Q(143, 144) < env["r"] == Q(65, 48)
    print("B.5: all 8 zero patterns. m=0,n=2,t=4 gives 65/48, not a truncated 143/144.")

    # Follow the original boxes containing the rational example. The m,n,s,t,a
    # coordinates are D,D,c,1+2D,1 for D=5/4. Always split the uncontracted box.
    point = Q(5, 4), Q(5, 4), Q(7, 8), Q(7, 2), Q(1)
    cell = tuple(zip((Q(0),)*4 + (Q(".64"),), top, strict=True))
    for depth in range(126):
        assert all(l <= v <= h for (l, h), v in zip(cell, point, strict=True))
        result = boxes.low_extended(cell)
        if result is not None:
            break
        sizes = [(h-l)*w for (l, h), w in zip(cell, (4, 4, 3, 4, 25), strict=True)]
        j = sizes.index(max(sizes))
        l, h = cell[j]
        mid = (l+h)/2
        cell = cell[:j] + (((l, mid) if point[j] <= mid else (mid, h)),) + cell[j+1:]
    assert depth == 33 and result == "correction"
    _, env, _ = observe(boxes.low, cell, True)
    assert env["n"] == Q(65, 54) and env["bound"] == Q(344369, 81920)
    print("B.5: D=5/4 path closes by correction at depth 33, J'=344369/81920.")


def tied_edges():
    # Sorting the monomial keys compares the last vertex first. Recover
    # exponents independently by enumeration in the FORWARD vertex order.
    vectors = [a for a in product(range(5), repeat=5) if sum(a) == 4]
    enc = {sum(i*16**j for j, i in enumerate(e)): e for e in vectors}
    assert set(enc) == exact_poly.degree4(5) and len(enc) == 70
    assert [enc[i] for i in sorted(enc)] == sorted(vectors, key=lambda e:e[::-1])
    for low, a in enc.items():
        nonzero = tuple(i for i, x in enumerate(a) if x)
        fallback = nonzero[:2] if len(nonzero) >= 2 else None
        assert sections.selected_edge((low,)) == fallback
        for high, b in enc.items():
            if a == b:
                expect = fallback
            else:
                diff = [x-y for x, y in zip(a, b)]
                expect = (min(i for i, d in enumerate(diff) if d == max(diff)),
                          min(i for i, d in enumerate(diff) if d == min(diff)))
            assert sections.selected_edge((low, high)) == expect

    # Four distinct equal-length unit directions give several longest edges.
    simplex = ((0, 0, 0, 0, 1),) + tuple(tuple(int(j == i) for j in range(4))+(1,)
                                            for i in range(4))
    assert exact_poly.bisect(simplex) == exact_poly.bisect(simplex, (1, 2))
    print("D.4: 70 degree-four vectors, 4900 ordered conflicts, 70 singletons and a longest-edge tie.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python without optimization.")
    feedback()
    horizon()
    projection()
    rational_boxes()
    tied_edges()
