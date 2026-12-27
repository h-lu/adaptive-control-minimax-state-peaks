"""A single rational index of the nine histories in Appendix E.

The original eight data tuples are defined in projections.cases. The ninth
uses the switch with distinct row choices in revision_checks. Build every
example from its prefix and the noises for its row center, then reconstruct
the noises for each fixed plant and call the actual online law.
"""
from fractions import Fraction as Q
from pathlib import Path

import plane
import projections as poly
from projections import ZERO, add, dot, norm, radius, scale, sub, text

ROOT = Path(__file__).resolve().parents[1]


def cases():
    yield from poly.cases()
    yield ("unequal", 3, Q(3, 2), ((Q(-1), Q(1, 2)), (Q(4, 3),)*2, (Q(1), Q(-5))),
           (-Q(1, 2), Q(3, 4)), (Q(1, 16), -Q(1, 32)), (Q(-1), Q(-1)),
           None, ((Q(0), Q(-1)), None))


def fixed_plant(D, law, matrix, states, actions):
    assert all(norm(row) <= D for row in matrix)
    noises = [sub(t, add(plane.apply(matrix, x), u))
              for x, u, t in zip(states[:-1], actions, states[1:], strict=True)]
    assert all(norm(w) <= 1 for w in noises)
    for bounded in (False, True):
        control = plane.Controller(D, law, bounded=bounded)
        state = ZERO
        for w, u, target in zip(noises, actions, states[1:], strict=True):
            chosen = control.act(state)
            assert chosen == u
            state = add(plane.apply(matrix, state), chosen, w)
            assert state == target
    print(" fixed A", *map(text, matrix), "w", *map(text, noises))


def endpoint(prefix, chosen):
    assert chosen == (Q(-1), Q(1, 2))
    for bounded in (False, True):
        control = plane.Controller(Q(2), bounded=bounded)
        assert control.policy == "large"
        assert [control.act(x) for x in (ZERO, *prefix)] == [ZERO]*3
        assert control.phase != "functional"


def example(case):
    name, domain, D, prefix, p, d, second, preceding, last = case
    q = 1/D
    law = "large" if domain == 4 else "intermediate"
    states, actions = [ZERO, *prefix], [ZERO]*len(prefix)
    full = poly.box(), poly.box()
    for u, v in zip(prefix[:-1], prefix[1:], strict=True):
        full = poly.observation(full, scale(D, u), v)
    short = poly.observation((poly.box(), poly.box()), scale(D, prefix[-2]), prefix[-1])
    radii = tuple(radius(row, prefix[-1]) for row in short)
    keep = tuple(t > 2+2*D for t in radii)
    assert keep == (name == "unequal", False)
    rows = tuple(full[i] if keep[i] else short[i] for i in range(2))
    selected = tuple(radius(row, prefix[-1]) for row in rows)
    center = p, second

    def step(polygons, noise):
        state = states[-1]
        action = poly.action(polygons, state, D)
        actions.append(action)
        target = add(poly.transition(center, state, action, D), noise)
        assert norm(target) > 1
        states.append(target)
        return poly.observation(polygons, scale(D, state), sub(target, action))

    if preceding is not None:
        rows = step(rows, preceding)
    z, v = scale(D, states[-2]), states[-1]
    survivors = step(rows, last[0])
    x = scale(q, states[-1])
    g, r, s = (abs(dot(d, L)) for L in (z, v, x))
    step(survivors, (1-D*D*s, Q(0)) if last[1] is None else last[1])
    if name != "unequal":
        old = poly.pairs(*case[1:])
        assert old == (rows, survivors, z, v, x, states[-1], actions)
    if name == "endpoint":
        endpoint(prefix, actions[2])
    print(f"{name} D {D} domain {domain} one-strip {text(radii)} retained {text(selected)}")
    print(" states", *map(text, states), "controls", *map(text, actions))
    for eps in (-1, 1):
        matrix = scale(D, add(p, scale(eps, d))), scale(D, second)
        fixed_plant(D, law, matrix, states, actions)

    omega, other, E = poly.row_bounds(0, rows, survivors, p, x, v, q, r, s)
    _, _, E2 = poly.row_bounds(1, rows, survivors, second, x, v, q, Q(0), Q(0))
    om, F, G = dot(omega, v), abs(dot(E, x)), abs(dot(E2, x))
    limits = []
    for L in (v, x):
        beta, h, W = poly.bounds(domain, rows, p, d, z, v, L)
        actual = (radius(rows[0], L), radius(rows[1], L),
                  max(abs(dot(sub(p, f), L))/2 for f in rows[0]))
        assert all(a <= min(b, c) == t for a, b, c, t in zip(actual, h, W, beta, strict=True))
        print(" L", text(L), "actual", text(actual), "h", text(h), "W", text(W))
        limits.append((beta, h, W))
    (bv, hv, wv), (bx, hx, wx) = limits
    assert abs(x[0]) <= q-3*r/2+om <= q-3*r/2+bv[2]
    assert abs(dot(omega, x)) <= bx[2] and abs(dot(other, x)) <= bx[0]
    assert F <= bx[2] and G <= bx[1]
    if name == "unequal":
        assert radii == (6, 0) and selected == (Q(23, 9), 0) and len(rows[1]) == 1
        assert wv[1] == wx[1] == 0 and hv[1] == 6 and hx[1] == Q(5, 36)
    if name == "interior":
        assert wv[2] < hv[2]
    if name in ("switch", "unequal"):
        assert hv[2] < wv[2]
    a, b = map(abs, d)
    margin = q*(2+(2-a-b)*q)-a*(F-3*s/2)-b*G
    assert margin >= 0 and abs(D*dot(d, states[-1])) <= 2*D+2*D**2
    print(" g,r,s", text((g, r, s)), "omega V", om, "F,G", text((F, G)), "E.7 margin", margin)
    return [name, str(domain), str(D), text(v), str(om), str(hv[2]), str(wv[2])]


def main():
    data = [example(case) for case in cases()]
    manuscript = (ROOT/"paper/terminal.tex").read_text(encoding="ascii")
    block = manuscript.split(r"History & Domain & $D$")[1].split(r"\bottomrule")[0]
    printed = [[field.strip(" $") for field in line.removesuffix(r"\\").split("&")]
               for line in block.splitlines() if line.endswith(r"\\") and "mathsf" not in line]
    assert len(data) == len({r[0] for r in data}) == 9 and printed == data
    print("Index matches all nine printed rows. The actual, h and W triples use order 1, 2, *.")
    print("One-strip and retained radii refer to the switch. L is V then X.")
    print("18 fixed plants, 36 replays. At D = 2 both storage modes give u2 = (-1,1/2)")
    print("under Construction 5.1 and u2 = (0,0) under the default Construction 5.2.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    main()
