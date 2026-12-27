"""Exact local checks for Appendix E, equations (E.13)–(E.19).

Reconstruct fixed plants, observed strips and actions by clipping polygons.
Compare actual evaluations with the two bounds separately. A trace of the
integer program checks both directions, even past an earlier acceptance.
No call to a covering driver or to numerical linear programming is needed.
"""
from fractions import Fraction as Q
from itertools import product
from math import ceil, floor
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import subprocess

HERE = Path(__file__).resolve().parent
N = 2**20
ZERO = (Q(0), Q(0))
UNIT = (Q(1), Q(1))
DPAIR = (Q(1, 16), -Q(1, 16))


def dot(x, y):
    return x[0]*y[0] + x[1]*y[1]


def cross(x, y):
    return x[0]*y[1] - x[1]*y[0]


def norm(x):
    return max(map(abs, x))


def scale(c, x):
    return (c*x[0], c*x[1])


def add(*xs):
    return tuple(map(sum, zip(*xs, strict=True)))


def sub(x, y):
    return add(x, scale(-1, y))


def half(x, y):
    return scale(Q(1, 2), sub(x, y))


def sign(x):
    return -1 if x < 0 else 1


def text(x):
    return "(" + ",".join(map(str, x)) + ")"


def box(caps=UNIT):
    x, y = caps
    return tuple(dict.fromkeys(((x, y), (-x, y), (-x, -y), (x, -y))))


def clip(polygon, z, t):
    # Walk the closed boundary, keeping the half-plane f z <= t.
    result = []
    for x, y in zip(polygon, polygon[1:]+polygon[:1], strict=True):
        r, s = dot(x, z)-t, dot(y, z)-t
        if r <= 0:
            result.append(x)
        if r*s < 0:
            result.append(add(x, scale(r/(r-s), sub(y, x))))
    assert result
    return tuple(dict.fromkeys(result))


def strip(polygon, z, c, e):
    assert e >= 0
    return clip(clip(polygon, z, c+e), scale(-1, z), e-c)


def ends(polygon, x):
    values = tuple(dot(f, x) for f in polygon)
    return min(values), max(values)


def midpoint(polygon, x):
    return sum(ends(polygon, x))/2


def radius(polygon, x):
    left, right = ends(polygon, x)
    return (right-left)/2


def maximum(polygon, x):
    return max(map(abs, ends(polygon, x)))


def observation(rows, z, c, e=Q(1)):
    return tuple(strip(P, z, v, e) for P, v in zip(rows, c, strict=True))


def centers(rows, v):
    return tuple(midpoint(P, v) for P in rows)


def action(rows, v, D):
    return scale(-D, centers(rows, v))


def transition(rows, x, u, D):
    return add(u, scale(D, tuple(dot(f, x) for f in rows)))


def slab(caps, z, m, x):
    # Centered support, evaluated by clipping, including a line or point.
    return maximum(strip(box(caps), z, Q(0), m), x)


def directed(start, caps, x, v, low, eps, extra=None):
    # The two coordinate eliminations and, when available, the determinant.
    triples = [(x[0], v[0], caps[1]), (x[1], v[1], caps[0])]
    if extra is not None:
        z, m = extra
        triples.append((cross(x, z), cross(v, z), m))
    for num, den, cap in triples:
        if den and eps*num*den <= 0:
            start = min(start, (cap*abs(cross(x, v))-low*abs(num))/abs(den))
    return start


def older(caps, L, z, magnitude, g):
    # W_i in domain 3. The unpaired bound uses BOTH signs for the
    # difference of two ordinary rows, including for positive g.
    def term(c, low, eps):
        return directed(dot(c, tuple(map(abs, L))), c, L, z, low, eps)

    low = magnitude - 1 + g
    usual = sum(term(UNIT, low, eps) for eps in (1, -1))
    paired = max(term(caps, low+g/2, eps)+term(UNIT, low, -eps)
                 for eps in (1, -1))
    return usual, paired


def bounds(domain, rows, p, d, z, v, L):
    """Return exact beta_i in order 1,2,* and both sets of bounds."""
    a, b = map(abs, d)
    g = abs(dot(d, z))
    m, n = (min(Q(1), (1+sum(map(abs, z))-abs(t))/2) for t in v)
    caps = Q(1)-a/2, Q(1)-b/2
    assert g <= m
    relaxed = (slab(UNIT, z, m, L), slab(UNIT, z, n, L),
               slab(caps, z, m-g/2, L))
    if domain == 3:
        w1, wc = older(caps, L, z, abs(v[0]), g)
        w2, _ = older(UNIT, L, z, abs(v[1]), Q(0))
    else:
        # Both sets are the full one-observation polygons.
        cut = observation((box(), box()), z, v)
        assert cut == rows
        w1, w2 = (radius(P, L) for P in cut)
        center = strip(box((1-a, 1-b)), z, v[0], 1-g)
        wc = max(abs(dot(sub(x, y), L)) for x, y in product(center, cut[0]))/2
    actual = (radius(rows[0], L), radius(rows[1], L),
              max(abs(dot(half(p, f), L)) for f in rows[0]))
    W = w1, w2, wc
    beta = tuple(map(min, relaxed, W))
    assert all(0 <= t <= bnd for t, bnd in zip(actual, beta, strict=True))
    return beta, relaxed, W


def pairs(domain, D, prefix, p, d, l, noise, last):
    """Choose a common continuation subject to the prescribed switch."""
    q = 1/D
    T = 2+2*D
    states = [ZERO]+list(prefix)
    actions = [ZERO]*len(prefix)
    # No earlier switch in the zero-input segment.
    def wait(z, v):
        return (norm(v) <= 1+q/2 or sum(map(abs, v)) <= 2 or
                (norm(z) <= 1 and sum(map(abs, v)) <= T))

    assert norm(states[1]) <= 1
    if domain == 4:
        assert D >= 2 and len(prefix) == 2
        assert sum(map(abs, states[-1])) > T and D*norm(states[-2]) < 2
    else:
        assert Q(4, 3) <= D <= 2
        for i in range(1, len(prefix)):
            assert wait(scale(D, states[i-1]), states[i])
        assert not wait(scale(D, states[-2]), states[-1])
    Z, V = scale(D, states[-2]), states[-1]
    selected = observation((box(), box()), Z, V)
    # Here selection (5.2) always uses one strip in each row.
    assert all(radius(P, V) <= T for P in selected)
    if noise is not None:
        assert domain == 3
        u = action(selected, V, D)
        actions.append(u)
        v = add(transition((p, l), V, u, D), noise)
        states.append(v)
        assert norm(v) > 1
        z = scale(D, V)
        rows = observation(selected, z, sub(v, u))
    else:
        z, v, rows = Z, V, selected
    if domain == 1:
        assert norm(z) <= 1
    if domain == 2:
        assert 1 <= norm(z) <= D
    if domain == 3:
        assert D <= norm(z) <= 3/(2-q)
    u = action(rows, v, D)
    actions.append(u)
    x = scale(q, add(transition((p, l), v, u, D), last[0]))
    state = scale(D, x)
    states.append(state)
    assert norm(state) > 1
    next_rows = observation(rows, v, scale(q, sub(state, u)), q)
    u = action(next_rows, state, D)
    actions.append(u)
    y = add(transition((p, l), state, u, D), last[1])
    states.append(y)
    assert norm(y) > 1
    for eps in (-1, 1):
        plant = add(p, scale(eps, d)), l
        assert all(norm(row) <= 1 for row in plant)
        # One matrix per realization, reverse noise and then integrate.
        w = [sub(t, transition(plant, s, u, D))
             for s, u, t in zip(states[:-1], actions, states[1:], strict=True)]
        assert all(norm(t) <= 1 for t in w), (D, eps, w)
        current = ZERO
        for u, e, target in zip(actions, w, states[1:], strict=True):
            current = add(transition(plant, current, u, D), e)
            assert current == target
    return rows, next_rows, z, v, x, y, actions


def cases():
    # name, domain, D, zero-input prefix, p, d, second row, centered
    # predecessor noise if j>t, and the two noises of the common center.
    up, down = (Q(0), Q(1)), (Q(0), -Q(1))
    for D, first, v in ((Q(7, 4), (Q(6, 7),)*2, (Q(5, 2), -Q(3, 2))),
                        (Q(2), UNIT, (Q(3), -Q(2)))):
        yield ("interior" if D < 2 else "endpoint", 2, D, (first, v),
               (Q(3, 4),)*2, DPAIR, (-Q(1, 4), -Q(3, 4)), None, (ZERO, down))
    yield ("collinear", 2, Q(7, 4), ((Q(6, 7),)*2, (Q(5, 2),)*2),
           (Q(3, 4),)*2, (Q(1, 16), Q(0)), UNIT, None, (ZERO, up))
    D = Q(3, 2)
    yield ("low", 1, D, ((Q(2, 3),)*2, (Q(21, 8), Q(5, 2))),
           (Q(7, 8),)*2, DPAIR, UNIT, None, (scale(Q(1, 2), up), up))
    yield ("switch", 3, D, (UNIT, (Q(4, 3),)*2, (Q(5, 2), Q(2))),
           (Q(3, 4), Q(1, 4)), DPAIR, (Q(1, 2),)*2, None, (up, up))
    yield ("active", 3, D, ((Q(1, 3), Q(0)), (Q(4, 3), Q(1, 3)), (Q(3), -Q(3))),
           (Q(7, 8),)*2, DPAIR, scale(-1, UNIT), None, (scale(Q(1, 2), up), up))
    yield ("later", 3, D, (UNIT, (Q(3, 2), -Q(1))),
           (Q(3, 4), Q(1, 2)), DPAIR, (-Q(3, 4), Q(0)),
           (Q(1, 4), -Q(1)), (ZERO, down))
    yield ("departure", 4, Q(5, 2), ((Q(3, 4),)*2, (Q(4), Q(7, 2))),
           (Q(7, 8),)*2, DPAIR, UNIT, None, (down, up))


def row_bounds(i, rows, survivors, c, x, v, q, r, s):
    """Extremizers for (E.13) and both summands in (E.14)."""
    sigma = sign(x[i])
    f = min(rows[i], key=lambda h: sigma*dot(h, v))
    m = midpoint(survivors[i], x)
    choose = min if dot(c, x) >= m else max
    u = choose(survivors[i], key=lambda h: dot(h, x))
    omega, other = (scale(sigma, half(h, f)) for h in (c, u))
    E = half(c, u)
    assert sub(omega, other) == scale(sigma, E)
    assert abs(dot(c, x)-m) <= abs(dot(E, x))-s/2
    assert dot(omega, v) >= abs(x[i])-q+3*r/2
    assert dot(other, v) >= abs(x[i])-q+r
    return omega, other, E


def evaluate(case):
    name, domain, D, prefix, p, d, l, noise, last = case
    rows, survivors, z, v, x, y, actions = pairs(*case[1:])
    q = 1/D
    a, b = map(abs, d)
    g, r, s = (abs(dot(d, L)) for L in (z, v, x))
    assert g <= 1 and r <= q and s <= q*q
    assert all(isinstance(t, Q) for L in (z, v, x, y) for t in L)
    betaV, hV, WV = bounds(domain, rows, p, d, z, v, v)
    betaX, _, _ = bounds(domain, rows, p, d, z, v, x)
    omega, other, first = row_bounds(0, rows, survivors, p, x, v, q, r, s)
    left, right, second = row_bounds(1, rows, survivors, l, x, v, q, Q(0), Q(0))
    actual = dot(omega, v)
    assert abs(x[0]) <= q-3*r/2+actual <= q-3*r/2+betaV[2]
    witness = {Q(7, 4): (Q(9, 8), Q(15, 8), Q(31, 8)),
               Q(2): (Q(11, 8), Q(75, 32), Q(155, 32))}
    if name == "collinear":
        assert cross(v, z) == x[0] == b == s == 0 and r > 0
    if name in ("interior", "endpoint"):
        assert (actual, WV[2], hV[2]) == witness[D]
        assert abs(actual) <= WV[2] < hV[2]
        print(f"  D={D}  omega V={actual}  B'_1(V)={WV[2]}  h_*(V)={hV[2]}")
        print(f"  u2={text(actions[2])}  u3={text(actions[3])}  y={text(y)}")
    if name == "active":
        assert g > 0 and WV[2] == Q(183, 64) < hV[2] == Q(63, 16)
    F, G = abs(dot(first, x)), abs(dot(second, x))
    assert F <= betaX[2] and G <= betaX[1]
    assert a*(F-3*s/2)+b*G <= q*(2+(2-a-b)*q)
    assert abs(D*dot(d, y)) <= 2*D+2*D**2
    m, n = (min(Q(1), (1+sum(map(abs, z))-abs(t))/2) for t in v)
    caps = Q(1)-a/2, Q(1)-b/2
    # Orient X exactly as the integer program. Both signs of its final
    # evaluation occur below. No new control or plant is substituted.
    assert z[0] > 0 and v[0] > 0
    X = scale(sign(x[0]), x)
    terms = []
    for f, cap, width, low, initial in (
            (omega, caps, m-g/2, abs(x[0])-q+3*r/2, betaX[2]),
            (other, UNIT, m, abs(x[0])-q+r, betaX[0]),
            (left, UNIT, n, abs(x[1])-q, betaX[1]),
            (right, UNIT, n, abs(x[1])-q, betaX[1])):
        assert abs(dot(f, z)) <= width and abs(dot(f, X)) <= initial
        assert all(abs(t) <= c for t, c in zip(f, cap, strict=True))
        for eps in (1, -1):
            upper = directed(initial, cap, X, v, low, eps, (z, width))
            assert eps*dot(f, X) <= upper
            terms.append(upper)
    assert F <= max(terms[0]+terms[3], terms[1]+terms[2])
    assert terms[4:6] == terms[6:] and G <= sum(terms[4:6])
    print(f"{name}  domain={domain}  D={D}  Z={text(z)}  V={text(v)}  X={text(x)}"
          f"  g,r,s={text((g,r,s))}  F,G={text((F,G))}")
    seq = [domain-1]
    for L in (z, v, X):
        for t in L:
            seq.extend((floor(N*abs(t)), ceil(N*abs(t))))
        seq.append(sign(L[1]))
    for t in (a, b, q):
        seq.extend((floor(N*t), ceil(N*t)))
    return seq, (*betaV, *betaX, *terms[:6]), (F, G)


TRACE = r"""
    cout << ' ' << R << ' ' << L << ' ' << P
         << ' ' << u << ' ' << l << ' ' << p;
    for (int sig: {1,-1}) cout << ' ' << line(p,mr,A,B,x.x.l-q+3*r/2,sig);
    for (int sig: {1,-1}) cout << ' ' << line(u,m,S,S,x.x.l-q+r,sig);
    for (int sig: {1,-1}) cout << ' ' << line(l,n,S,S,lower,sig);
    cout << ' ' << F << ' ' << G;
    return good();
"""

HARNESS = r"""
template <Family family> void both(Box k) {
    Box original = k;
    if (!check<family>(original)) throw logic_error("point box undecided");
    if (!trace<family>(k)) throw logic_error("trace undecided");
    cout << '\n';
}
int main() {
    int which;
    while (cin >> which) {
        Box k;
        for (Vec* v: {&k.z,&k.v,&k.x})
            cin >> v->x.l >> v->x.h >> v->y.l >> v->y.h >> v->sg;
        cin >> k.a.l >> k.a.h >> k.b.l >> k.b.h >> k.iq.l >> k.iq.h;
        if (!cin) return 2;
        switch (which) {
            case Low: both<Low>(k); break;
            case Mid: both<Mid>(k); break;
            case Cont: both<Cont>(k); break;
            case Departure: both<Departure>(k); break;
            default: return 3;
        }
    }
    return cin.eof() ? 0 : 4;
}
"""


def integer_check(data):
    """Run the unmodified node predicate and a second, traced copy.

    Only in the copy, record each early success and keep evaluating the
    remaining bounds so the signed formulas are checked even on easy nodes.
    The original files are never opened for writing.
    """
    raw = (HERE/"terminal.cpp").read_text(encoding="ascii")
    start = raw.index("template <Family family>\nbool check(")
    body = raw[start:raw.index("    // A counterexample must satisfy", start)]
    assert body.count("if (good()) return true;") == 4
    body = body.replace("bool check(", "bool trace(")
    body = body.replace("if (good()) return true;", "cout << good() << ' ';")
    code = ('#define main full_program_main\n#include "terminal.cpp"\n#undef main\n'
            +body+TRACE+"}\n"+HARNESS)
    inputs = "".join(" ".join(map(str, seq))+"\n" for seq, _, _ in data)
    (HERE.parent/"tmp").mkdir(exist_ok=True)
    with TemporaryDirectory(dir=HERE.parent/"tmp") as tmp:
        src = Path(tmp)/"probe.cpp"
        exe = Path(tmp)/"probe"
        src.write_text(code, encoding="ascii")
        args = ["g++", "-std=c++20", "-O2", "-Wall", "-Wextra", "-Werror",
                "-pthread", "-fsanitize=undefined", "-fno-sanitize-recover=all",
                "-I", str(HERE), str(src), "-o", str(exe)]
        subprocess.run(args, check=True, env={**os.environ, "TMPDIR":tmp})
        proc = subprocess.run([str(exe)], input=inputs, check=True,
                              stdout=subprocess.PIPE, text=True)
    for line, (_, target, fg) in zip(proc.stdout.splitlines(), data, strict=True):
        nums = list(map(int, line.split()))
        assert len(nums) == 18 and nums[:4] == [1]*4, nums
        assert all(Q(k, N) >= t for k, t in zip(nums[4:], target+fg, strict=True)), (nums, target, fg)
    print(f"Compiled integer predicate and diagnostic trace: {len(data)} nodes,"
          f" {len(data)*12} individual bounds, {len(data)*2} final bounds.")
    print("Exact histories and local enclosures only. No tree traversal.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    observations = [evaluate(case) for case in cases()]
    integer_check(observations)
