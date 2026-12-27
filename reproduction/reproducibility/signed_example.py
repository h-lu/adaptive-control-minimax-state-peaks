"""A bounded, independently calculated path for Appendix E.4.

The reference calculation below uses Fraction in state units, with explicit
outward rounding. It is deliberately specialized to one signed path. No
whole-tree traversal is called. All other signed roots are checked at entry.
"""
from fractions import Fraction as Q
from itertools import product
from math import ceil, floor
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch
import subprocess
import sys

import mixed
import support
import terminal

N = 2**20
ZERO, ONE = Q(0), Q(1)
U = Q(3, 4)
L = Q(1, 2)
W = (3, 3, 5, 5, 5, 5, 6, 6, 12)
LABELS = ("z", "h", "v", "w", "|X1|", "|X2|", "a", "b", "q")


def lower(x):
    return Q(floor(N*x), N)


def upper(x):
    return Q(ceil(N*x), N)


def integer(x):
    assert x == int(x)
    return int(x)


def numerators(cell):
    return [integer(N*x) for interval in cell for x in interval]


def independent(cell):
    """Domain 3, signs (+,-,-), all upper children until acceptance.

    Along this path the Z intervals are [0,Z*], g lower is zero, and
    the feasible bounds on the two slab widths at Z are both one.
    Check these simplifications at every use. Determinants with Z admit
    zero. The signed bounds at V use only coordinate elimination.
    """
    intervals = [list(i) for i in cell]
    z, h, v, w, x, y, a, b, q = intervals
    assert q == [L, U] and z == h == [ZERO, upper(Q(12, 5))]
    assert lower(1/z[1]) <= L and upper(3/(2-U)) == z[1]
    assert all(i[1] > 1 for i in (v, w, x, y))

    def projections(i, j, cap, different_signs):
        # A negative second component gives a sum of magnitudes.
        for u, m, l, k in ((i,a,j,b), (j,b,i,a), (a,i,b,j), (b,j,a,i)):
            if not different_signs and m[1]:
                u[0] = max(u[0], lower((l[0]*k[0]-cap)/m[1]))
            if m[0]:
                delta = -l[0]*k[0] if different_signs else l[1]*k[1]
                u[1] = min(u[1], upper((cap+delta)/m[0]))
            assert 0 <= u[0] <= u[1]

    projections(z, h, ONE, False)
    projections(v, w, U, True)
    projections(x, y, U*U, True)
    assert z == h == [ZERO, upper(Q(12, 5))]
    A, B = upper(1-a[0]/2), upper(1-b[0]/2)
    v[1] = min(v[1], 1+upper(A*z[1]+B*h[1]))
    w[1] = min(w[1], 1+z[1]+h[1])
    assert min(1+z[1]+h[1]-v[0], 1+z[1]+h[1]-w[0]) >= 2
    r = lower(a[0]*v[0]+b[0]*w[0])
    R = v[1]+w[1]
    center = upper(A*v[1]+B*w[1])
    x[1] = min(x[1], center+U-lower(3*r/2), R+U-2*r)
    y[1] = min(y[1], R+U)
    H = min(U, upper((R+U-x[0])/2))
    J = min(U, upper((R+U-y[0])/2))
    s = lower(a[0]*x[0]+b[0]*y[0])
    assert r <= H and s <= U*U
    for i, j, radius in ((x, y, U*U), (v, w, H)):
        # The two product intervals in the determinant with Z contain 0.
        assert i[0]*h[0]+j[0]*z[0] == 0 and radius >= 0
    # The two second components have the same negative sign. Bound
    # |[X,V]| using the separately rounded products, then the projections.
    cross = max(upper(x[1]*w[1])-lower(y[0]*v[0]),
                upper(y[1]*v[1])-lower(x[0]*w[0]))
    if a[0]:
        cross = min(cross, upper((y[1]*H+w[1]*U*U)/a[0]))
    if b[0]:
        cross = min(cross, upper((x[1]*H+v[1]*U*U)/b[0]))

    def slab(c1, c2, radius):
        bound = upper(c1*x[1]+c2*y[1])
        if v[0]:
            bound = min(bound, upper((radius*x[1]+c2*cross)/v[0]))
        if w[0]:
            bound = min(bound, upper((radius*y[1]+c1*cross)/w[0]))
        return bound

    f = slab(A, B, H-lower(r/2))
    g = slab(ONE, ONE, J)
    tests = []

    def accepted():
        lhs = a[1]*(f-3*s/2)+b[1]*g
        rhs = Q(floor(N*N*L*(2+(2-a[1]-b[1])*L)), N*N)
        tests.append([integer(N*f), integer(N*g), integer(2*N*N*lhs),
                      integer(2*N*N*rhs)])
        assert f >= s/2 and g >= 0
        return lhs <= rhs

    if accepted():
        return intervals, tests, True
    # The second group of bounds cannot improve the first. Z has no
    # positive lower coordinate and |[V,Z]| has lower endpoint zero.
    assert not accepted()

    def directed(c1, c2, threshold, sign):
        value = upper(c1*x[1]+c2*y[1])
        for i, j, cap in ((x, v, c2), (y, w, c1)):
            if j[0] and sign < 0:
                num = cap*cross - min(threshold*i[0], threshold*i[1])
                value = min(value, upper(max(num/j[0], num/j[1])))
        assert value >= -50
        return value

    g = min(g, sum(directed(ONE, ONE, y[0]-U, sig) for sig in (1, -1)))
    assert not accepted()
    f = min(f, max(directed(A, B, x[0]-U+lower(3*r/2), sig)
                   + directed(ONE, ONE, x[0]-U+r, -sig) for sig in (1, -1)))
    assert not accepted()

    rho = lower(L*L)
    c = 2*L+2*rho
    f0, g0 = upper(f-3*s/2+rho), g+rho
    assert f0 > 0 and g0 > 0
    a[0] = max(a[0], lower((c-b[1]*g0)/f0))
    b[0] = max(b[0], lower((c-a[1]*f0)/g0))
    cap = U*U
    if a[0]:
        cap = min(cap, upper(2*(a[1]*(f+rho)+b[1]*g0-c)/(3*a[0])))
    projections(x, y, cap, True)
    projections(v, w, H, True)
    projections(z, h, ONE, False)
    return intervals, tests, False


def split(intervals, weights, scale):
    widths = [(b-a)*w for (a,b), w in zip(intervals, weights, strict=True)]
    i = widths.index(max(widths))
    start, end = intervals[i]
    mid = Q(floor((start+end)*scale/2), scale)
    assert start < mid < end
    lo, hi = [list(map(tuple, intervals)) for _ in range(2)]
    lo[i] = (start, mid)
    hi[i] = (mid, end)
    return i, lo, hi

# The temporary driver leaves the original check<Cont> intact. In a
# second instantiation it prints the exact intermediate acceptance tests.
# Batch::visit is limited to one node, so both children can be inspected.
HARNESS = r"""
void show(const Box& cell) {
    auto& [z, v, x, a, b, q] = cell;
    for (I i : {z.x,z.y,v.x,v.y,x.x,x.y,a,b,q}) cout << i.l << ' ' << i.h << ' ';
    cout << '\n';
}

int main() {
    // For V=(v,0) and Z=(d,2), the determinant is exactly 2v.
    for (Int v : {S, 7*S/2}) {
        for (I d : {I{0,0}, I{0,S}, I{S/2,S}, I{S,S}}) {
            if (!d.h && v>S) continue;  // empty slab
            Vec dir{{v,v}, {0,0}, 1}, reg{d, {2*S,2*S}, 1};
            I result = measured(dir, reg, ab(crossV(dir, reg)), I{-v,-v});
            cout << "division " << result.l << ' ' << result.h << '\n';
        }
    }
    auto all = roots(-1);
    for (const Job& job : all) {
        auto& [z, v, x, a, b, q] = job.k;
        cout << "root " << job.mode << ' ' << z.sg << ' ' << v.sg << ' ' << x.sg << ' ';
        show(job.k);
    }
    Job job = all.at(19);
    for (int depth=0; depth<=7; ++depth) {
        Box test = job.k;
        Box original = job.k;
        bool done = observed<Cont>(test);
        if (check<Cont>(original) != done) throw logic_error("status mismatch");
        cout << "observed "; show(test);
        cout << "original "; show(original);
        Batch batch;
        batch.compute(job);
        if (done) {
            if (!batch.pending.empty() || batch.r.leaves!=1 || depth!=7)
                throw logic_error("unexpected leaf");
            return 0;
        }
        if (batch.pending.size()!=2 || batch.r.splits!=1 || batch.r.leaves!=0)
            throw logic_error("unreported child");
        for (auto& child : batch.pending) {
            if (child.level != depth+1 || child.id != job.id)
                throw logic_error("child depth or id");
            cout << "child "; show(child.k);
        }
        job = batch.pending.back();
    }
    throw logic_error("unresolved example");
}
"""


def trace_lines(workdir):
    source = (terminal.HERE / "terminal.cpp").read_text()
    first = source.index("template <Family family>\nbool check(")
    last = source.index("constexpr Int weights", first)
    copy = source[first:last].replace("bool check(", "bool observed(")
    key = "auto good = [&]() { return"
    assert copy.count(key) == 1
    insert = r"""auto good = [&]() {
        cout << "test " << F << ' ' << G << ' ' << a.h*(2*F-3*s)+2*b.h*G
             << ' ' << 2*down(iq.l*(2*S*S+(2*S-a.h-b.h)*iq.l)) << '\n';
        return"""
    copy = copy.replace(key, insert)
    budget = f"constexpr Int budget = {terminal.BUDGET};"
    assert source.count(budget) == 1
    test = source.replace(budget, "constexpr Int budget = 1;")
    test = test.replace("int main(int argc", "int original_main(int argc")
    assert source[first:last] in test
    (workdir / "terminal.cpp").write_text(test + "\n" + copy + HARNESS)
    with patch.object(terminal, "HERE", workdir):
        proc = subprocess.run([terminal.compile_program(workdir)], text=True,
                              stdout=subprocess.PIPE, check=True)
    return iter(proc.stdout.splitlines())


def take(lines, label):
    mark, *values = next(lines).split()
    assert mark == label
    return list(map(int, values))


def division(lines):
    """Exact supports at an absent denominator and across zero.

    With unit caps, fZ = -v up to unit noise reduces to d*f1 <= 3-v.
    The maximum of v*f1 is v for v=1, and -7/(4d) for v=7/2
    if d>=1/2 (infeasible otherwise). The two arithmetic schemes use
    different safe lower enclosures when d may vanish.
    """
    grid = support.S
    for v in (ONE, Q(7, 2)):
        for lo, hi in ((ZERO,ZERO), (ZERO,ONE), (Q(1,2),ONE), (ONE,ONE)):
            if hi == 0 and v > 1:
                continue
            x = (integer(v*grid),)*2
            y = (0,0)
            z = integer(lo*grid), integer(hi*grid)
            t = (2*grid,)*2
            det = support.determinant(x,y,1,z,t,1)
            assert det == (integer(2*v*grid**2),)*2
            py = tuple(Q(k,grid) for k in support.measured(x,y,z,t,det,1,support.negative(x)))
            cpp = tuple(Q(k,N) for k in take(lines, "division"))
            if v == 1:
                assert py == (int(lo > 0), 1)
                assert cpp == (int(hi == 0 or lo > 0), 1)
                actual = ONE, ONE
            else:
                actual = -7/(4*max(lo,Q(1,2))), -7/(4*hi)
                if lo == 0:
                    assert py == (-v,v) and cpp == (-50,v)
            for estimate in (py, cpp):
                assert estimate[0] <= actual[0] <= actual[1] <= estimate[1]
                if lo > 0:
                    assert estimate == actual
    print("E.4: seven exact slab probes on both grids, including [0,0] and [0,1] divisors.")


def signed(lines):
    division(lines)
    selected = None
    for i, k in enumerate((1, 2, Q(12, 5), 2)):
        z = upper(Q(k))
        v = 1+2*z
        interval = (Q(1,4), L) if i == 3 else (L, U)
        x = 2*v+interval[1]
        cell = [(ZERO, m) for m in (z,z,v,v,x,x,ONE,ONE)] + [interval]
        for signs in product((1,-1), repeat=3):
            assert take(lines, "root") == [i, *signs, *numerators(cell)]
            if i == 2 and signs == (1,-1,-1):
                selected = cell
    assert selected
    cell = selected
    print("E.4: 32 terminal roots agree. Domain 3 signs (+,-,-), N=1048576.")
    print("depth  contracted intervals in numerators  |  F G lhs rhs at each acceptance test")
    sequence = []
    for depth in range(8):
        actual, tests, done = independent(cell)
        for values in tests:
            assert take(lines, "test") == values
        assert take(lines, "observed") == take(lines, "original") == numerators(actual)
        print(depth, " ".join(f"{l}:{h}" for l,h in zip(*[iter(numerators(actual))]*2)),
              "|", " / ".join(" ".join(map(str, t)) for t in tests))
        if done:
            assert depth == 7 and tests[-1][2:] == [2670504804988, 3260714844160]
            break
        j, small, cell = split(actual, W, N)
        assert take(lines, "child") == numerators(small)
        assert take(lines, "child") == numerators(cell)
        sequence.append(LABELS[j])
    assert done and sequence == ["|X1|","|X2|","|X1|","|X2|","v","w","|X2|"]
    assert next(lines, None) is None
    print("Seven splits:", ", ".join(sequence))
    print("All 14 child boxes and 29 integer comparisons agree with the rational calculation.")
    example = (terminal.HERE.parent/"paper/terminal.tex").read_text().replace(r"\,", "")
    for token in ("2516583", "6081742", "12949916", "6474958", "589824",
                  "95519", "2670504804988", "3260714844160"):
        assert token in example


def mixed_roots():
    for family, k in (("short", 6), ("wide", 6), ("small", 1)):
        for signs in product((1, -1), repeat=2):
            root, depth = mixed.root(family, signs)
            scale = 10**6
            assert depth == 0 and root == tuple((0, top*scale) for top in
                                                (k, k, 1+2*k, 1+2*k, 1, 1))
            cell = mixed.test(root, signs, family)
            assert cell is not None
            leaves, branches, _, pending = mixed.chunk((family, signs), (root, depth), 1)
            assert leaves == 0 and branches == 1
            physical = [(Q(l,scale),Q(h,scale)) for l,h in cell]
            _, left, right = split(physical, (4,4,3,3,8,8), scale)
            for child, (actual, level) in zip((left,right), pending, strict=True):
                assert level == 1
                assert [(integer(l*scale),integer(h*scale)) for l,h in child] == list(actual)
    print("E.4: 12 mixed roots, 24 children checked, N=1000000.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python without optimization.")
    mixed_roots()
    terminal.TEMP.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=terminal.TEMP, prefix="signed-") as directory:
        signed(trace_lines(Path(directory)))
