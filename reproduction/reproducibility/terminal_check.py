"""Independent exact checks for individual operations in the planar subdivisions.

These tests exercise outward rounding using exact feasible points. The
proof over the complete domains is the subdivision in mixed.py and terminal.cpp.
"""
from fractions import Fraction as Q
from itertools import product
from random import Random

from plane import dot
from rational import vertices
from support import (S, ceil, contract, determinant, directed, length_lower,
                     measured, negative, projection, support)


def check():
    gen = Random(241201)
    count = 0
    for signs in product((1, -1), repeat=3):
        sz, sv, sx = signs
        for num in range(256):
            def coord(m):
                if num % 11 == 0 and gen.randrange(3) == 0:
                    return Q(0)
                return Q(gen.randrange(m*313+1), 313)

            def enclose(t):
                # Nondegenerate cells, often extending all the way to 0.
                return (max(0, int(t*S)-gen.randrange(S//2)),
                        ceil(t.numerator*S, t.denominator)+gen.randrange(S//2))

            def vec(sign):
                i, j = coord(5), coord(5)
                return (i, sign*j), (enclose(i), enclose(j), sign)

            def upper(t):
                return ceil(t.numerator*S, t.denominator)

            Z, z = vec(sz)
            V, v = vec(sv)
            X, x = vec(sx)
            a, b = coord(1), coord(1)
            for actual, inputs in ((Z, z), (V, v), (X, x)):
                r = abs(a*actual[0]-b*actual[1])
                args = (*inputs[:2], enclose(a), enclose(b))
                narrowed = contract(*args, inputs[2], upper(r))
                assert narrowed is not None
                for (lo, hi), target in zip(narrowed, (*map(abs, actual), a, b),
                                            strict=True):
                    assert lo <= target*S <= hi
                assert length_lower(*narrowed[2:], *narrowed[:2], inputs[2]) <= r*S

            f = tuple(coord(2)-1 for _ in range(2))
            A, B = map(upper, map(abs, f))
            m, lower = upper(abs(dot(f, Z))), -upper(-dot(f, V))
            for first, second, u, w in ((X, V, x, v), (V, Z, v, z), (X, Z, x, z)):
                lo, hi = determinant(*u, *w)
                real = first[0]*second[1]-first[1]*second[0]
                assert lo <= real*S*S <= hi
            xz = determinant(*x, *z)
            vz = determinant(*v, *z)
            xv = determinant(*x, *v)
            initial = support(*x[:2], *z[:2], max(-xz[0], xz[1]), m, A, B)
            assert initial >= abs(dot(f, X))*S
            axes = ((x[0], v[0]), (x[1] if sx > 0 else negative(x[1]),
                                    v[1] if sv > 0 else negative(v[1])), (xz, vz))
            for sign in (1, -1):
                up = directed(axes, max(-xv[0], xv[1]), lower, sign, initial, m, A, B)
                assert up >= sign*dot(f, X)*S
            # Compare the two endpoints of a signed support calculation
            # with the maximum over exact vertices for feasible data.
            # Try tight and wide enclosing cells, including zero axes.
            C = dot(f, Z)+Q(num % 11-5, 5)
            e = upper(abs(C-dot(f, Z)))
            bound = (Q(A, S), Q(B, S))
            rows = vertices(2, bound, slabs=[(Z, C-Q(e, S), C+Q(e, S))])
            truth = max(dot(row, X) for row in rows)
            signed = (enclose(abs(C)) if C >= 0 else negative(enclose(-C)))
            exact_c = -upper(-C), upper(C)
            tight_x = tuple((-upper(-abs(c)), upper(abs(c))) for c in X)
            tight_z = tuple((-upper(-abs(c)), upper(abs(c))) for c in Z)
            for source, target, obs in ((z[:2], x[:2], signed),
                                        (tight_z, tight_x, exact_c)):
                lr = determinant(*target, sx, *source, sz)
                cross = max(0, lr[0], -lr[1]), max(lr[1], -lr[0])
                lo, hi = measured(*target, *source, cross, sx*sz, obs, A, B, e)
                assert lo <= S*truth <= hi
                g = abs(a*Z[0]-b*Z[1])
                lo, hi = projection(enclose(a), enclose(b), *source, sz, upper(g))
                assert lo <= S*g <= hi
            count += 1
    return count



def probe(binary, grid):
    """Test nonsymmetric enclosures, directions, widths and projection cuts."""
    import subprocess

    gen = Random(813710)
    cases, expected = [], []

    def floor(x):
        return int((x*grid)//1)

    def roof(x):
        return -floor(-x)

    def det(x, y):
        return x[0]*y[1]-x[1]*y[0]

    for signs in product((1, -1), repeat=3):
        for i in range(512):
            def magnitude():
                if i % 7 == 0 and gen.randrange(3) == 0:
                    return Q(0)
                return Q(gen.randrange(3*419+1), 419)

            def uniform():
                return Q(gen.randrange(-131, 132), 131)

            def box(x, nonnegative=True):
                w = grid//2 if i % 2 else 1
                lo = floor(x)-gen.randrange(w)
                return (max(0, lo) if nonnegative else lo, roof(x)+gen.randrange(w))

            def vector(sign):
                return magnitude(), sign*magnitude()

            z, v, x = map(vector, signs)
            a, b = abs(uniform()), abs(uniform())
            # Scale the pair into the noise allowance, by a non-dyadic
            # rational in general. Make a third survivor of the same slab.
            scale = max(Q(1), abs(a*z[0]-b*z[1]))
            a, b = a/scale, b/scale
            d = a, -b
            g, r, s = (abs(dot(d, y)) for y in (z, v, x))
            p = (1-a)*uniform(), (1-b)*uniform()
            c = dot(p, z)+(1-g)*uniform()
            direct_row = uniform(), uniform()
            length = abs(dot(direct_row, z)-dot(p, z))
            factor = min(Q(1), (1-abs(c-dot(p, z)))/length) if length else Q(1)
            u = tuple(pi+(ui-pi)*factor for pi, ui in zip(p, direct_row, strict=True))
            assert abs(dot(u, z)-c) <= 1
            # An independent feasible point for the support and direction tests.
            f = uniform(), uniform()
            A, B = map(lambda t: roof(abs(t)), f)
            center = dot(f, z)+uniform()
            e = roof(abs(center-dot(f, z)))
            true_support = max(dot(row, x) for row in vertices(
                2, (Q(A, grid), Q(B, grid)),
                slabs=[(z, center-Q(e, grid), center+Q(e, grid))]))
            args = []
            for vec, sign in zip((x, v, z), signs[::-1], strict=True):
                args.extend((*box(vec[0]), *box(abs(vec[1])), sign))
            args.extend((*box(a), *box(b), *box(center, False), A, B, e,
                         roof(abs(dot(f, z))), floor(dot(f, v)),
                         roof(g), roof(r), roof(s), floor(abs(c))))
            cases.append(" ".join(map(str, args)))
            diff = abs(dot(p, x)-dot(u, x))/2
            expected.append(((det(v, z), det(x, z), det(x, v)), dot(f, x),
                             true_support, diff,
                             (a, b, *map(abs, z+v+x)), (g, r, s)))

    data = "\n".join([str(len(cases))]+cases)+"\n"
    out = subprocess.run([str(binary), "probe"], text=True, input=data,
                         capture_output=True, check=True)
    for line, instance in zip(out.stdout.splitlines(), expected, strict=True):
        determinants, value, optimum, diff, coords, projections = instance
        numbers = iter(map(int, line.split()))
        for goal in determinants:
            assert next(numbers) <= grid*goal <= next(numbers)
        assert next(numbers) >= grid*abs(value)
        assert next(numbers) <= grid*optimum <= next(numbers)
        for sign in (1, -1):
            assert next(numbers) >= grid*sign*value
        for _ in range(2):
            assert next(numbers) >= grid*diff
        for goal in coords:
            assert next(numbers) <= grid*goal <= next(numbers)
        for goal in projections:
            assert next(numbers) <= grid*goal
        assert next(numbers, None) is None
    return len(expected)


if __name__ == "__main__":
    print("Exact point checks:", check())
