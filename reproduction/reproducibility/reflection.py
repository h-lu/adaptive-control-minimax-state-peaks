"""Extra exact checks for the two reflections in Section 2.

The proof in the text is analytic. Here we recompute the lifted inequality
at the vertices and check both determinant enclosures on fixed plants.
"""
from fractions import Fraction as F
from itertools import product
from random import Random

from plane import norm, simulate


def det(x, y):
    return x[0]*y[1]-x[1]*y[0]


def cross(u, v):
    return tuple(u[i]*v[j]-u[j]*v[i] for i, j in ((1, 2), (2, 0), (0, 1)))


def dot(u, v):
    return sum(x*y for x, y in zip(u, v, strict=True))


def sub(u, v):
    return tuple(x-y for x, y in zip(u, v, strict=True))


def one(u):
    return sum(map(abs, u))


def bound(P, U, Q, V, B):
    # Work with twice the cross products to keep the vertex tests integral.
    K, L = cross(sub(P, U), B), cross(sub(Q, V), B)
    d, r = B[:2], B[2]
    alpha, beta, g, h = P[2], U[2], Q[2], V[2]
    T2 = dot(L, U)-dot(K, Q)+L[2]*(alpha-r*beta)-K[2]*g
    expansion = (r*(det(P, Q)-det(U, V))+(g+h)*det(U, d)
                 -2*g*det(P, d)+(2*alpha-r*beta)*det(Q, d)
                 -(alpha+(1-r)*beta)*det(V, d))
    assert T2 == expansion
    assert one(K[:2]) == sum(abs(r*(P[i]-U[i])-(alpha-beta)*d[i]) for i in range(2))
    assert one(L[:2]) == sum(abs(r*(Q[i]-V[i])-(g-h)*d[i]) for i in range(2))
    result = abs(T2)+one(K[:2])+one(L[:2])
    a, b = map(abs, d)
    assert result <= (1-r)*(8*(a+b)-4*a*b)+r*(8+4*(a+b)-4*a*b) <= 12
    return result


def compare_corners():
    """Check the large-trace argument on rational choices of d and E.

    Independently maximize the first centered response on the entire
    regressor polygon at each choice. The test points are intersections
    of the constraint lines and the lines where the maximizing formulas
    can change. These are diagnostics for an analytic proof.
    """
    rng = Random(19261)
    trials = points = 0
    for j in range(1536):
        b = F(rng.randint(1, 20), 20)
        a = b*F(rng.choice((0, 1, 5, 8, 9, 18, 19)), 20)
        h = 1-a/2-F(rng.randrange(5), 10)*(b-a)
        f = 1-F(rng.randrange(5), 10)*(b-a)
        m = rng.choice((1-b/2, b/2, b-1, 0, -b/2, b/2-1))
        e = rng.choice((1, 1, F(1, 2), F(rng.randrange(-7, 8), 7)))
        A = a/b
        B = b*e+a*h-a*(f+A*m)
        if B <= 0:
            continue
        assert h+f > 2-b+a/2 and b*h-a*m > 0
        # Possible p in p +/- d with u=p-2E_1 also in the unit square.
        spans = [(max(-1+w, 2*c-1), min(1-w, 2*c+1))
                 for w, c in ((a, h), (b, m))]
        assert all(lo <= hi for lo, hi in spans)
        # |d z|<=1, |E_1 z|<=1-|d z|/2, |E_2 z|<=1.
        normals = [(a, b), (h+a/2, m+b/2), (h-a/2, m-b/2), (e, f)]
        lines = [(r, scale) for r in normals for scale in (-1, 1)]
        lines += [(r, 0) for r in [(1, 0), (0, 1)]+normals[:3]]
        candidates = set()
        for i, (r, s) in enumerate(lines):
            for t, u in lines[i+1:]:
                den = det(r, t)
                if den:
                    z = (F(s*t[1]-r[1]*u, den), F(r[0]*u-s*t[0], den))
                    candidates.add(z)
        for z in candidates:
            if any(abs(dot(w, z)) > 1 for w in normals):
                continue
            sup = max(dot(p, z) for p in product(*spans))
            g, shift = abs(dot((a, b), z)), 2*dot((h, m), z)
            alpha = min(1-g, 1-shift)
            center = (sup+max(g, -shift)-one(z))/2
            xmax = sup+alpha-center
            assert B*xmax <= 3, (a, b, h, m, e, f, z)
            points += 1
        trials += 1
    assert trials >= 1000 and points > 10*trials
    print("Large trace, rational parameter choices", trials,
          "and polygon vertex checks", points)



def run():
    compare_corners()
    corners = list(product((-1, 1), repeat=3))
    maxima = []
    for B in product((0, 1), repeat=3):
        best = 0
        for p, U, Q, V in product(corners, repeat=4):
            P = tuple(x*(1-d) for x, d in zip(p, B, strict=True))
            best = max(best, bound(P, U, Q, V, B))
        maxima.append(best)
    assert maxima == [0, 8, 8, 12, 8, 12, 12, 12]
    for x, y, u, v in product((-1, 1), repeat=4):
        assert abs(x*y-u*v)+abs(x-u)+abs(y-v) <= 4
    print("Two reflections, 32768 vertex tests, doubled maxima:", *maxima)

    rng = Random(101921)

    def sample():
        return tuple(F(rng.randint(-7, 7), 7) for _ in range(3))

    for _ in range(512):
        x, y, r = sample()
        B = (x, y, abs(r))
        P = tuple(p*(1-abs(b)) for p, b in zip(sample(), B, strict=True))
        bound(P, sample(), sample(), sample(), B)

    count = 0
    for D in (F(1, 3), F(4, 3), F(2), F(13, 2), F(50)):
        for _ in range(20):
            matrix = tuple(tuple(D*a for a in sample()[:2]) for _ in range(2))
            noise = [sample()[:2] for _ in range(10)]
            states, _ = simulate(D, "functional", matrix, noise)
            for t in range(len(states)-3):
                peak = norm(states[t+3])
                assert peak <= 1+2*D+3*D*D
                R = max(map(norm, states[:t]), default=0)
                if R:
                    assert peak <= 1+3*D+3*D/R
                    count += 1
    print("Two reflections, 512 rational sign and expansion tests,",
          count, "old-state bounds on 100 fixed plants")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    run()
