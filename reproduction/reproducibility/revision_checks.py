"""Small exact checks of formulas made explicit in R2.

The integer grids include endpoints, ties and zero denominators. They are
local regressions, independent of the interval trees. No cover driver is
imported. Run with python3 -B reproducibility/revision_checks.py.
"""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, permutations, product
import projections as poly


def sign(c):
    return -1 if c < 0 else 1


def dot(u, v):
    return sum(a*b for a, b in zip(u, v, strict=True))


def det(x, y):
    return x[0]*y[1]-x[1]*y[0]


def interval_pairs():
    # Pre-observation evaluations fill [-radius, radius]. The two members
    # of the pair and a third surviving point need not be endpoints.
    count = 0
    for radius, eta in product(range(7), range(5)):
        for c in range(-radius-eta, radius+eta+1):
            sigma = sign(c)
            f = -sigma*radius
            surviving = range(max(-radius, c-eta), min(radius, c+eta)+1)
            H = min(eta, Q(radius+eta-abs(c), 2))
            for left, right in combinations_with_replacement(surviving, 2):
                p, r = Q(left+right, 2), Q(right-left, 2)
                omega = sigma*(p-f)/2
                assert r <= H and abs(c) <= eta+radius-2*r
                assert abs(c) <= eta-3*r/2+omega <= eta-3*r/2+abs(omega)
                for u in surviving:
                    other = Q(sigma*(u-f), 2)
                    assert other >= abs(c)-eta+r
                    assert abs(omega-other) == abs(p-u)/2 <= H-r/2
                    count += 1
    print(f"E.8, E.9, E.11, E.13, E.17  {count} surviving triples in centered intervals")


def elimination():
    grid = tuple(product((-1, 0, 1), repeat=2))
    counts = [0, 0, 0]
    points = 0
    for x, v, z, f in product(grid, repeat=4):
        m, h = abs(dot(f, z)), abs(dot(f, v))
        xz, xv, vz = det(x, z), det(x, v), det(v, z)
        assert abs(dot(f, x)*vz) <= abs(xz)*h+abs(xv)*m
        assert abs(f[0]*vz) <= h*abs(z[1])+m*abs(v[1])
        assert abs(f[1]*vz) <= h*abs(z[0])+m*abs(v[0])
        choices = ((x[0], v[0], abs(f[1])), (x[1], v[1], abs(f[0])), (xz, vz, m))
        for i, (num, den, cap) in enumerate(choices):
            for eps in (1, -1):
                if den and eps*num*den <= 0:
                    lhs = eps*dot(f, x)*abs(den)
                    assert lhs <= cap*abs(xv)-dot(f, v)*abs(num)
                    counts[i] += 1
        points += 1
    print(f"E.14, E.18, E.19  {points} vector quadruples, signed tests {tuple(counts)}")


def unequal_selection():
    """Domain 3 at a switch where only row one uses the longer history."""
    D, q, T = Q(3, 2), Q(2, 3), 5
    x1, x2, v = (Q(-1), Q(1, 2)), (Q(4, 3),)*2, (Q(1), Q(-5))
    assert poly.norm(x1) <= 1 and poly.norm(x2) == 1+q/2
    z = poly.scale(D, x2)
    assert D <= poly.norm(z) == 2 <= 3/(2-q)
    assert poly.norm(v) > 1+q/2 and sum(map(abs, v)) > 2
    prior = poly.box(), poly.box()
    before = poly.observation(prior, poly.scale(D, x1), x2)
    long = poly.observation(before, z, v)
    short = poly.observation(prior, z, v)
    radii = tuple(poly.radius(P, v) for P in short)
    assert radii == (6, 0) and radii[0] > T >= radii[1]
    rows = long[0], short[1]
    assert poly.radius(rows[0], v) == Q(23, 9) and len(rows[1]) == 1
    p, d, l = (-Q(1, 2), Q(3, 4)), (Q(1, 16), -Q(1, 32)), (Q(-1), Q(-1))
    u3 = poly.action(rows, v, D)
    x4 = poly.add(poly.transition((p, l), v, u3, D), (Q(0), -Q(1)))
    x = poly.scale(q, x4)
    survivors = poly.observation(rows, v, poly.scale(q, poly.sub(x4, u3)), q)
    u4 = poly.action(survivors, x4, D)
    g, r, s = (abs(dot(d, L)) for L in (z, v, x))
    assert (g, r, s) == (Q(1, 16), Q(7, 32), Q(17, 576))
    y = poly.add(poly.transition((p, l), x4, u4, D), (1-D*D*s, Q(0)))
    assert x4 == (-Q(29, 24), -1) and y == (Q(295, 216), 0)
    assert min(poly.norm(x4), poly.norm(y)) > 1
    for eps in (-1, 1):
        plant = poly.add(p, poly.scale(eps, d)), l
        assert all(poly.norm(row) <= 1 for row in plant)
        state = poly.ZERO
        actions = (poly.ZERO,)*3+(u3, u4)
        for u, target in zip(actions, (x1, x2, v, x4, y), strict=True):
            prediction = poly.transition(plant, state, u, D)
            noise = poly.sub(target, prediction)
            assert poly.norm(noise) <= 1
            state = poly.add(prediction, noise)
            assert state == target
    omega, other, E = poly.row_bounds(0, rows, survivors, p, x, v, q, r, s)
    _, _, E2 = poly.row_bounds(1, rows, survivors, l, x, v, q, Q(0), Q(0))
    bv, hv, wv = poly.bounds(3, rows, p, d, z, v, v)
    bx, hx, wx = poly.bounds(3, rows, p, d, z, v, x)
    assert dot(omega, v) == Q(121, 72) and dot(other, v) == Q(3, 2)
    assert abs(x[0]) <= q-3*r/2+dot(omega, v) <= q-3*r/2+bv[2]
    F, G = abs(dot(E, x)), abs(dot(E2, x))
    assert F <= bx[2] and G == 0
    assert wv[1] == wx[1] == 0 and hv[1] == 6 and hx[1] == Q(5, 36)
    assert abs(dot(omega, x)) <= bx[2] and abs(dot(other, x)) <= bx[0]
    a, b = map(abs, d)
    assert a*(F-3*s/2)+b*G <= q*(2+(2-a-b)*q)
    # Reverse the test directions, without changing either plant.
    for sz, sv, sx in product((-1, 1), repeat=3):
        Z, V, X = poly.scale(sz, z), poly.scale(sv, v), poly.scale(sx, x)
        assert poly.bounds(3, rows, p, d, Z, V, V) == (bv, hv, wv)
        assert poly.bounds(3, rows, p, d, Z, V, X) == (bx, hx, wx)
    print("E.15-E.17  unequal row selection at D=3/2, radii (6,0), retained (23/9,0)")
    print(f"  u3={poly.text(u3)} u4={poly.text(u4)} x4={poly.text(x4)} y={poly.text(y)}")
    print("  Two fixed plants, eight direction choices, W_2(V)=W_2(X)=0, h_2(V)=6, h_2(X)=5/36")


def rounding():
    count = 0
    for i, j in product(range(17), repeat=2):
        # Floor the nonnegative half term before subtracting it or
        # before adding it to a lower bound. Include odd numerators.
        v = Q(2*i+1, 2)
        for factor in (1, 3):
            assert j-factor*i//2 >= j-factor*v/2
            assert j+factor*i//2 <= j+factor*v/2
        assert j+i+i//2 <= j+3*v/2
        assert (j+i+1)//2 >= Q(j+i, 2)
        count += 1
    print(f"Section E.4 step (4)  {count} numerator pairs for directed half-term rounding")


def weighted_box():
    # The vertex enumeration below does not use the sorted-ratio formula.
    def extrema(w, target, theta):
        values = []
        for i, j, k in ((0, 1, 2), (1, 2, 0), (2, 0, 1)):
            for s, t in product((-1, 1), repeat=2):
                a, b = s*w[i], t*w[j]
                c = target-a-b
                if abs(c) <= w[k]:
                    values.append(theta[i]*a+theta[j]*b+theta[k]*c)
        return min(values), max(values)

    def loss(w, d, h, C):
        full = 2*min(w, C)-w
        narrow = 2*min(w-d, C-h)-(w-d)
        result = d+2*max(0, h-d-max(0, C-w))
        assert result == full-narrow
        return result

    count = 0
    for k, p in product(range(1, 4), repeat=2):
        w = (3, k, p)
        total = sum(w)
        for d in product(*(range(t+1) for t in w)):
            h = max(d)
            if 2*h != sum(d):
                continue
            reduced = tuple(t-a for t, a in zip(w, d, strict=True))
            for target in range(-total+2*h, total-2*h+1):
                c = Q(total-abs(target), 2)
                for theta in permutations((4, 1, -1)):
                    high, middle, low = sorted(range(3), key=theta.__getitem__, reverse=True)
                    a, b = extrema(w, target, theta)
                    u, v = extrema(reduced, target, theta)
                    for direction in (1, -1):
                        H, L = (total-c, c) if direction*target >= 0 else (c, total-c)
                        change = (loss(w[high], d[high], h, H)*(theta[high]-theta[middle])
                                  + loss(w[low], d[low], h, L)*(theta[middle]-theta[low]))
                        assert change == (b-v if direction == 1 else u-a)
                        count += 1
    print(f"D.2  {count} endpoint losses by separate section vertex enumeration")


def coefficient_and_scalar():
    # The difference at the B.4 contact point, after clearing d(1+4d),
    # has degree at most three. Four comparisons determine the polynomial.
    for d in map(Q, (1, 2, 3, 4)):
        t = 1+2*d
        s = (2*d-1)*t/(1+4*d)
        R = 1/(d*t)
        first = R*s+t-s
        assert first == R*s+t*(1+s)/(2*d)
        assert (first-2-1/d)*d*(1+4*d) == 2*(2*d**3-d*d-d-1)
    print("B.4  both active bounds coincide, cleared excess is twice the threshold cubic")
    count = 0
    for z1, z2, h, m, e, f, w2 in product((1, 2), *[(-1, 0, 1)]*6):
        w1 = -z1-h*z1-m*z2
        x1, x2 = h*z1+m*z2+w1, e*z1+f*z2+w2
        for a, b in ((0, 1), (1, 1), (1, 2)):
            r, s = a*z1+b*z2, a*x1+b*x2
            g = a*(h*x1+m*x2)+b*(e*x1+f*x2)
            F = f+Q(a*m, b)
            assert x1 == -z1 and g+s == F*(s+r)+a*w1+b*w2
            count += 1
    print(f"C.1  {count} substitutions at theta = -1 for the algebraic identity")


def completion():
    count = 0
    for b, c, t in product(*([tuple(Q(i, 4) for i in range(5))]*2),
                           (Q(i, 8) for i in range(-8, 9))):
        R = 1+c-(1+b)*t
        N = max(Q(1), abs(R))
        # Coordinate order k,l,i,j, with L_i = t and L_j = 1.
        d = tuple(x/N for x in (c-b*t, -R, 1, -t))
        assert sum(d) == 0 and max(map(abs, d)) == 1
        assert dot(d, (1, 0, -c, -b)) == dot(d, (0, 0, t, 1)) == 0
        count += 1
    grid = (-3, -1, 0, 1, 3)
    for u in product(grid, repeat=3):
        mu = Q(max(u)+min(u), 2)
        z = [x+max(-1, min(1, mu-x)) for x in u]
        assert max(z)-min(z) == max(0, max(u)-min(u)-2)
    print(f"F.3, F.4  {count} normalized completions and {len(grid)**3} clipping tests")


def allocation():
    # Compare products before taking logs. Square them so every factor is rational.
    def squared(m, allocation, offset=0):
        result = Q(1)
        for j in range(offset, offset+m):
            result *= allocation**2*max(1, j)
        return result

    for m in range(1, 65):
        base = squared(m, m)
        if m < 16:
            assert base == squared(m, 1)*m**(2*m)
        else:
            k, h = m//2, (m+1)//2
            split = squared(k, k)*squared(h, h, k)
            assert base == split*Q(m**m, k**k*h**h)**2
    print("G, steps 2 and 3  remaining allocation products for 1 to 64 directions")


def finite_prefix():
    for D in (2, Q(5, 2), 128):
        P = 1+2*D+2*D**2
        for w in product((-1, 1), repeat=2):
            assert max(abs(P-1+w[0]), abs(w[1])) <= P
        # At x_N = P e_1 the two extreme first rows remain feasible.
        endpoints = (-D*P-1, D*P+1)
        assert (endpoints[1]-endpoints[0]) == 2*(1+D*P) > 2*P
    print("Section 7.2  zero-prefix example at D = 2, 5/2, 128")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions for these checks.")
    interval_pairs()
    elimination()
    unequal_selection()
    rounding()
    weighted_box()
    coefficient_and_scalar()
    completion()
    allocation()
    finite_prefix()
    print("Local formula checks only. No certificate traversal.")
