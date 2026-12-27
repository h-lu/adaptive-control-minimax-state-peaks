"""Recompute the finite checks and fixed-plant examples. Run without -O."""
import argparse
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import factorial
from random import Random

import attacks
import boundaries
import box_crosscheck
import boxes
import poly_check
import scalars
import sections
import four
import general
import grid
import horizon
import parallel
import plane
import reflection
import terminal_check
from plane import ZERO, apply, dot, minus, norm, plus, scaled
from rational import vertices


def signs(m):
    return product((-1, 1), repeat=m)


def policy(first, seed):
    """A fixed causal feedback with nonlinear dependence on the history."""
    first = tuple(map(Q, first))
    n = len(first)

    def law(history):
        t = len(history)-1
        if not t:
            return first
        x, y = history[-1], history[-2]
        return tuple(Q((i+1)*seed*(-1)**(i+t), 7) +
                     (x[(i+t) % n]-2*y[i])/3 +
                     Q(sum(1 for v in history if v[i] > 0), i+4)
                     for i in range(n))
    return law


def check_run(result, law, d, target):
    matrix, noise, states = result
    assert attacks.replay(law, matrix, noise, d) == states
    assert norm(states[-1]) >= target


def check_constants():
    # Normalize first row and column positive by sign changes. The remaining
    # rows can be taken distinct and unordered. Subtraction of row one leaves
    # binary rows up to factors -2.
    maximum = [1, 1]
    for n in range(2, 6):
        binary = list(product((0, 1), repeat=n-1))[1:]
        maximum.append(2**(n-1)*max(abs(attacks.determinant(rows))
                                    for rows in combinations(binary, n-1)))
    assert maximum == [1, 1, 2, 4, 16, 48]
    print("Sign determinant maxima for orders 0..5:", *maximum)
    # Rigorous rational inequalities used in the logarithmic cost estimate.
    # log(2) < 0.694 follows by a partial sum for exp(0.694).
    assert sum(Q(694, 1000)**i/factorial(i) for i in range(6)) > 2
    assert 3*Q(694, 1000)+Q(1, 2)+(4+Q(1, 72))*Q(8, 5*17) < 3
    assert sum(Q(3)**i/factorial(i) for i in range(6)) > 15
    # e^2 sqrt(2 pi)>18 using pi>3.1.
    assert sum(Q(2)**i/factorial(i) for i in range(7))**2*Q(62, 10) > 18**2
    for m in range(16, 1025):
        k = m//2
        h = m-k
        p = 2*((k-2)//2)
        assert 5*k <= 8*p and p <= k-2 and p > 0
        assert Q(m*m, h*k) <= 4+Q(1, 72)
    print("Gaussian section constants and group sizes 16..1024: pass")


def check_analytic_bounds():
    """Exact rational margins for the two analytic parts of Appendix B."""
    def cubic(d):
        return 2*d**3-d*d-d-1

    dlo, dhi = Q("1.233"), Q("1.234")
    q, rho_hi = Q(".810"), Q(".812")
    assert (dhi, q) == boxes.SMALL
    assert cubic(dlo) < 0 < cubic(dhi)
    assert cubic(Q("1.23375192852825")) < 0 < cubic(Q("1.23375192852826"))
    assert q < 1/dhi <= 1/dlo < rho_hi
    # Uniform first case with q=3/4. The exact constants are decimals.
    dh, qh = boxes.EXTENDED
    h, z = Q(".0081"), Q("1.011")
    M, N, lower = Q("1.35"), Q("1.37"), Q(".996")
    assert 1/lower-lower <= h and 1+dh*h <= z
    assert dh*z <= M and M/(2*lower-1) <= N
    assert qh+(z-qh)**2/(4*z) < Q(".768")
    assert Q(".768")+qh+z+Q(".75") < 2+2*qh
    cut = Q("1.02")
    for v, w, penalty in [(Q(".17"), Q(0), Q("1.4328")),
                           (Q(".11"), Q(".025"), Q("1.331"))]:
        u = Q(".28")
        assert 2*u*M+v*N+2*w*N/Q(".75") < 1
        tau = 1-u-v+w
        C = (1-u-w)*z+2*u+v+2*w+2*u*(1-lower)*N
        assert C <= Q("1.47") and Q(".55") <= tau <= Q(".635")
        assert qh+1+u+v+w-2*u*N-2*w*dh >= penalty
    assert qh+Q("1.47")+Q(".635")*(qh+z) < 2+2*qh
    assert qh-Q(".45")*z >= Q(".29")
    assert Q("1.27")*cut <= min(Q("1.30"), lower*Q("1.4328"))
    assert (1+dh*h)/(cut*(1+cut*h)) <= Q(".984")
    assert ((Q("1.27")*dh-Q("1.30")+Q("1.27")*dh/lower-Q("1.4328"))*(1-lower)
            < Q(".29")*(lower-Q(".984")))
    assert Q("1.33")*h < Q(".05")*lower and Q("1.33")*cut < Q("1.385")
    assert (Q("1.33")*cut/lower-Q("1.331"))*(1-lower) < Q(".05")*(lower*cut-1)
    # One-time correction and the two invariants used after it.
    T = 2+2*dh
    cap = 1+dh*T
    assert (2+2*qh)/(qh+T) > Q(".64")
    assert Q("4.466") <= 2+2*dlo
    assert rho_hi+Q(".16")*(4+Q("1.4")) <= Q("1.676")
    assert rho_hi/3+Q(".16")*(1+Q("1.4")/3) <= Q(".53")
    assert Q(".60")*(rho_hi+T+Q(".20")) < Q("3.5")
    assert Q(".265")*(rho_hi+T+Q(".20"))+Q("1.676") < Q("3.5")
    assert dh*Q("1.676") <= Q("3.25")
    assert 1+Q(".16")*dh*(cap+Q("3.25")) <= Q("3.25")
    assert (Q("1.4")+rho_hi)*Q("3.25")/3 <= Q("2.4")
    assert qh-T+2*Q("2.4") >= 0
    for p in (qh, rho_hi):
        assert max(p+Q("2.4"), (p+Q("2.4"))/2+Q("2.4")*p) <= 2+2*p

    # Second case. Bounds at the algebraic threshold use its enclosure.
    assert (2+2*q)/(q+2+2*dhi) > Q(".68")
    mn, mx = Q("1.20"), Q("1.25")
    a, t = Q(".98"), Q("3.3")
    v = Q(".012")
    assert (mx-dlo)/dlo**2 < v and mn/((1+v)*dhi**2) >= Q(".77")
    assert dhi**2 < Q("1.6") and Q(".6")*Q("1.6")*(1+v) < 1
    assert 1-Q(".6")*(mx-dlo) >= Q(".989")
    S0, S1, Y0, Y1 = map(Q, (".93", "1.10", "3.4", "3.5"))
    assert S0 <= 1+mn-mx-Q(".77")*(mx-dlo)
    assert 1+mx+(1-2*a)*mn <= S1
    assert Y0 <= 1+2*mn and 1+2*mx <= Y1
    assert rho_hi/t+(Y1-t)*(1+S1/t)/(2*mn) <= Q(".36") < a
    assert rho_hi/t+(Y1-t)*(1+2*S1/t)/(2*mn) <= Q(".39") < 2*a-1
    assert rho_hi*S1/t**2+S1/(2*mn)+Y1*S1**2/(2*mn*t**2) <= Q(".71")
    assert 2*mn*Q(".989") > S1
    assert (2*mx-S0)*Y1 < 2*a*mn+Y1
    assert (2*mx-S0)*2*mx/(2*a*mn+t)**2 <= Q(".13")
    assert Q(".989")-Q(".71")-Q(".13") > 0
    # Derivative enclosures. At kappa=1 the bounds on U are tighter.
    lden, uden = 2*a*mn+Y0, 2*mx+Y1
    blo, bhi, by0, by1, ba = map(Q, (".408", ".468", ".085", ".101", "1.07"))
    assert blo <= ((2*a-1)*Y0-rho_hi)/uden and (Y1-q)/lden <= bhi
    assert by0 <= ((2*a-1)*2*a*mn+q)/uden**2 and (2*mx+rho_hi)/lden**2 <= by1
    assert 2*(Y1**2+mx*Y1+mx*rho_hi)/lden**2 <= ba
    u0, u1 = 2*mn-S1, 2*mx-S0
    assert Y0-2*mx*bhi >= Q("2.2")
    assert 2+2*q-2*mx*bhi-u1*ba > Q(".75")
    assert 1-u1*by1-bhi > 0
    assert 1-u0*by0-blo*(2*a-Q(".23")) <= Q(".20")
    assert Q(".20")*Q("1.6") < Q(".75") and Q(".20") < Q("2.2")*Q(".6")
    assert (1+2*dlo-rho_hi)/uden >= Q(".442")
    assert 1+4*dlo >= Q("5.932") and 2*dlo-1 >= Q("1.466")
    assert mx+dhi-1 <= Q("1.484")
    assert (Q(".23")*(1-Q("1.466")*by0)
            < Q(".442")*(1-2*Q("1.484")/Q("5.932")))
    # Endpoint identity after multiplication by d*(1+4d). Both sides
    # are polynomials of degree at most three, so four evaluations suffice.
    for d in (dlo, dhi, Q(1), Q(2)):
        y = 1+2*d
        f = y-(y-1/d)*(2*d-1)/(2*d+y)-2-1/d
        assert f*d*(1+4*d) == 2*cubic(d)
    print("Appendix B: cubic isolation, analytic margins and endpoint identity passed.")


def check_coverings(jobs, details):
    high, low, extended = boxes.run()
    assert high == (3544591, 63, {"direct": 1229874, "empty": 50, "large": 4817,
                                   "local": 301, "old": 2937, "signed": 509051,
                                   "small": 19, "state": 25247})
    assert low == (1148575, 80, {"crossing": 65912, "domain": 74740,
                                 "kink": 7988, "local": 3358, "slab": 215738,
                                 "slope": 200047, "sum": 6505})
    assert extended == (680445, 50, {"correction": 38029, "crossing": 11958,
                                     "domain": 38048, "kink": 38723,
                                     "slab": 81226, "slope": 115986, "sum": 16253})
    assert box_crosscheck.run() == ((1514765, 62), (449708, 79), (297296, 49))
    scalars.verify()
    sections.verify()
    poly_check.verify()
    assert terminal_check.check() == 2048
    print("Exact checks of signed supports, interval cuts and rounding: 2048")
    assert parallel.run("mixed", jobs, details) == ((31359767, 88), (3170240, 45), (162, 11))
    assert parallel.run("terminal", jobs, details) == ((27771, 21), (867813380, 70), (2610396285, 63),
                              (141383, 36))


def check_correction():
    # The fourth-state examples, signed permutations and both row orders.
    count = 0
    for d in [Q("1.233752"), Q("1.234"), Q(5, 4), Q(4, 3)]:
        old, matrix, noise = plane.coefficient_witness(d, d)
        target = 1+2*d+2*d*d
        for order in [(0, 1), (1, 0)]:
            for sigma in signs(2):
                def transform(v):
                    return tuple(sigma[i]*v[order[i]] for i in range(2))

                a = tuple(scaled(sigma[i], transform(matrix[order[i]])) for i in range(2))
                w = list(map(transform, noise))
                assert plane.simulate(d, "coefficients", a, w)[0] == list(map(transform, old))
                for tail in product(tuple(signs(2)), repeat=2):
                    states, modes = plane.simulate(d, "corrected", a, w+list(tail))
                    assert modes[2] == "one correction" and modes.count("one correction") == 1
                    assert max(map(norm, states)) <= target < norm(old[-1])
                    assert norm(states[4]) == norm(old[-1])-d*d/5
                    count += 1
    print("One correction, signed witness continuations through x_6:", count)
    old, a, w = plane.coefficient_witness(Q(5, 4), Q(5, 4))
    new, _ = plane.simulate(Q(5, 4), "corrected", a, w)
    assert norm(old[4]) == Q(853, 128) and norm(new[4]) == Q(813, 128)
    print("D=5/4, fourth norm without / with correction:", norm(old[4]), norm(new[4]))



def check_planar():
    count = 0
    for d in (Q(0), Q(1, 2), Q(7, 10), Q(7071, 10000), Q(9, 10), Q(1),
              Q("1.233"), Q("1.2337519")):
        for A, w in plane.prescribed_corner_tests(d):
            xs, _ = plane.simulate(d, "coefficients", A, w)
            assert max(map(norm, xs)) <= 1+2*d+2*d*d
            count += 1
    print(f"Coefficient midpoint, corner arrays through x_3: {count}")
    for d in (Q(1, 5), Q(1, 2), Q(1), Q(2), Q(10), Q(100)):
        h = 1/(100*(1+d)**2)
        hist, a, w = plane.passive_witness(d, h)
        assert norm(hist[-1]) > 1+2*d+2*d*d
    for d in (Q("1.233752"), Q("1.234"), Q(5, 4), Q(4, 3), Q(2), Q(100)):
        run = plane.coefficient_witness(d, min(d, Q(4, 3)))
        assert norm(run[0][-1]) > 1+2*d+2*d*d
    print("Fourth-state obstructions: 6 functional, 6 coefficient")
    for d in (Q("1.233"), Q("1.2337519"), Q("1.23375192852825")):
        xs, A, w = plane.coefficient_witness(d, d)
        gap = 1+2*d+2*d*d-norm(xs[-1])
        assert 0 < gap == 2*d*(1+d+d*d-2*d**3)/(1+4*d)
        for tail in product(tuple(signs(2)), repeat=2):
            history, _ = plane.simulate(d, "coefficients", A, w+list(tail))
            assert max(map(norm, history)) <= 1+2*d+2*d*d
    print("Coefficient midpoint below the cubic root: 48 continuations through x_6")
    print("Coefficient example D=2, q=4/3, x_4[1] =",
          plane.coefficient_witness(2, Q(4, 3))[0][-1][0])

    # Check posterior polygon clipping against independent active-set vertices,
    # including a degenerate point, segments, and oblique cuts.
    cases = 0
    for A in ((1, 1), (Q(-2, 3), Q(3, 5)), (-1, 0)):
        pts = plane.box(1)
        cuts = []
        for x, noise in [((1, 1), 1), ((2, -3), 0), ((-3, 2), -1),
                         ((3, 1), 1), ((0, 2), -1)]:
            y = dot(A, x)+noise
            pts = plane.slab(pts, x, y)
            cuts.append((x, y-1, y+1))
            other = vertices(2, (1, 1), slabs=cuts)
            for v in [(1, 0), (0, 1), (2, -5), (7, 2)]:
                assert plane.interval(pts, v) == plane.interval(other, v)
            cases += 1
    print("Cross-checked polygon updates:", cases)


def check_initial():
    """Axis endpoints, exact equality and both mechanisms of strict failure."""
    rng = Random(112)
    sharp = runs = bad = 0
    for d in map(Q, (0, "0.01", "0.25", "0.27429188", "0.27429189",
                     "0.4", "0.499999", "0.5", "0.500001", 1, 2, 20)):
        b = plane.first_radius(d)
        assert 0 <= b <= 2*d and (b > 0) == (0 < d < Q(1, 2))
        if b:
            assert 3*d*(1+b) <= 1+d
            assert b == 2*d or 3*d*(1+b) == 1+d
        cap = 1+2*d+2*d*d
        edge = (b, 0)
        for bounded in (False, True):
            a = ((d, -d), (-d, -d))
            w = [(1, 1), (1-2*d*b, -1), (1, 0), ZERO, ZERO]
            states, _ = plane.simulate(d, "optimal", a, w, initial=edge, bounded=bounded)
            assert states[1] == (1+b, 1)
            assert norm(states[3]) == cap == max(map(norm, states))
            if b == 2*d:
                assert norm(states[2]) == cap
            sharp += 1
            if not b:
                continue
            for i, sig, r in product((0, 1), (-1, 1), range(10)):
                origin = scaled(sig*b*(1 if r < 5 else Q(r, 10)), attacks.unit(i, 2))
                ctl = plane.Controller(d, initial=origin, bounded=bounded)
                def vector():
                    return tuple(rng.choice((Q(-1), Q(1), Q(rng.randint(-7, 7), 7)))
                                 for _ in range(2))
                a = tuple(scaled(d, vector()) for _ in range(2))
                w = [vector() for _ in range(9)]
                state = ZERO
                for t, noise in enumerate(w):
                    u = ctl.act(state)
                    if t < 2:
                        assert u == (origin if not t else ZERO)
                    if bounded:
                        assert all(len(y) <= 1 for y in ctl.strips)
                    state = plus(plus(u, apply(a, state)), noise)
                    assert norm(state) <= cap
                runs += 1
        eps = Q(1, 10**10)
        for i, sig, bad_point in product((0, 1), (-1, 1),
                                         [(b+eps, 0), (eps, -eps), (2*d+eps, 0)]):
            first = scaled(sig, bad_point if i == 0 else bad_point[::-1])
            try:
                plane.Controller(d, initial=first)
            except ValueError:
                pass
            else:
                raise AssertionError("Accepted an inadmissible first action")
            for law in (policy(first, bad), lambda path: first if len(path) == 1 else ZERO):
                witness = attacks.strict_first_attack(d, law)
                check_run(witness, law, d, cap)
                assert norm(witness[-1][-1]) > cap
                bad += 1
    assert (sharp, runs, bad) == (24, 480, 288)
    print("First actions, equalities / additional runs / strict violations:", sharp, runs, bad)


def check_optimal():
    """Private plant and noise data never enter the controller interface."""
    modes = Counter()
    total = 0
    for d in map(Q, (0, 1, "1.2337519", "1.233752", Q(4, 3), Q(3, 2), "1.999",
                     2, "2.01", Q(5, 2), 3, 5, 7, 15, 200, 1000)):
        limit = 1+2*d+2*d*d
        matrix = ((d, -d), (-d, -d))
        noise = [(1, 1), (1, -1), (1, 0), ZERO, ZERO, ZERO]
        states, _ = plane.simulate(d, "optimal", matrix, noise)
        assert norm(states[3]) == limit == max(map(norm, states))
        total += 1
        gen = Random(83)

        def value():
            return gen.choice([Q(gen.randrange(-5, 6), 5), Q(-1), Q(1), Q(0)])

        for i in range(320 if d >= 2 else 48):
            matrix = tuple((value()*d, value()*d) for _ in range(2))
            w = [(value(), value()) for _ in range(8)]
            if gen.randrange(2):
                w[0] = tuple(Q(gen.randrange(-100, 101), 100) for _ in range(2))
            if d >= 2 and i % 8 == 0:
                w[0] = tuple(value()*2/d for _ in range(2))
            states, trace = plane.simulate(d, "optimal", matrix, w)
            assert max(map(norm, states)) <= limit
            if d >= 2:
                modes.update(trace)
            total += 1
    assert min(modes[k] for k in ("large sum", "capped", "short zero", "split zero",
                                   "split", "long zero", "pivot", "switch",
                                   "switch with history", "functional", "restart")) > 0
    print("Optimal controller, fixed-matrix tests", total, "including 16 equalities")
    print("Modes for D >= 2 on the additional runs", dict(sorted(modes.items())))



def check_attacks():
    counts = Counter()
    for n in range(2, 7):
        for d in (Q(1, 7), Q(1, 3), Q(4, 5), Q(1), Q(2), Q(3), Q(11)):
            for i, z in enumerate([Q(0), Q(1, 1000), Q(1, 1)/((n-1)*d), Q(5)]):
                first = [Q(0)]*n
                first[(i+1) % n] = (-1)**i*z
                law = policy(first, i)
                kind, result = attacks.third_attack(n, d, law)
                check_run(result, law, d, attacks.third_value(n, d))
                counts["V3 "+kind] += 1
                if n == 2:
                    result = attacks.plane_attack(d, law)
                    check_run(result, law, d, 1+2*d+2*d*d)
                    counts["planar"] += 1
                result = attacks.successive_rows(n, d, law)
                check_run(result, law, d, 1+n*d**n+(1+int(d >= 1))*d**(n-1))
                counts["minors"] += 1
    print("Lower witnesses through dimension six:", dict(sorted(counts.items())))
    counts = Counter()
    for i, first in enumerate([(0, 0, 0), (1, -1, 2), (3, 1, 2),
                               (1, -4, 5), (3, -3, 3), (7, 1, -3),
                               (0, 3, 5), (Q(21, 10), 0, 0)]):
        for d in (Q(1, 4), Q(1), Q(2), Q(19)):
            law = policy(first, i)
            kind, result = attacks.three_attack(d, law)
            target = (1+8*d**3+4*d*d+2*d if norm(first) <= 2
                      else 1+8*d**3+(1+int(d >= 1))*d*d+d)
            check_run(result, law, d, target)
            counts[kind] += 1
    assert len(counts) == 4
    print("Three-dimensional branches:", dict(sorted(counts.items())))
    for n, k in [(7, 2), (9, 3), (10, 3), (13, 4)]:
        law = policy([(i % 4)-2 for i in range(n)], n+k)
        d = Q(2, 3)
        if k == 2:
            inner = attacks.plane_attack
        elif k == 3:
            def inner(radius, feedback):
                return attacks.three_attack(radius, feedback)[1]
        else:
            def inner(radius, feedback):
                return four.four_attack(radius, feedback)[1]
        result = attacks.grouped_attack(n, k, d, law, inner)
        check_run(result, law, d, 1+{2: 2, 3: 8, 4: four.TARGET}[k]*((n//k)*d)**k)
    print("Block-average embeddings with reconstructed full histories: 4")


def check_four():
    rng = Random(21)
    counts = Counter()
    for first in [(0, 0, 0, 0), (3, 0, 0, 0), (3, 3, 0, 0), (5, 5, 5, 5),
                  (Q(9, 4), Q(9, 4), Q(11, 5), 0), (5, Q(9, 4), 0, 0)]:
        for d in (Q(1, 2), Q(1), Q(2), Q(42)):
            for i in range(10):
                shifts = [[rng.randrange(-16, 17)*k for _ in range(4)]
                          for k in (0, Q(i, 15), Q(i, 5), Q(i, 5), Q(i, 5))]

                def feedback(history):
                    if len(history) == 1:
                        return first
                    shift = shifts[len(history)-1]
                    return tuple(b+x/2 for b, x in zip(shift, history[-1], strict=True))
                kind, result = four.four_attack(d, feedback)
                check_run(result, feedback, d, four.lower(d))
                counts[kind] += 1

    def reverse(history):
        return {2: (Q(199, 100),)*2+(0, 0),
                3: (Q(-198, 100), Q(-24, 5), Q(2), Q(2))}.get(len(history), four.ZERO)

    kind, result = four.four_attack(1, reverse)
    check_run(result, reverse, Q(1), four.lower(1))
    counts[kind] += 1
    for i, first in enumerate([(1, 0, -2, 2), (3, -5, 2, -2), (2, -4, -4, 4),
                               (0, -3, 0, -6), (0, -3, 0, 0)]):
        law = policy(first, -i)
        d = Q(7, 6)
        kind, result = four.four_attack(d, law)
        counts[kind] += 1
        check_run(result, law, d, four.lower(d))
    # Target the changes in the first and second observations, with a
    # predetermined feedback law for each test. These are signed coordinates.
    tiny = Q("2.0001")
    for first, u1, u2 in [
            ((tiny, 0, 0, 0), (0, Q(".9998"), 0, Q("-.9998")), four.ZERO),
            ((tiny, 0, 0, 0), (0, Q(".9999"), 0, Q("-.9999")), four.ZERO),
            ((tiny, 0, 0, 0), (0, 7, 7, 7), four.ZERO),
            ((tiny, tiny, 0, 0), (Q("2.5"), 0, 0, 0), four.ZERO),
            ((tiny, tiny, 0, 0), (Q("2.4999"), 0, 0, 0), four.ZERO),
            ((tiny, tiny, 0, 0), (Q("2.5"), 0, -5, -5), four.ZERO),
            ((tiny+2, tiny, tiny, 0), (0, 0, Q("3.99"), 0), four.ZERO),
            ((tiny+Q("2.001"), tiny, tiny, 0), (0, 1, 1, 0), four.ZERO),
            ((tiny,)*4, four.ZERO, four.ZERO),
            (four.ZERO, (3, 3, 0, 0), four.ZERO),
            (four.ZERO, (Q("2.9999"),)*2+(0, 0), four.ZERO),
            (four.ZERO, (Q("5.9998"), Q("2.9999"), Q("2.9999"), 0), four.ZERO),
            (four.ZERO, four.ZERO, (0, 0, 100, 100)),
            (four.ZERO, four.ZERO, four.ZERO)]:
        def special(history):
            return (first, u1, u2, four.ZERO, four.ZERO)[len(history)-1]
        kind, result = four.four_attack(1, special)
        check_run(result, special, Q(1), four.lower(1))
        counts[kind] += 1
    # The three projected offsets have a nonzero spread inside the small square case.
    def asymmetric(history):
        return {1: (Q("2.01"), 0, 0, 0),
                2: (0, Q(".9"), Q("-.9"), Q("-.9"))}.get(len(history), four.ZERO)
    kind, result = four.four_attack(1, asymmetric)
    assert kind == "three square sections"
    check_run(result, asymmetric, Q(1), four.lower(1))
    counts[kind] += 1
    # Extra cases for the response reversal, unequal first components,
    # the two minor fallbacks, and both sides of the square thresholds.
    near = Q("2.00001")
    u4 = (Q("5.9999"), near, near, near)
    for first, u1, u2 in [
            (four.ZERO, (Q("4.9"), 0, 0, Q("-4.9")), (-5, 0, 6, Q("3.05"))),
            ((tiny, 0, 0, 0), (0, 8, 8, 8), four.ZERO),
            ((Q("4.01"), near, near, 0), (0, Q("2.01"), Q("-2.01"), 0), four.ZERO),
            ((Q("4.01"), near, near, 0), (0, Q("1.99"), Q("-1.99"), 0), four.ZERO),
            ((tiny, tiny, tiny, 0), (Q("2.99"), Q("-2.99"), 0, 0), four.ZERO),
            ((tiny, tiny, 0, 0), (0, 4, 0, 0), four.ZERO),
            ((tiny, tiny, 0, 0), (0, Q("3.9999"), 0, 0), four.ZERO),
            ((tiny, 0, 0, 0), (0, Q("1.9999"), 0, 0), four.ZERO),
            ((tiny, 0, 0, 0), (0, Q("1.9998"), 0, 0), four.ZERO),
            (u4, (Q(1), 0, 0, 0), four.ZERO),
            (u4, (0, Q(1), 0, 0), four.ZERO),
            (u4, (0, Q(20), 0, 0), four.ZERO),
            (u4, (0, Q("-20"), 0, 0), four.ZERO)]:
        def targeted(history):
            return (first, u1, u2, four.ZERO, four.ZERO)[len(history)-1]
        kind, result = four.four_attack(1, targeted)
        check_run(result, targeted, Q(1), four.lower(1))
        counts[kind] += 1
    assert len(counts) == 15 and sum(counts.values()) == 274, counts
    print("Four-dimensional branches:", dict(sorted(counts.items())))


def check_general():
    rng = Random(782)
    trial = 0
    for n in (2, 3):
        for d in (Q(0), Q(2, 3), Q(5), Q(10**5)):
            a = [tuple(d*rng.randint(-3, 3)/3 for j in range(n)) for i in range(n)]
            w = [tuple(Q(rng.randrange(-3, 4), 3) for j in range(n)) for i in range(6)]
            for method in ["projection", "full", "window"] + (["capped"] if d else []):
                states, modes = general.simulate(n, d, method, a, w)
                if n == 2 and method == "full":
                    assert states == plane.simulate(d, "functional", a, w)[0]
                assert len(states) == len(w)+1
                trial += 1
            # Deliberately independent regressors in the switch test.
            if d == 10**5:
                cyclic = [tuple(d*int((i-1) % n == j) for j in range(n))
                          for i in range(n)]
                noise = [attacks.unit(0, n)]+[(Q(0),)*n]*(n+1)
                xs, modes = general.simulate(n, d, "capped", cyclic, noise)
                assert modes.index("after switch") == n
                assert norm(xs[n+1]) == d**n
                trial += 1
    # At least one genuinely active cap, checked both ways.
    x = (Q(10), Q(0))
    pairs = [((Q(1), Q(0)), (Q(3), Q(0)))]
    value = general.capped(x, pairs, [Q(1)], Q(3))
    assert value[1] == 28 and value[2] == (1,)
    print(f"N-dimensional controllers: {trial} runs and an active-cap primal/dual test")


def check_intermediate():
    counts = Counter()
    total = 0
    for d in (Q(4, 3), Q(3, 2), Q(7, 4), Q(2)):
        cap = 1+2*d+2*d*d
        for entries in product((-d, d), repeat=4):
            matrix = entries[:2], entries[2:]
            for kick, second in product(signs(2), repeat=2):
                noise = [kick, second, (1, -1), ZERO, (-1, 0), (1, 1),
                         (1, -1), (-1, -1), ZERO, ZERO, (0, 1)]
                xs, modes = plane.simulate(d, "intermediate", matrix, noise)
                assert max(map(norm, xs)) <= cap
                counts.update(modes)
                total += 1
        # Equality at the maximum norm test, with both components observed.
        matrix = ((d, -d), (-d, -d))
        noise = [(0, -1/(2*d*d)), (1, 1), (1, -1), (1, 1), ZERO]
        xs, modes = plane.simulate(d, "intermediate", matrix, noise)
        assert xs[2] == (1+1/(2*d), 1+1/(2*d)) and modes[2] == "zero"
        assert modes[3] == "switch with history"
        assert max(map(norm, xs)) <= cap
        counts.update(modes)
        total += 1
        # Tight width at the corner. One row of the matrix is determined.
        noise = [(1, 1), (1, -1), (1, 0), ZERO]
        xs, modes = plane.simulate(d, "intermediate", matrix, noise)
        assert modes[2] == "switch" and norm(xs[3]) == cap
        counts.update(modes)
        total += 1
    assert min(counts[m] for m in ("zero", "restart", "switch",
                                    "switch with history", "functional")) > 0
    print(f"Intermediate controller: {total} runs, {dict(sorted(counts.items()))}")


def check_storage():
    """Check projection nesting over four consecutive centering decisions."""
    rng = Random(72169)
    counts = Counter()
    trials = windows = 0
    for d in map(Q, (0, "0.01", 1, "1.2337519", "1.233752", Q(5, 4),
                     Q(4, 3), Q(3, 2), Q(7, 4), "1.999", 2, Q(7, 2), 100)):
        for name in ("optimal", "functional"):
            optimal = name == "optimal"
            cap = 1+2*d+(2 if optimal else 3)*d*d
            for j in range(32):
                def sample():
                    return tuple(rng.choice((Q(-1), Q(1), Q(0),
                                             Q(rng.randint(-7, 7), 7))) for _ in range(2))

                matrix = tuple(scaled(d, sample()) for _ in range(2))
                noise = [sample() for _ in range(11)]
                if j == 0:
                    matrix = ((d, -d), (-d, -d))
                    noise[:3] = [(1, 1), (1, -1), (1, 0)]
                elif j == 1 and Q("1.233752") <= d <= Q(4, 3) and optimal:
                    _, matrix, initial = plane.coefficient_witness(d, d)
                    noise[:4] = initial
                elif j == 1 and not optimal and d:
                    h = 1/(100*(1+d)**2)
                    hist, matrix, initial = plane.passive_witness(d, h)
                    noise[:4] = initial
                elif j == 1 and Q(4, 3) < d < 2 and optimal:
                    matrix = ((d, -d), (-d, -d))
                    noise[:4] = [(0, -1/(2*d*d)), (1, 1), (1, -1), (1, 1)]
                ctl = plane.Controller(d, name, bounded=True)
                old = []
                x = ZERO
                for t, w in enumerate(noise):
                    u = ctl.act(x)
                    counts[ctl.mode] += 1
                    centered = not optimal or ctl.phase == "functional"
                    if not centered:
                        old = []
                    for i, row in enumerate(ctl.rows):
                        assert len(ctl.strips[i]) <= (3 if centered else 2)
                        assert len(row) <= 4+2*len(ctl.strips[i])
                        for axis, lo, hi in ctl.strips[i]:
                            assert lo <= dot(matrix[i], axis) <= hi
                        for values, entry in zip(zip(*row), matrix[i]):
                            assert min(values) <= entry <= max(values)
                        for axis, intervals in old:
                            lo, hi = plane.interval(row, axis)
                            assert intervals[i][0] <= lo <= hi <= intervals[i][1]
                    if len(old) == 3:
                        windows += 1
                    if centered:
                        old.append((x, [plane.interval(row, x) for row in ctl.rows]))
                        old = old[-3:]
                    x = plus(plus(apply(matrix, x), u), w)
                    assert norm(x) <= cap
                    if not j and optimal and t == 2:
                        assert norm(x) == cap
                    if j == 1 and not optimal and d and t == 3:
                        assert x == hist[4]
                trials += 1
    assert windows and all(counts[m] for m in ("one correction", "switch",
                           "switch with history", "functional", "restart", "split", "pivot"))
    print("Bounded storage, fixed plants", trials, "four-action checks", windows)


def check_finite(large_grid=False):
    cases = [(1, Q(1), Q(1), 4), (1, Q(2), Q(1), 6),
             (2, Q(1, 8), Q(1), 1)]
    if large_grid:
        cases.append((2, Q(1, 4), Q(1), 2))
    for n, d, h, target in cases:
        w, lo, hi, info, certificate = grid.Lattice(n, d, h).solve()
        answer = 1+d if n == 1 else 1+2*d+2*d**2
        assert lo <= answer <= hi and w == target
        assert len(certificate) == info[-1][-1]
        print(f"Grid n={n} D={d} h={h} W={w}, [{lo},{hi}], "
              f"certificate sizes {[x[-1] for x in info]}")
    horizons = [(n, n*(n+1)+3) for n in range(2, 6)]
    for n, steps in horizons+[(2, 3)]:
        f = horizon.predicate(n, steps)
        assert f.count("(exists") == steps
        assert f.count("(forall") == steps+1
        assert f.count("(") == f.count(")")
        assert "x_0_" not in f
        assert f.rindex("(forall") > f.rindex("(exists")
        for t in range(steps):
            assert f.index(f"(u_{t}_0 Real)") < f.index(f"(x_{t+1}_0 Real)")
            if t:
                assert f.index(f"(x_{t}_0 Real)") < f.index(f"(u_{t}_0 Real)")
        assert f.index("(a_0_0 Real)") > f.index(f"(x_{steps}_0 Real)")
    print("Real-closed-field predicates: quantifier checks for n=2..5 (no elimination)")


def main():
    if not __debug__:
        raise SystemExit("Assertions are part of the checks. Disable -O.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--large-grid", action="store_true",
                        help="also enumerate a 618177-node planar certificate")
    parser.add_argument("-j", "--jobs", type=int, choices=range(1, 7), default=5)
    parser.add_argument("--details", help="existing empty output directory")
    args = parser.parse_args()
    check_constants()
    check_analytic_bounds()
    reflection.run()
    check_coverings(args.jobs, args.details)
    check_planar()
    check_correction()
    check_optimal()
    check_initial()
    check_storage()
    check_attacks()
    check_four()
    boundaries.run()
    check_general()
    check_intermediate()
    check_finite(args.large_grid)
    print("All requested finite checks passed.")


if __name__ == "__main__":
    main()
