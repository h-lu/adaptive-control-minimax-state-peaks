"""Exact checks for the clipped pivot and the positive projection estimate."""
from itertools import product
from math import comb
from exact_poly import (bisect, cone, coordinates, degree4, region, variables)


PIVOT = ("1+L", "1-L", "2+S", "2+L", "2-L", "2-S")


def endpoints(case):
    """Choose p=0, p=1 or k=+/-1, also k=0 in the sign split.
    L denotes a >= b and S denotes a <= b. The coordinate u is |r|.
    """
    a, b, u, one = coordinates(3)
    order = a-b if case[-1] == "L" else b-a
    for sig in (-1, 1):
        r = sig*u
        faces = [("zero", (b-a,), -1),
                 ("one", (a+b-r, b+r-a), 0),
                 ("right", (u-sig*(a+b), sig*(a+b)), 1),
                 ("left", (u-sig*(a-b), sig*(a-b)), -1)]
        if case == "2-S":
            faces += [("center", (u-sig*a, sig*a), side) for side in (-1, 1)]
        for kind, tests, side in faces:
            for ks in ((1, -1) if kind == "one" and case == "2-S" else (side,)):
                planes = (order,)+tests
                if kind == "one" and ks:
                    planes += (ks*(r-a),)
                cell = region(3, planes)
                if cell:
                    for t in cone(*cell, 3):
                        yield sig, kind, ks, t


def pivot_form(case, sig, kind, ks, z, signs):
    """Return four times the claimed gap times a positive denominator.
    The last coordinate of z is the homogenizing variable.
    """
    a, b, u, t = z
    r = sig*u
    den, p, k = {
        "zero": (b, 0*t, -a),
        "one": (b, b, r-a),
        "right": (u, sig*(a+b), u),
        "left": (u, sig*(a-b), -u),
        "center": (u, sig*a, 0*t)
    }[kind]
    h0, m0, e0, f0, w0, y0 = signs
    if case[0] == "1":
        h, m, w = h0*(t-a), m0*(t-b), w0*(t-u)
        e, f, y = e0*t, f0*t, y0*t
        c = 2*t-b
    else:
        h, m, w = h0*t, m0*t, w0*t
        e, f, y = e0*(t-a), f0*(t-b), y0*(t-u)
        c = 2*t-a
    if case == "2-S":
        h = b-a if h0 < 0 else t
        m = 0*t if m0*ks > 0 else m0*t
        w = 0*t if w0 > 0 else -t
    det_term = (h*f-m*e)*r+(a*f-b*e)*w+(b*h-a*m)*y
    theta = h*den+m*k+w*p
    slope = (f-c)*den-m*k-w*p
    ps = a*theta+b*(e*den+f*k+y*p)
    margin = 2*t*t*t+(det_term if case[1] == "+" else -det_term)
    gap = 4*margin*den-2*slope*t*t
    if case == "1+L":
        gap = gap-t*ps
    if case in ("2+L", "2+S"):
        gap = gap-2*t*ps
    if case == "2-L":
        gap = gap-b*(t-u)*(t*den+theta)
    if case == "2-S" and ks > 0:
        gap = gap+2*(t-b)*ps
    return gap


def check_pivot(case):
    count = roots = depth = 0
    for sig, kind, side, t in endpoints(case):
        roots += 1
        for signs in product((-1, 1), repeat=6):
            stack = [(t, 0)]
            while stack:
                cell, level = stack.pop()
                gap = pivot_form(case, sig, kind, side, variables(cell), signs)
                assert gap.keys() <= degree4(4)
                if min(gap.values(), default=0) >= 0:
                    count += 1
                    depth = max(depth, level)
                elif level == 4:
                    raise ArithmeticError((case, sig, kind, side, signs, cell))
                else:
                    stack.extend((sub, level+1) for sub in bisect(cell))
    assert count >= roots*64 > 0
    return roots, count, depth


# For the cube tests the expressions are in four independent variables
# and need not be homogeneous. Use explicit exponent tuples.
class Tensor(dict):
    @staticmethod
    def lift(n):
        return Tensor({(0, 0, 0, 0): n}) if isinstance(n, int) else n

    def __add__(self, other):
        t = Tensor(self)
        for j, c in self.lift(other).items():
            t[j] = t.get(j, 0)+c
        return t

    __radd__ = __add__

    def __neg__(self):
        return Tensor({j: -c for j, c in self.items()})

    def __sub__(self, other):
        return self+(-other)

    def __rsub__(self, other):
        return (-self)+other

    def __mul__(self, other):
        t = Tensor()
        for i, c in self.items():
            for j, d in self.lift(other).items():
                k = tuple(x+y for x, y in zip(i, j))
                t[k] = t.get(k, 0)+c*d
        return t

    __rmul__ = __mul__

    def bernstein(self):
        # Multiply by (X+Y)^n after each variable X/(X+Y) is substituted.
        entries = {j: c for j, c in self.items() if c}
        for axis in range(4):
            n = max(j[axis] for j in entries)
            out = {}
            for j, c in entries.items():
                for i in range(j[axis], n+1):
                    k = j[:axis]+(i,)+j[axis+1:]
                    out[k] = out.get(k, 0)+c*comb(n-j[axis], i-j[axis])
            entries = out
        return entries


def positive_form(group, branch, e, sign_m, test, variables4):
    """Clear the denominator of A by multiplying the gap by its cube."""
    x, b, H, R = variables4
    if group == "short":
        A, den = branch+x, 2
    elif test == 3:
        A, den = (x if branch == 0 else 1+b*x), 1+b
    else:
        A, den = x, 1
    a = b*A
    F = H*R
    h, f = (1-b)*den+(b*den-a)*H, den-(b*den-a)*F
    m = sign_m*(1-b)
    P = e*den*den-A*((2-b)*den-h)
    Q = (2-b)*den-f-A*m
    B = b*(P+A*Q)
    cross = 2*a-b*den if group == "short" else A*(1+b)-den
    r = (-den, 0, a, cross)[test]
    u = -r if test == 0 or (test == 3 and branch == 0) else r
    if group == "short":
        cap = b*den-r if test == 2 or (test == 1 and branch == 0) else 2*(b*den-a)
    else:
        cap = 0 if test == 0 else b*den-r
    return (2*den*den*den-(H-F)*cap*B-b*Q*den*den
            -(P*m-Q*f)*r-b*e*P*(den-u))


def positive_cases(group):
    for branch, e, sign_m, test in product(range(2), (-1, 1), (-1, 1), range(4)):
        if group == "long" and branch and test != 3:
            continue
        yield group, branch, e, sign_m, test


def check_positive(group):
    inputs = [Tensor({tuple(int(i == j) for i in range(4)): 1}) for j in range(4)]
    total = terms = 0
    for case in positive_cases(group):
        coeff = positive_form(*case, inputs).bernstein()
        assert min(coeff.values()) >= 0
        total += 1
        terms += len(coeff)
    return total, terms


def verify():
    for case in PIVOT:
        print("Pivot", case, check_pivot(case))
    for group in ("short", "long"):
        print("Positive projection", group, check_positive(group))


if __name__ == "__main__":
    verify()

