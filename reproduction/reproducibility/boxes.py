"""Closed rational subdivisions for the planar induction (Appendix B).

Each call of a test either certifies a whole box or asks for a subdivision.
The corner tests invoke analytic arguments in the paper. The depth limit
raises an error, and is never used to close a box.
"""
from collections import Counter
from fractions import Fraction as Q

ZERO, ONE = Q(0), Q(1)
SMALL = Q("1.234"), Q(".810")
EXTENDED = Q(4, 3), Q(3, 4)


def phi(x):
    return 1+x+max(ZERO, x-1)**2/4


def quadratic(x, y, a):
    """Maximum of u*(x-y*u) over 0<=u<=a for nonnegative x,y,a."""
    u = a if not y else min(a, x/(2*y))
    return u*(x-y*u)


def high(box):
    """Variables f,e,s,t. The cap on the coefficient a can depend on signs."""
    D, q = EXTENDED
    T, target = 2*(1+D), 2*(1+q)
    P = 1+D*T
    (f, F), (e, E), (s, S), (t, H) = box
    if f*s+e*t > T:
        return "old"
    if f:
        S = min(S, (T-e*t)/f)
    if e:
        H = min(H, (T-f*s)/e)
    M = N = D*P
    if 2*e >= 1:
        h = 1/e-f
        Z = phi(D*h)
        S = min(S, Z)
        M = D*Z
    elif 2*f >= 1:
        S = min(S, phi(D*(2-f))+D*P*(1-2*e))
    if S < s or H < t:
        return "state"
    if f:
        M = min(M, (P-s)/(2*f))
    if e:
        N = min(N, (P-s)/(2*e))
    if 2*e >= 1 and s > 1:
        for _ in range(2):
            if M <= 0:
                return "empty"
            z = h-(s-1)/M
            if z < 0:
                return "empty"
            if z < q:
                M = min(M, D+D*D*z)
    if 2*e > 1:
        N = min(N, (1+M-s)/(2*e-1))
    if M < 0 or N < 0:
        return "empty"
    if 2*f >= 1 and 3*e >= 1 and 2*e < 1:
        x = D*(1/e-f)
        if x <= 3 and s > phi(x) and s > 1+(1-f)*M+(Q(1, 2)-e)*N:
            M = min(M, D*phi(D*(1/(2*e)-f)))
    M, N = max(M, Q(1, 10**6)), max(N, Q(1, 10**6))
    j = max(ZERO, s-1+min(ZERO, (2*f-1)*M), t-1-M)
    if 2*f >= 1:
        j = max(j, (s-1+(2*f-1)*(t-1))/(2*f))
    if j > N:
        return "empty"
    u = min(q, max(ZERO, j-D)/D**2)
    z = M-min(u*j, u*M/(1+u))
    rate = min(s/M, t/N)
    w = min(q, max(ZERO, t-1)/D)
    loss = max(ZERO, rate*(t-1), s*(s+t-2-2*(1-e)*N)/(2*M),
               min(t*w, s*w/(1+w)))
    divisor = N if t-1 > z else j
    if divisor:
        loss = max(loss, t*(divisor+t-1-z)/(2*divisor))

    g, y, Y = q+F*S, e*t, E*H
    if Y >= q+f*s:
        v = min(T, S+H-loss)
        upper = min(E, g/t) if t else E
        if E*v-(2-E)*max(q, y-F*S) > 2 or (E+upper)*(q+v) > 2*target:
            return None
    if y > g:
        return "large"
    if S <= 1:
        return "small"
    if min(f, e) >= Q(".996"):
        return "local"

    def passes(deficit, cap):
        # The estimate combining y terms has no division.
        if F*g+E*(q+S)+(1-F)*min(g, Y)-e*deficit <= target:
            return True
        bound = min(cap*(g-y), quadratic(g, S, cap), quadratic(g+Y, 2*s, cap))
        if s and g <= 2*y+Y:
            bound = min(bound, (g-y)*(y+Y)/(2*s))
        return bound+E*(q+min(T, S+H-deficit)) <= target

    if passes(loss, F):
        return "direct"
    if 2*e >= 1 and s > 1 and h > 0:
        mu = (s-1)/h
        aligned = max(loss, rate*(2*f*mu+s-2-H)/2)
        opposite = min(F, Z/(s*mu))
        if passes(aligned, F) and passes(loss, opposite):
            return "signed"
    return None


def prove(check, root, weights):
    todo = [(root, 0)]
    counts = Counter()
    nodes = depth_max = 0
    while todo:
        cell, depth = todo.pop()
        nodes += 1
        depth_max = max(depth_max, depth)
        reason = check(cell)
        if reason:
            counts[reason] += 1
            continue
        if depth > 125:
            raise ArithmeticError(f"Uncertified box {cell}")
        widths = [w*(v-u) for w, (u, v) in zip(weights, cell, strict=True)]
        i = widths.index(max(widths))
        l, h = cell[i]
        m = (l+h)/2
        for child in ((l, m), (m, h)):
            todo.append((cell[:i]+(child,)+cell[i+1:], depth+1))
    if nodes != 2*sum(counts.values())-1:
        raise ArithmeticError("The binary partition is incomplete")
    print(check.__name__, nodes, "nodes,", sum(counts.values()),
          "leaves, maximum depth", depth_max, dict(sorted(counts.items())), flush=True)
    return nodes, depth_max, counts



def prove_high():
    d = EXTENDED[0]
    P = 1+2*d*(1+d)
    return prove(high, ((ZERO, ONE),)*2+((ZERO, P),)*2, (6, 7, 3, 2))

def support(x, y, lower, upper, u, budget):
    """Bound z*x+y/max(1,z+u) for lower<=z<=upper, with an old budget."""
    def value(z):
        return z*x+y/max(ONE, z+u)

    kink = max(lower, min(upper, 1-u))
    return min(budget, max(value(kink), value(upper)))


def low(box, extended):
    """Variables m,n,s,t,a. K and R in the article are bounded by k,r."""
    D, q = EXTENDED if extended else SMALL
    T, target = 2+2*D, 2+2*q
    P = 1+D*T
    R = D*P
    (m, M), (n, N), (s, S), (t, H), (a, A) = box
    if (not extended and min(m, n) >= Q("1.20") and max(M, N) <= Q("1.25")
            and a >= Q(".98") and t >= Q("3.3")):
        return "local"
    u = min(q, max(ZERO, m-D)/D**2)
    v = min(q, max(ZERO, n-D)/D**2)
    L = support(M, N, a, ONE, u, P-1)
    xi = max(ZERO, m+n-2*D-(1-a)*(R-m)/a)
    G = (R-n)/(R-n+xi) if xi else ONE
    J = support(N, M, ZERO, G, v, P-1)
    limit = 1+L-2*a*m
    S, H = min(S, limit), min(H, 1+J)
    goal = target/A-q
    if s > S or t > H or S+H <= goal:
        return "domain"
    s, t = max(s, goal-H), max(t, goal-S)
    k = min(H, T-a*s, H/(a+u), H/(a+min(q, max(ZERO, s-1)/D)))
    if n:
        k = min(k, H*(1+M)/n, H*(1+L-s)/(2*n))
    if k+S <= goal:
        return "sum"
    r = 2*A
    if t:
        r = min(r, (q+T)/t)
        if m and n:
            r = min(r, q/t+(1+J-t)*(1/n+S/(t*m))/2)
    c = 2*a-1-r
    val = k-min(c*s, c*S)
    if val <= goal:
        return "slope"
    if k+(1-2*a)*s+r*k/a <= goal:
        return "kink"
    if not n:
        return None
    offset = H*limit/(2*n)
    slope = r+H/(2*n)
    extra = max(ZERO, r/a-1)*max(ZERO, k-a*s)
    slab = slope*S+offset+extra
    if slab <= goal:
        return "slab"
    val = min(val, slab)
    if c > 0:
        val = min(val, (slope*k+c*offset)/(slope+c))
        if val <= goal:
            return "crossing"
    if not extended or val > goal+Q(".20"):
        return None
    # A possible violation has to occur on a history with the correction.
    if (min(m, s) <= 0 or S > Q("1.4") or t < 3 or H > 4 or m*t < S*N
            or 1+J-t > Q(".32")*min(m, n) or r > a
            or slab-(2*a-1)*s > goal):
        return None
    bound = Q(".20")+(1+L-s)*H/(2*n)
    if bound > Q("4.466"):
        return None
    if quadratic(Q(".812")+bound+Q(".53")*S, m*t/N, ONE) > Q("3.5"):
        return None
    return "correction"


def low_small(box):
    return low(box, False)


def low_extended(box):
    return low(box, True)


def prove_low(extended):
    d, _ = EXTENDED if extended else SMALL
    P = 1+2*d*(1+d)
    check = low_extended if extended else low_small
    start = Q(".64") if extended else Q(".68")
    return prove(check, ((ZERO, d*P),)*2+((ZERO, P),)*2+((start, ONE),),
                 (4, 4, 3, 4, 25))


def run():
    return prove_high(), prove_low(False), prove_low(True)


if __name__ == "__main__":
    run()
