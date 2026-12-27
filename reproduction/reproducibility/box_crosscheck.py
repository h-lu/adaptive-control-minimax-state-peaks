"""Independent coverings for the coefficient theorem (Appendix B).

Use integer coordinates in units of 1/B. All divisions have an explicit
direction. The algorithm uses different splits from boxes.py. It can discard
a box by a slightly different subset of the inequalities proved there.
"""
from collections import Counter

# The grid exactly represents all constants of both parameter ranges.
B = 27 * 10**11
D, Q = 4*B//3, 3*B//4
T = 2*(B+D)
P = B+D*T//B
R = D*P//B
GOAL = 2*(B+Q)
assert D*T % B == D*P % B == 0


def up(numerator, denominator=B):
    """Ceiling of a rational number, allowing a signed numerator."""
    if denominator <= 0:
        raise ArithmeticError("Expected a positive denominator")
    return -((-numerator)//denominator)


def phi(x):
    return B+x+up(max(0, x-B)**2, 4*B)


def quad(linear, square, end):
    # Multiply through before dividing, including at a stationary point.
    if 2*square*end <= linear*B:
        return up(end*(linear*B-square*end), B*B)
    return up(linear*linear, 4*square)


def high(lo, hi):
    f, e, s, t = lo
    F, E, S, H = hi
    if f*s+e*t > T*B:
        return True
    if f:
        S = min(S, up(T*B-e*t, f))
    if e:
        H = min(H, up(T*B-f*s, e))
    M, N = R, R
    if 2*e >= B:
        h = up(B*B, e)-f
        Z = phi(up(D*h))
        S = min(S, Z)
        M = up(D*Z)
    elif 2*f >= B:
        S = min(S, phi(up(D*(2*B-f)))+up(R*(B-2*e)))
    if S < s or H < t:
        return True
    if f:
        M = min(M, up(B*(P-s), 2*f))
    if e:
        N = min(N, up(B*(P-s), 2*e))
    if 2*e >= B and s > B:
        for _ in range(2):
            if M <= 0:
                return True
            z = h-(s-B)*B//M
            if z < 0:
                return True
            if z < Q:
                M = min(M, D+up(D*D*z, B*B))
    if 2*e > B:
        N = min(N, up(B*(B+M-s), 2*e-B))
    if min(M, N) < 0:
        return True
    if 2*f >= B and 3*e >= B and 2*e < B:
        z0 = up(B*B, e)-f
        if (D*z0 <= 3*B*B and s > phi(up(D*z0))
                and (s-B)*B > (B-f)*M+(B//2-e)*N):
            M = min(M, up(D*phi(up(D*(up(B*B, 2*e)-f)))))
    M, N = max(M, 1), max(N, 1)
    # Lower enclosures for the loss. Positive factors are rounded down.
    rate = min(s*B//M, t*B//N)
    loss = max(0, rate*(t-B)//B,
               s*((s+t-2*B)*B-2*(B-e)*N)//(2*M*B))
    lb = max(0, s-B+min(0, (2*f-B)*M//B), t-B-M)
    if f*2 >= B:
        lb = max(lb, ((s-B)*B+(2*f-B)*(t-B))//(2*f))
    if lb > N:
        return True
    u = drop(lb)
    z = M-min(u*lb//B, u*M//(B+u))
    if t-B > z:
        loss = max(loss, t*(N+t-B-z)//(2*N))
    elif lb:
        loss = max(loss, t*(lb+t-B-z)//(2*lb))
    u = min(Q, max(0, t-B)*B//D)
    loss = max(loss, min(t*u//B, s*u//(B+u)))
    g, y, Y = Q+up(F*S), e*t//B, up(E*H)
    if E*H >= Q*B+f*s:
        v = min(T, S+H-loss)
        if E*v-(2*B-E)*max(Q, y-up(F*S)) > 2*B**2:
            return False
        ratio = min(E, up(g*B, t)) if t else E
        if (E+ratio)*(Q+v) > 2*B*GOAL:
            return False
    if y > g or S <= B or 1000*min(f, e) >= 996*B:
        return True

    def safe(L, A):
        maximum = min(up(A*(g-y)), quad(g, S, A), quad(g+Y, 2*s, A))
        if s and g <= 2*y+Y:
            maximum = min(maximum, up((g-y)*(y+Y), 2*s))
        if maximum*B+E*(Q+min(T, S+H-L)) <= B*GOAL:
            return True
        # f(g-y) bound plus e(q+r), combine et as (1-f)y.
        return F*g+E*(Q+S)+(B-F)*min(g, Y)-e*L <= B*GOAL

    if safe(loss, F):
        return True
    if 2*e >= B and s > B and h > 0:
        mu = (s-B)*B//h
        cap = min(F, up(Z*B*B, s*mu)) if mu else F
        extra = rate*(2*f*mu//B+s-2*B-H)//(2*B)
        return safe(max(extra, loss), F) and safe(loss, cap)
    return False


def drop(x):
    return min(Q, max(x-D, 0)*B*B//(D*D))


def low(lo, hi, extended):
    d, q = (D, Q) if extended else (1234*B//1000, 81*B//100)
    budget = 2*(B+d)
    p = B+d*budget//B
    total = d*p//B
    assert d*budget % B == d*p % B == 0

    def decay(x):
        return min(q, max(x-d, 0)*B*B//(d*d))

    m, n, s, t, a = lo
    M, N, S, H, A = hi
    if (not extended and 5*min(m, n) >= 6*B and 4*max(M, N) <= 5*B
            and 50*a >= 49*B and 10*t >= 33*B):
        return True
    u = decay(m)
    l = max(a, B-u)
    L = min(p-B, max(M+up(N*B, B+u), up(M*l)+up(N*B, l+u)))
    xi = m+n-2*d-up((B-a)*(total-m), a)
    G = up(B*(total-n), total-n+xi) if xi > 0 else B
    v = decay(n)
    if G+v > B:
        J = max(M+up(N*(B-v)), up(N*G)+up(M*B, G+v))
    else:
        J = M+up(N*G)
    limit = B+L-(2*a*m)//B
    S, H = min(S, limit), min(H, p, B+J)
    goal = 2*(B+q)*B//A-q
    if s > S or t > H or S+H <= goal:
        return True
    s, t = max(s, goal-H), max(t, goal-S)
    coeff = max(B, a+u, a+max(0, min(q, (s-B)*B//d)))
    k = min(up(H*B, coeff), budget-(a*s)//B)
    if n:
        k = min(k, up(H*(B+M), n), up(H*(B+L-s), 2*n))
    if k+S <= goal:
        return True
    r = 2*A
    if t:
        r = min(r, up((q+budget)*B, t))
        if m and n:
            # A width bound with J clipped by the earlier row budget.
            w = min(p, B+J)-t
            r = min(r, up(q*B, t)+up(w*B*(t*m+S*n), 2*t*m*n))
    c = 2*a-B-r
    if k*B-min(c*S, c*s) <= B*goal:
        return True
    if k+up((B-2*a)*s)+up(r*k, a) <= goal:
        return True
    if not n:
        return False
    base = up((limit+S)*H, 2*n)
    extra = up(max(0, r-a)*max(0, k-a*s//B), a)
    slab = up(r*S)+base+extra
    if slab <= goal:
        return True
    val = min(k-min(c*S, c*s)//B, slab)
    if c > 0:
        slope = r+up(H*B, 2*n)
        offset = up(limit*H, 2*n)
        val = min(val, up(slope*k+c*offset, slope+c))
        if val <= goal:
            return True
    if not extended or val > goal+B//5:
        return False
    if (m*s == 0 or 5*S > 7*B or t < 3*B or H > 4*B or m*t < S*N
            or 25*(B+J-t) > 8*min(m, n) or r > a
            or B*(slab-goal) > (2*a-B)*s):
        return False
    bound = B//5+up((B+L-s)*H, 2*n)
    x = 812*B//1000+bound+up(53*S, 100)
    return 1000*bound <= 4466*B and 2*quad(x, m*t//N, B) <= 7*B


def low_small(lo, hi):
    return low(lo, hi, False)


def low_extended(lo, hi):
    return low(lo, hi, True)


def partition(test, bottom, top, weights):
    leaves = Counter()

    def visit(lo, hi, depth):
        if test(lo, hi):
            leaves[depth] += 1
            return
        # Prefer the last tied axis. Round the midpoint down on the fixed
        # grid and include it in both children.
        k = max(range(len(lo)), key=lambda j: (weights[j]*(hi[j]-lo[j]), j))
        mid = (lo[k]+hi[k])//2
        if not lo[k] < mid < hi[k] or depth >= 130:
            raise ArithmeticError(f"Uncertified box {lo}, {hi}")
        visit(lo, hi[:k]+(mid,)+hi[k+1:], depth+1)
        visit(lo[:k]+(mid,)+lo[k+1:], hi, depth+1)

    visit(bottom, top, 0)
    print("Integer covering", test.__name__, sum(leaves.values()), "leaves,",
          "maximum depth", max(leaves), flush=True)
    return sum(leaves.values()), max(leaves)


def run():
    a = partition(high, (0,)*4, (B, B, P, P), (5, 8, 4, 2))
    d = 1234*B//1000
    p = B+2*d*(B+d)//B
    total = d*p//B
    b = partition(low_small, (0, 0, 0, 0, 17*B//25),
                  (total, total, p, p, B), (5, 5, 3, 4, 24))
    c = partition(low_extended, (0, 0, 0, 0, 16*B//25),
                  (R, R, P, P, B), (5, 5, 3, 4, 24))
    return a, b, c


if __name__ == "__main__":
    run()
