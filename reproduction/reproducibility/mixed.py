"""Second successor after switching from zero controls, 4/3 <= D <= 2.

All variables are interval endpoints in units of 1/S except determinants,
whose endpoints have denominator S**2. Every cut retains all feasible
points, including boundary points. No floating-point operations are used.
"""
from collections import deque
from concurrent.futures import FIRST_COMPLETED, ProcessPoolExecutor, wait
from itertools import product
from multiprocessing import get_context

from support import (Q, S, UNIT, ceil, contract, determinant, measured,
                     negative, norm_floor, projection, support)

WEIGHTS = (4, 4, 3, 3, 8, 8)
MODES = ("short", "wide", "small")


def test(cell, signs, mode):
    z, t, v, w, a, b = cell
    sz, sv = signs
    q = Q[0]
    if mode == "small":
        lower = 14*S//3
        v, w = (max(v[0], lower-w[1]), v[1]), (max(w[0], lower-v[1]), w[1])
        if v[1]+w[1] < lower:
            return None
        q = max(q, 2*S*S//(v[1]+w[1]-2*S))
    else:
        z, t = norm_floor(z, t, S)
        v, w = norm_floor(v, w, 5*S//4)
        v, w = (max(v[0], 2*S-w[1]), v[1]), (max(w[0], 2*S-v[1]), w[1])
    if any(lo > hi for lo, hi in (z, t, v, w)):
        return None
    res = contract(z, t, a, b, sz, S)
    if res is None:
        return None
    z, t, a, b = res
    res = contract(v, w, a, b, sv, Q[1])
    if res is None:
        return None
    v, w, a, b = res
    g, gmax = projection(a, b, z, t, sz, S)
    r, rmax = projection(a, b, v, w, sv, Q[1])
    if g > S or r > Q[1]:
        return None
    vmax = S+ceil((S-a[0])*z[1]+(S-b[0])*t[1], S)-g
    v = v[0], min(v[1], vmax)
    w = w[0], min(w[1], S+z[1]+t[1])
    if v[0] > v[1] or w[0] > w[1]:
        return None
    q = max(q, r)
    # Constrain |det(V,Z)| using the two evaluations of d.
    raw = determinant(v, w, sv, z, t, sz)
    high = max(raw[1], -raw[0])
    if a[0]:
        high = min(high, ceil(S*(rmax*t[1]+gmax*w[1]), a[0]))
    if b[0]:
        high = min(high, ceil(S*(rmax*z[1]+gmax*v[1]), b[0]))
    low = max(0, raw[0], -raw[1])
    if low > high:
        return None
    args = v, w, z, t, (low, high), sz*sv
    F = support(v, w, z, t, high, S-g//2, S-a[0]//2, S-b[0]//2)
    G = support(v, w, z, t, high, S)
    pos = measured(*args, v)
    neg = measured(*args, negative(v))
    R = min(G, ceil(pos[1]+neg[1], 2))
    if mode == "wide":
        if 3*R < 14*S:
            return None
        q = max(q, 2*S*S//(R-2*S))
    F = min(F, R-r)
    goal = 2*S*S+q*(2*S-a[1]-b[1])

    def passed():
        if a[1]*(F-r)+b[1]*G <= goal:
            return True
        if not b[0]:
            return False
        # Second upper bound, keeping the factor 1-b on the right.
        c = F-2*g+ceil(2*(S-b[0])*(b[0]+gmax), b[0])
        return c*(a[1] if c >= 0 else a[0]) <= (S-b[1])*(q+2*(S-gmax))

    if passed():
        return None
    G = min(G, ceil(measured(*args, w)[1]+measured(*args, negative(w))[1], 2))
    if passed():
        return None
    caps = S-a[0], S-b[0], S-g
    U = measured(*args, v, *caps)[1]
    L = measured(*args, negative(v), *caps)[1]
    if U+L < 0:
        return None
    F = min(F, ceil(max(U+neg[1], L+pos[1]), 2))
    if passed():
        return None
    if mode == "short":
        F = min(
            F, max(U+ceil(neg[1]-pos[0], 2), L+ceil(pos[1]-neg[0], 2)))
        if passed():
            return None
    return z, t, v, w, a, b


BUDGET = 32768


def root(mode, signs):
    if mode not in MODES or len(signs) != 2 or not set(signs) <= {1, -1}:
        raise ValueError((mode, signs))
    z = UNIT if mode == "small" else (0, 6*S)
    v = (0, S+2*z[1])
    return (z, z, v, v, UNIT, UNIT), 0


def chunk(key, item, budget):
    """The only change to DFS is returning the untested stack on exhaustion."""
    mode, signs = key
    stack = [item]
    leaves = splits = depth = 0
    while stack and leaves+splits < budget:
        cell, level = stack.pop()
        cut = test(cell, signs, mode)
        if cut is None:
            leaves += 1
            depth = max(depth, level)
            continue
        lengths = [d*(hi-lo) for d, (lo, hi) in zip(WEIGHTS, cut, strict=True)]
        i = lengths.index(max(lengths))
        lo, hi = cut[i]
        mid = (lo+hi)//2
        if not lo < mid < hi or level >= 120:
            raise ArithmeticError((mode, signs, cell, cut))
        splits += 1
        for half in ((lo, mid), (mid, hi)):
            stack.append((cut[:i]+(half,)+cut[i+1:], level+1))
    return leaves, splits, depth, stack


def forest(keys, jobs, budget=BUDGET):
    if not 1 <= jobs <= 6 or budget < 1 or len(set(keys)) != len(keys):
        raise ValueError("invalid worker count, budget or duplicate signed root")
    ready = deque((key, root(*key)) for key in keys)
    totals = {key: [0, 0, 0, 0] for key in keys}
    active = {}
    with ProcessPoolExecutor(max_workers=jobs, mp_context=get_context("spawn")) as pool:
        try:
            while ready or active:
                while ready and len(active) < 2*jobs:
                    key, item = ready.popleft()
                    active[pool.submit(chunk, key, item, budget)] = key
                finished, _ = wait(active, return_when=FIRST_COMPLETED)
                for future in finished:
                    key = active.pop(future)
                    count, splits, depth, pending = future.result()
                    if (count+len(pending) != splits+1 or
                            (pending and count+splits != budget) or
                            not 1 <= count+splits <= budget):
                        raise ArithmeticError("incomplete partial binary tree")
                    ready.extend((key, node) for node in pending)
                    acc = totals[key]
                    acc[0] += count
                    acc[1] += splits
                    acc[2] = max(acc[2], depth)
                    acc[3] += 1
        except BaseException:
            for other in active:
                other.cancel()
            raise
    for key, (count, splits, depth, tasks) in totals.items():
        if count != splits+1 or tasks < 1 or not 0 <= depth <= 120:
            raise ArithmeticError(f"incomplete signed root: {key}")
    return {key: tuple(value) for key, value in totals.items()}


def compute(jobs):
    keys = [(mode, sg) for mode in MODES for sg in product((1, -1), repeat=2)]
    return forest(keys, jobs)
