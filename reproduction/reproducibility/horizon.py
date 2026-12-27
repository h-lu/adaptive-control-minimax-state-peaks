"""Generate the real-closed-field formula for V_T(D) <= L in SMT-LIB.

The emitted benchmark is an open family in the two parameters D and L,
with their values declared as constants. Its assertion defines a region,
so a bare satisfiability check would not compute a minimax value. This
module never calls a solver. Use quantifier elimination on the predicate
for symbolic evaluation, or substitute specific exact parameters.
"""
from argparse import ArgumentParser


def vector(prefix, t, n):
    return [f"{prefix}_{t}_{i}" for i in range(n)]


def quantify(kind, variables, body):
    binders = " ".join(f"({v} Real)" for v in variables)
    return f"({kind} ({binders})\n{body})"


def box_test(term, width):
    return f"(and (<= (- {width}) {term}) (<= {term} {width}))"


def predicate(n, steps):
    """One shared matrix is tested last. The policy never observes it."""
    if min(n, steps) <= 0:
        raise ValueError("Positive dimension and horizon required")
    plant = [vector("a", i, n) for i in range(n)]
    feasible = [box_test(a, "D") for row in plant for a in row]
    safe = []
    for t in range(steps):
        old = vector("x", t, n)
        new = vector("x", t+1, n)
        action = vector("u", t, n)
        for i in range(n):
            items = [f"(* {a} {x})" for a, x in zip(plant[i], old, strict=True)]
            residual = f"(- {new[i]} {action[i]})"
            if t:
                residual = f"(- {residual} {' '.join(items)})"
            feasible.append(box_test(residual, 1))
            safe.append(box_test(new[i], "L"))
    legal = "(and\n" + "\n".join(feasible) + ")"
    conclusion = "(and\n" + "\n".join(safe) + ")"
    inner = quantify("forall", [a for row in plant for a in row],
                     f"(=> {legal}\n{conclusion})")
    for t in reversed(range(steps)):
        inner = quantify("forall", vector("x", t+1, n), inner)
        inner = quantify("exists", vector("u", t, n), inner)
    return f"(and (>= D 0) (>= L 0)\n{inner})"


def emit(n, steps):
    return ("(set-logic NRA)\n(declare-const D Real)\n(declare-const L Real)\n"
            + "(assert " + predicate(n, steps) + ")\n")


if __name__ == "__main__":
    args = ArgumentParser(description=__doc__)
    args.add_argument("n", type=int)
    args.add_argument("--steps", type=int)
    options = args.parse_args()
    steps = options.n*(options.n+1)+3 if options.steps is None else options.steps
    print(emit(options.n, steps), end="")
