"""Verify the two successor coverings against the frozen serial transcript."""
import argparse
import hashlib
from itertools import product
import json
from pathlib import Path
import sys

import mixed
import terminal

BASE = Path(__file__).resolve().parents[1]
REFERENCE = BASE / "reference/serial.txt"
SERIAL_SHA256 = "bebb698ca9c94c1e32393ab1691b8a6f871e211864c6e92d056f3652d86b17e6"
STAGES = ("mixed", "terminal")


def reference(stage):
    data = REFERENCE.read_bytes()
    if hashlib.sha256(data).hexdigest() != SERIAL_SHA256:
        raise ValueError("unknown serial report")
    start = data.index(b"short (1, 1) (")
    split = data.index(b"C++ operations checked")
    end = data.index(b"Coefficient midpoint, corner arrays")
    return data[start:split] if stage == "mixed" else data[split:end]


def summarize(stage, rows, probes):
    second = stage == "mixed"
    domains = mixed.MODES if second else terminal.DOMAINS
    budget = mixed.BUDGET if second else terminal.BUDGET
    signs = tuple(product((1, -1), repeat=2 if second else 3))
    if list(rows) != [(d, sg) for d in domains for sg in signs]:
        raise ValueError("missing or out-of-order signed root")
    lines, details, results = [], [], []
    if not second:
        lines.append(f"C++ operations checked against exact rational data {probes}")
    for d in domains:
        leaves = depth = 0
        for sg in signs:
            n, splits, h, tasks = rows[d, sg]
            if not (n == splits+1 and 1 <= tasks <= n+splits and
                    0 <= h <= (120 if second else 144)):
                raise ValueError(f"invalid root {d} {sg}")
            leaves += n
            depth = max(depth, h)
            if second:
                lines.append(f"{d} {sg} {(n, h)}")
            else:
                # The original report has true per-sign counts and running
                # maximum depth within the domain. We retain both depths.
                lines.append(f"{d} {sg} leaves {n} depth so far {depth}")
            details.append(dict(domain=d, signs=sg, leaves=n, splits=splits,
                                depth=h, cumulative_depth=depth, jobs=tasks))
        lines.append(f"Total {d} {leaves} {depth}")
        results.append((leaves, depth))
    report = ("\n".join(lines)+"\n").encode("ascii")
    if report != reference(stage):
        raise ArithmeticError("coverage differs from the frozen serial transcript")
    doc = dict(stage=stage, nodes_per_job=budget, roots=details,
               serial_segment_sha256=hashlib.sha256(report).hexdigest())
    return tuple(results), report, json.dumps(doc, indent=2, sort_keys=True)+"\n"


def run(stage, jobs=5, details=None):
    if not __debug__ or stage not in STAGES or not 1 <= jobs <= 6:
        raise ValueError("use 1..6 workers, a known stage and unoptimized Python")
    reference(stage)
    if stage == "mixed":
        probes, rows = None, mixed.compute(jobs)
    else:
        probes, rows = terminal.compute(jobs)
    totals, report, stats = summarize(stage, rows, probes)
    if details is not None:
        with Path(details, stage+".json").open("x", encoding="ascii") as dest:
            dest.write(stats)
    sys.stdout.write(report.decode("ascii"))
    sys.stdout.flush()
    return totals


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=STAGES)
    parser.add_argument("-j", "--jobs", type=int, choices=range(1, 7), default=5)
    parser.add_argument("--details", type=Path, help="existing empty output directory")
    args = parser.parse_args()
    run(args.stage, args.jobs, args.details)
