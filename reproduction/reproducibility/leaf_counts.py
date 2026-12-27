"""Reconcile the four rational leaf columns in Appendix B without bisection."""
from ast import literal_eval
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
GROUPS = {
    "high": (("old", "state", "empty"), ("large", "small", "direct", "signed"), ("local",), ()),
    "low_small": (("domain",), ("sum", "slope", "kink", "slab", "crossing"), ("local",), ()),
    "low_extended": (("domain",), ("sum", "slope", "kink", "slab", "crossing"), (), ("correction",)),
}
ROWS = [r"$q_D+r\ge2at$", r"$q_D+r<2at,\ D\le d$", r"$q_D+r<2at,\ d<D\le4/3$"]


def main():
    manuscript = (ROOT/"paper/interval.tex").read_text(encoding="ascii")
    header = r"Case & Empty & Proved & Local & Correction\\"
    assert manuscript.count(header) == 1
    block = manuscript.split(header)[1].split(r"\bottomrule")[0]
    rows = [line.replace(r"\,", "").removesuffix(r"\\").split(" & ")
            for line in block.splitlines() if line.endswith(r"\\")]
    assert [row[0] for row in rows] == ROWS
    log = (ROOT/"reference/serial.txt").read_text(encoding="ascii")
    matches = re.findall(r"^(high|low_small|low_extended) (\d+) nodes, (\d+) leaves, "
                         r"maximum depth (\d+) (\{[^\n]+\})$", log, re.M)
    assert [name for name, *_ in matches] == list(GROUPS)
    total = 0
    print("Rational leaves grouped by the first successful test in boxes.py")
    for (name, nodes, leaves, depth, reasons), row in zip(matches, rows, strict=True):
        counts, groups = literal_eval(reasons), GROUPS[name]
        labels = [tag for group in groups for tag in group]
        assert len(labels) == len(counts) and set(labels) == counts.keys()
        assert all(type(n) is int and n > 0 for n in counts.values())
        columns = [sum(counts[k] for k in group) for group in groups]
        assert columns == list(map(int, row[1:]))
        assert sum(columns) == int(leaves) and int(nodes) == 2*int(leaves)-1
        total += int(leaves)
        print(f"{name} leaves {leaves}, maximum depth {depth}")
        for label, group, count in zip(("Empty", "Proved", "Local", "Correction"),
                                       groups, columns, strict=True):
            terms = " + ".join(f"{k}({counts[k]})" for k in group) or "none"
            print(f"  {label} {count} = {terms}")
    assert total == 2686807
    print(f"All 12 printed entries agree. Total {total}. No tree traversal.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    main()
