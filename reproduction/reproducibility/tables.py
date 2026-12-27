"""Cross-check the covering counts printed in the TeX against the retained log."""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]


def tex(name):
    return (ROOT / "paper" / (name+".tex")).read_text(encoding="utf-8").replace(r"\,", "")


def data(name, alignment):
    start = r"\begin{array}{" + alignment + "}"
    before, after = tex(name).split(start)
    assert before
    block = after.split(r"\end{array}", 1)[0].split(r"\hline")[1].strip()
    return [[cell.strip() for cell in line.split("&")] for line in block.split(r"\\")]


def check():
    if not __debug__:
        raise SystemExit("Use unoptimized Python for the checks.")
    log = (ROOT / "reference/serial.txt").read_text(encoding="ascii")
    rational = re.findall(r"^(high|low_small|low_extended) (\d+) nodes, (\d+) leaves, "
                          r"maximum depth (\d+)", log, re.M)
    assert [row[0] for row in rational] == ["high", "low_small", "low_extended"]
    _, nodes, leaves, depth = rational[0]
    assert (f"${nodes}$ nodes with ${leaves}$ leaves, at maximum depth ${depth}$"
            in " ".join(tex("interval").split()))
    intervals = data("interval", "c|rrr")
    assert [r[0] for r in intervals] == [r"D\le d", r"d<D\le4/3"]
    assert [tuple(r[1:]) for r in intervals] == [r[1:] for r in rational[1:]]
    assert all(int(r[1])+1 == 2*int(r[2]) for r in rational)

    cases = re.findall(r"^Pivot (\S+) \((\d+), (\d+), (\d+)\)$", log, re.M)
    pivots = data("scalars", "ccc|l|rrr")
    assert len(pivots) == 6
    for (i, sign, order, _, *numbers), (key, *expected) in zip(pivots, cases, strict=True):
        assert i+sign+{r"a\ge b": "L", r"a\le b": "S"}[order] == key
        assert numbers == expected
    positive = re.findall(r"^Positive projection (?:short|long) \((\d+),", log, re.M)
    assert len(positive) == 2
    assert f"the ${positive[0]}$ and ${positive[1]}$ respective polynomials" in tex("scalars")

    sections = re.findall(r"^Section bounds (\w+) \((\d+), (\d+), (\d+), (\d+)\)$", log, re.M)
    assert [r[0] for r in sections] == ["capped", "large", "full", "wide"]
    expected = [[str(i), *r[1:]] for i, r in enumerate(sections, 1)]
    assert data("sections", "c|rrrr") == expected

    totals = re.findall(r"^Total (\w+) (\d+) (\d+)$", log, re.M)
    assert [r[0] for r in totals] == [
        "short", "wide", "small", "low", "middle", "continuation", "departure"]
    expected = []
    for i in range(4):
        second = [str(i+1), *totals[i][1:]] if i < 3 else ["", "", ""]
        expected.append(second + [str(i+1), *totals[i+3][1:]])
    assert data("terminal", "crr|crr") == expected
    print("All subdivision totals and depths in Appendices B through E agree with the evidence.")


if __name__ == "__main__":
    check()
