"""Exercise the Cont boundary in both sources without running a covering."""
import hashlib
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
OLD = ROOT / "reference/r2-terminal.cpp"
NEW = ROOT / "reproducibility/terminal.cpp"
GUARD = b"        if (z.x.h == 0 && z.y.h == 0) return true;  // Cont requires ||Z||_inf >= 1/q.\n"
ANCHOR = b"    if constexpr (family == Cont) {\n        Int zmin = max(z.x.l, z.y.l);\n"


def check_source():
    old = OLD.read_bytes()
    assert hashlib.sha256(old).hexdigest() == "059b0f0e5d37ad9bb0f1af6a02c0dc97809a7aad5ab409ff28c589850f1e3cb7"
    assert old.count(ANCHOR) == 1 and GUARD not in old
    position = old.index(b"\n", old.index(ANCHOR))+1
    assert NEW.read_bytes() == old[:position]+GUARD+old[position:]


PROBE = r"""
#define main covering_driver
#include "input.cpp"
#undef main
#include <cassert>
#include <sstream>

string endpoint_values(const Box& k) {
    ostringstream out;
    for (Vec v : {k.z, k.v, k.x})
        out << ' ' << v.x.l << ' ' << v.x.h << ' ' << v.y.l << ' ' << v.y.h << ' ' << v.sg;
    for (I v : {k.a, k.b, k.iq}) out << ' ' << v.l << ' ' << v.h;
    return out.str();
}

template<class Op>
void rejects(Op op) {
    try {
        op();
    } catch (const logic_error& e) {
        assert(string(e.what()) == "nonpositive divisor");
        return;
    }
    throw runtime_error("invalid divisor went unchecked");
}

void both_zero(Job j) {
    j.k.z.x = j.k.z.y = {0, 0};
    const string before = endpoint_values(j.k);
    if (historical) {
        rejects([&]{ check<Cont>(j.k); });
    } else {
        assert(check<Cont>(j.k));
        assert(endpoint_values(j.k) == before);
        for (int lev : {0, 37, depth_cap}) {
            j.level = lev;
            Batch batch;
            batch.compute(j);
            assert(batch.r.depth == lev && batch.r.leaves == 1);
            assert(batch.r.splits == 0 && batch.pending.empty());
        }
    }
}

void compare(const Job& j) {
    Box k = j.k;
    bool done;
    switch (j.mode) {
        case Cont: done = check<Cont>(k); break;
        case Low: done = check<Low>(k); break;
        case Mid: done = check<Mid>(k); break;
        case Departure: done = check<Departure>(k); break;
        default: throw logic_error("unknown mode");
    }
    cout << j.mode << ' ' << done << endpoint_values(k) << '\n';
}

int main() {
    for (Int d : {0, -1}) {
        rejects([&]{ up(S, d); });
        rejects([&]{ down(S, d); });
    }
    for (const Job& j : roots(-1)) compare(j);
    for (const Job& root : roots(Cont)) {
        for (I q : {root.k.iq, I{H,H}, I{3*S/4,3*S/4}}) {
            Job j = root;
            j.k.iq = q;
            both_zero(j);
            // One mesh unit, around the lower constraint, and the full upper endpoint.
            const Int lower = down(S*S, q.h);
            for (Int top : {Int(1), lower-1, lower, lower+1, 2*S, root.k.z.x.h}) {
                for (int mask : {1,2,3}) {
                    for (Int lo : {Int(0), top}) {
                        j.k.z.x = (mask&1) ? I{lo, top} : I{0, 0};
                        j.k.z.y = (mask&2) ? I{lo, top} : I{0, 0};
                        compare(j);
                    }
                }
            }
        }
    }
}
"""


def run(src):
    tmp = ROOT / "tmp"
    tmp.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=tmp) as directory:
        base = Path(directory)
        (base/"input.cpp").write_bytes(src.read_bytes())
        setting = "true" if src == OLD else "false"
        (base/"probe.cpp").write_text("constexpr bool historical = "+setting+";\n"+PROBE,
                                      encoding="ascii")
        subprocess.run(["g++", "-std=c++20", "-O3", "-pthread", "-Wall", "-Wextra", "-Werror",
                        "-fsanitize=undefined", "-fno-sanitize-recover=all", "probe.cpp",
                        "-o", "probe"], cwd=base, env={**os.environ, "TMPDIR": directory},
                       check=True)
        return subprocess.check_output(["./probe"], cwd=base, timeout=30)


def main():
    check_source()
    print("Exact insertion before the first Cont reciprocal. All other source bytes match.")
    old, new = run(OLD), run(NEW)
    assert old == new
    print("Both Z upper endpoints zero, all 8 sign triples, both q endpoints and full interval.")
    print("24 old divisor exceptions, 24 new empty cells, 72 one-leaf batches at depths 0, 37, 144.")
    print("Both sources still reject zero and negative divisors in up and down.")
    rows = [list(map(int, line.split())) for line in new.splitlines()]
    assert len(rows) == 32+8*3*6*3*2 and all(len(r) == 23 for r in rows)
    assert all({r[1] for r in rows[32:] if r[0] == 2 and r[col] == 0} == {0, 1}
               for col in (3, 5))
    n = sum(r[1] for r in rows)
    print(f"32 root calls and {len(rows)-32} positive-maximum Cont calls agree on return and 21 fields.")
    print(f"Closed {n}, undecided {len(rows)-n}. Trace SHA-256 {hashlib.sha256(new).hexdigest()}")
    print("Only direct predicate calls and single empty-cell batches. No root traversal.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    main()
