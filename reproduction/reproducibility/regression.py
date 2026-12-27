"""Bounded scheduler tests. Never traverse the large domains here."""
from itertools import product
from pathlib import Path
import subprocess
import sys
import tempfile
from unittest.mock import patch

import mixed
import terminal


def reject(exception, function, *args):
    try:
        function(*args)
    except exception:
        return
    raise RuntimeError(f"failure not detected: {function.__name__}")


def mixed_tests(jobs):
    roots = [("small", s) for s in product((1, -1), repeat=2)]
    expected = [(47, 9), (20, 6), (85, 11), (10, 4)]
    one = mixed.forest(roots, 1, 7)
    many = mixed.forest(roots, jobs, 7)
    if one != many or [(c, h) for c, _, h, _ in one.values()] != expected:
        raise ArithmeticError("inconsistent mixed signs")
    if any(t < 2 for _, _, _, t in many.values()):
        raise ArithmeticError("subdivision not exercised")
    reject(ValueError, mixed.forest, roots+roots, 1)
    # The parent gives an actual worker a known undecided root at the depth cap.
    cell, _ = mixed.root(*roots[0])
    with patch.object(mixed, "root", return_value=(cell, 120)):
        reject(ArithmeticError, mixed.forest, roots[:1], jobs)
    print("Mixed small: all signs, forced splits, duplicate rejection, worker error passed.")


def terminal_tests(jobs, path):
    # Give the small signed roots many handoffs. Only the budget changes.
    src = (terminal.HERE / "terminal.cpp").read_text()
    mark = f"constexpr Int budget = {terminal.BUDGET};"
    if src.count(mark) != 1:
        raise ArithmeticError("unknown program")
    src = src.replace(mark, "constexpr Int budget = 31;")
    src = src.replace("int main(int argc", "int normal_main(int argc")
    # Additional entry points exist only in this temporary test executable.
    src += r"""
int main(int argc, char** argv) {
    if (argc == 2 && string(argv[1]) == "depth") {
        auto jobs = roots(Low);
        jobs.at(0).level = depth_cap;
        try {Forest(jobs).run(2, jobs);}
        catch(const runtime_error& e) {
            cerr << e.what() << '\n';
            return 1;
        }
        return 0;
    }
    if (argc == 2 && string(argv[1]) == "overflow") {
        volatile Int last = INT64_MAX;
        cout << last + 1 << '\n';
        return 0;
    }
    return normal_main(argc, argv);
}
"""
    (path / "terminal.cpp").write_text(src)
    with patch.object(terminal, "HERE", path), patch.object(terminal, "BUDGET", 31):
        binary = terminal.compile_program(path)
        for mode, expected in ((0, (27771, 21)), (3, (141383, 36))):
            a = terminal.cover(binary, 1, mode)
            b = terminal.cover(binary, jobs, mode)
            value = sum(x[0] for x in a.values()), max(x[2] for x in a.values())
            if a != b or value != expected or min(x[3] for x in a.values()) < 2:
                raise ArithmeticError("bad terminal replay")
        for flags, message in ((["depth"], "unresolved"), (["overflow"], "overflow"),
                               (["all", "7"], ""), (["4", "1"], "")):
            proc = subprocess.run([str(binary), *flags], capture_output=True, text=True)
            if not proc.returncode or proc.stdout or message not in proc.stderr:
                raise ArithmeticError(f"error path did not fail closed: {flags}")
        line = "0 1 1 1 6687 6686 17 1 31\n"
        reject(ValueError, terminal.decode, line, [0])
        reject(ArithmeticError, terminal.decode, line*8, [0])
        reject(ArithmeticError, terminal.decode, line.replace("6686", "6685"), [0])
    print("Terminal low and departure: signed handoffs, depth, overflow and parser checks passed.")


def main(jobs):
    if not __debug__ or not 1 <= jobs <= 6:
        raise SystemExit("Use 1 to 6 workers and unoptimized Python")
    mixed_tests(jobs)
    terminal.TEMP.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=terminal.TEMP, prefix="checks-") as name:
        terminal_tests(jobs, Path(name))
    print("Bounded scheduler tests passed.")


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 5)
