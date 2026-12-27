"""Replay the third-successor covering using checked integer arithmetic."""
from itertools import product
from pathlib import Path
import os
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
TEMP = HERE.parent / "tmp"
GRID = 2**20
DOMAINS = ("low", "middle", "continuation", "departure")


def compile_program(directory):
    binary = Path(directory) / "terminal"
    command = ["g++", "-std=c++20", "-O3", "-pthread", "-Wall", "-Wextra", "-Werror",
               "-fsanitize=signed-integer-overflow", "-fno-sanitize-recover=all",
               str(HERE / "terminal.cpp"), "-o", str(binary)]
    subprocess.run(command, env={**os.environ, 'TMPDIR': str(directory)},
                   check=True)
    return binary


BUDGET = 524288


def decode(output, modes):
    """Require a complete ordered family, including every signed root."""
    want = [(idx, *sg) for idx in modes for sg in product((1, -1), repeat=3)]
    records = {}
    for expected, line in zip(want, output.splitlines(), strict=True):
        idx, s, t, u, count, splits, depth, tasks, budget = map(int, line.split())
        if (idx, s, t, u) != expected or budget != BUDGET:
            raise ArithmeticError(f"invalid domain, sign or job budget: {line}")
        if (count != splits+1 or count <= 0 or not 0 <= depth <= 144
                or not 1 <= tasks <= splits+count):
            raise ArithmeticError(f"bad terminal tree: {line}")
        records[DOMAINS[idx], (s, t, u)] = count, splits, depth, tasks
    return records


def cover(binary, jobs, only=None):
    group = "all" if only is None else str(only)
    modes = range(len(DOMAINS)) if only is None else [only]
    proc = subprocess.run([str(binary), group, str(jobs)], text=True,
                          stdout=subprocess.PIPE, check=True)
    return decode(proc.stdout, modes)


def compute(jobs):
    from terminal_check import probe
    TEMP.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=TEMP, prefix="terminal-") as local:
        binary = compile_program(local)
        n = probe(binary, GRID)
        if n != 4096:
            raise ArithmeticError(n)
        return n, cover(binary, jobs)
