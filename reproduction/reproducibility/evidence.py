"""Check archived coverage, the single Cont change, and the active input list."""
import ast
import hashlib
from itertools import product
import json
from pathlib import Path
import re
import zipfile

import parallel
import guard
import tables
from locations import local_sources

ROOT = Path(__file__).resolve().parents[1]
OUTPUT = ROOT / "output"
SOURCE_INDEX = "7f9a6a5440be4c782f6988ffea3fd6779b5c5e9558286f2d2cfadb78ec6e59db"
SOURCE_ZIP = "3347125b2961c99745bc233d2aad08e58f3aac13750018ddc1c8bf67696b1858"
INPUT_INDEX = "366df1e0890db660b205130c13649422003fb4b4e1b536400c136603092b8862"
CURRENT = "6a1be80fbfb90c508de3d768e1620e72240b1b522bb5718d0d4716bd0c1b4c77"
TERMINAL = "reproducibility/terminal.cpp"
LIST = "output/coverage-inputs.sha256"
LABELS = "9c049be4a2e40eab76309796e7ad5d5e9c938d71d3a78e7e98b58ad1d3a27885"
CHANGED = {"mixed.py", "terminal.cpp", "terminal.py", "verify.py"}
RANGES = (
    ("mixed.py", b"from support", b"def prove", b"BUDGET =",
     "8c1c203925eaa31cefdd495cb3b424fcc5544fa5aab572b0b5988bc1c49c2315"),
    ("terminal.cpp", b"using Int =", b"void info", b"// A job owns",
     "c94509db86ea78696ae2cde94008b283826a863d7d21fbda73563755e32bab21"),
    ("terminal.cpp", b"// Expose individual", b"int main", b"int main",
     "d6a102265dff68351dc557fc2d2498412ee6464ac71489020ee276f96e066d56"),
)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(test, message):
    if not test:
        raise ValueError(message)


def read_index(path, expected):
    require(digest(path) == expected, f"unrecognized index {path}")
    files = {}
    for line in path.read_text(encoding="ascii").splitlines():
        h, key = line.split("  ")
        require(re.fullmatch("[0-9a-f]{64}", h) and key not in files, line)
        files[key] = h
    return files


def archived(key):
    """Locate the exact compiler inputs and index of the recorded traversal."""
    return {TERMINAL: guard.OLD, LIST: ROOT/"reference/r2-coverage-inputs.sha256"}.get(key, ROOT/key)


def coverage():
    prior = read_index(archived(LIST), INPUT_INDEX)
    current = read_index(ROOT/LIST, CURRENT)
    require(prior.keys() == current.keys() and len(prior) == 23, "input inventory")
    require({k for k in prior if prior[k] != current[k]} == {TERMINAL}, "coverage delta")
    for k in prior:
        require(digest(archived(k)) == prior[k] and digest(ROOT/k) == current[k], k)
    guard.check_source()
    scripts = {p.stem: p for p in (ROOT/"reproducibility").glob("*.py")}
    pending = ["verify"]
    found = set()
    while pending:
        key = pending.pop()
        if key not in scripts or key in found:
            continue
        found.add(key)
        for node in ast.walk(ast.parse(scripts[key].read_bytes())):
            if isinstance(node, ast.Import):
                pending.extend(alias.name for alias in node.names)
            elif isinstance(node, ast.ImportFrom):
                pending.append(node.module)
    files = {scripts[k].relative_to(ROOT).as_posix() for k in found}
    require(files | {TERMINAL, "reference/serial.txt"} == current.keys(), "import closure")
    require(b"terminal.cpp" in scripts["terminal"].read_bytes() and
            b"reference/serial.txt" in scripts["parallel"].read_bytes(), "non-Python inputs")
    print("Coverage inputs verified against both lists. 21 modules and the serial transcript "
          "match. Only the Cont guard was inserted in terminal.cpp.")
    return prior


def arithmetic(base, serial):
    for name, start, old_end, end, expected in RANGES:
        source = base/"reproducibility"/name if serial else archived("reproducibility/"+name)
        data = source.read_bytes()
        i = data.index(start)
        j = data.index(old_end if serial else end, i)
        require(hashlib.sha256(data[i:j]).hexdigest() == expected,
                f"arithmetic changed in {name} from {start}")


def source(base):
    """Optional side-by-side comparison when the original tree is available."""
    base = base.resolve()
    index = read_index(base / "SHA256SUMS", SOURCE_INDEX)
    for key, h in index.items():
        require(digest(base/key) == h, f"frozen source member {key} changed")
    archive = base / "output/minimax-peak.zip"
    require(digest(archive) == SOURCE_ZIP, "original archive changed")
    require(archive.with_suffix(".zip.sha256").read_bytes() ==
            f"{SOURCE_ZIP}  {archive.name}\n".encode("ascii"), "original digest changed")
    with zipfile.ZipFile(archive) as src:
        for key in [*index, "SHA256SUMS"]:
            require(src.read("minimax-peak/"+key) == (base/key).read_bytes(),
                    f"original member differs for {key}")
    source_lines = (ROOT / "reference/labels.tsv").read_text(encoding="ascii").splitlines()
    old_sources = {line.split("\t")[0]: line.split("\t")[-1] for line in source_lines[1:]}
    require(local_sources(base/"paper") == old_sources, "original source locator mismatch")
    arithmetic(base, serial=True)
    print(f"Original manifest, {len(index)} members, archive, digest and arithmetic ranges match.")


def reports():
    """Recover the printed reports from all the detailed integer statistics."""
    combined = b""
    stages = (
        ("mixed", ("short", "wide", "small"), 2, 120, 2**15, 34530169, 13191),
        ("terminal", ("low", "middle", "continuation", "departure"), 3,
         144, 2**19, 3478378819, 91176),
    )
    for stage, names, n, cap, budget, leaves, jobs in stages:
        raw = (OUTPUT / (stage+".json")).read_bytes()
        doc = json.loads(raw)
        require(doc["stage"] == stage and doc["nodes_per_job"] == budget, stage)
        roots = doc["roots"]
        keys = [(d, signs) for d in names for signs in product((1, -1), repeat=n)]
        rows = {}
        for r, key in zip(roots, keys, strict=True):
            domain, signs = key
            require((r["domain"], tuple(r["signs"])) == key, f"missing or duplicate {key}")
            if all(x == 1 for x in signs):
                depth = 0
            stats = tuple(r[k] for k in ("leaves", "splits", "depth", "jobs"))
            count, splits, h, tasks = stats
            require(all(type(x) is int for x in stats), f"noninteger data at {key}")
            require(count == splits+1 and 1 <= tasks <= count+splits <= tasks*budget
                    and 0 <= h <= cap and h+1 <= count <= 2**h, f"bad subtree at {key}")
            depth = max(depth, h)
            require(r["cumulative_depth"] == depth, f"running depth at {key}")
            if key == ("continuation", (1, 1, -1)):
                require((h, depth) == (49, 63), "depth example")
            rows[domain, signs] = stats
        require(sum(x[0] for x in rows.values()) == leaves, f"wrong size for {stage}")
        require(sum(x[3] for x in rows.values()) == jobs, f"wrong job count for {stage}")
        _, text, stats = parallel.summarize(stage, rows, None if stage == "mixed" else 4096)
        require(stats.encode("ascii") == raw, f"noncanonical JSON for {stage}")
        combined += text
        print(f"{stage} records checked for {len(rows)} signed roots, {leaves:,} leaves, "
              f"{jobs:,} jobs. Serial text matched.")
    serial = (ROOT / "reference/serial.txt").read_bytes()
    require(serial.count(combined) == 1 and (OUTPUT/"parallel.txt").read_bytes() == combined,
            "covering report differs from the original serial segment")
    require(serial.endswith(b"All requested finite checks passed.\n"), "short serial report")


def check():
    old = read_index(ROOT / "reference/serial.sha256", SOURCE_INDEX)
    pinned = coverage()
    for f in ("baseline-audit.md", "literature.md"):
        require(digest(ROOT/"reference"/f) == old["notes/"+f], f"reference {f} changed")
    require(digest(ROOT/"reference/labels.tsv") == LABELS, "original locators changed")
    require(len(old) == 50 and old["output/verification.txt"] == pinned["reference/serial.txt"],
            "inconsistent serial source index")
    changed = {Path(k).name for k, v in old.items() if k.startswith("reproducibility/")
               and digest(archived(k)) != v}
    require(changed == CHANGED, f"unexpected changes relative to the original: {changed}")
    arithmetic(ROOT, serial=False)
    print("Serial evidence matches 17 unchanged programs and three archived arithmetic ranges.")
    reports()
    tables.check()


if __name__ == "__main__":
    check()
