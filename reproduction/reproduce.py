"""Check or rebuild the final edition. Only covers and replay traverse the full trees."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parent
SCRIPTS = ROOT / "reproducibility"
sys.path.insert(0, str(SCRIPTS))
import evidence
import lineage
import revision
from evidence import digest, require
from locations import check_reader_index, concordance

OUT = ROOT / "output"
TMP = ROOT / "tmp"
PDF = OUT / "pdf"
VOLUMES = ("complete", "article", "supplement")
INDEX = ROOT / "SHA256SUMS"
PREFIX = "minimax-final/"
ARCHIVE = OUT / "minimax-final.zip"
DIGEST = ARCHIVE.with_suffix(".zip.sha256")
FIXED = (
    "README.md", "ACCEPTANCE.md", "CONCORDANCE.md", "notes/parallel.md", "reproduce.py",
    "reference/serial.txt", "reference/serial.sha256", "reference/baseline-audit.md",
    "reference/literature.md", "reference/labels.tsv", "output/coverage-inputs.sha256",
    "output/mixed.json", "output/terminal.json", "output/mixed.time", "output/terminal.time",
    "output/parallel.txt", "output/identities.txt", "output/regression.txt",
    "output/concordance.tsv", "output/pdf-checks.txt", "output/links.tsv",
    "output/branch_checks.txt", "output/signed_example.txt", "output/mainline-map.tsv",
    "notes/bibliography.md", "reference/mainline.sha256", "reference/mainline.tsv",
    "reference/r1.sha256", "reference/r1.tsv", "output/r1-map.tsv",
    "output/projections.txt", "output/revision_checks.txt",
    "reference/r2.sha256", "reference/r2.tsv", "reference/r2-terminal.cpp",
    "reference/r2-coverage-inputs.sha256", "output/r2-map.tsv",
    "output/guard.txt", "output/histories.txt", "output/leaf_counts.txt",
    "output/reading-copy.tex", "output/READING.sha256",
)


def files():
    paths = [ROOT / name for name in FIXED] + [PDF / (x+".pdf") for x in VOLUMES]
    paths.extend((ROOT / "paper").glob("*.tex"))
    paths.extend(SCRIPTS.glob("*.py"))
    paths.extend(SCRIPTS.glob("*.cpp"))
    for path in paths:
        require(path.is_file() and not path.is_symlink(), f"missing regular file {path}")
    require(len(paths) == len(set(paths)), "duplicate file")
    return sorted(paths)


def manifest():
    return "".join(f"{digest(p)}  {p.relative_to(ROOT).as_posix()}\n"
                   for p in files()).encode("ascii")


def verify_files():
    require(INDEX.read_bytes() == manifest(), "SHA256SUMS mismatch")
    check_reader_index()
    for path, data in revision.maps((OUT / "concordance.tsv").read_bytes()).items():
        require(data == path.read_bytes(), f"different cross-edition table {path}")
    require((OUT/"reading-copy.tex").read_bytes() == revision.expanded(ROOT/"paper"),
            "expanded source mismatch")
    require((OUT/"READING.sha256").read_bytes() ==
            reading_index((PDF/"complete.pdf").read_bytes(), (OUT/"reading-copy.tex").read_bytes()),
            "reading index mismatch")
    print(f"All {len(files())} final file digests match.", flush=True)
    if ARCHIVE.exists() or DIGEST.exists():
        require(DIGEST.read_bytes() == archive_line(ARCHIVE), "archive digest mismatch")
        check_zip(ARCHIVE)
        print("Local ZIP digest, member bytes and CRCs match.", flush=True)


def archive_line(path):
    return f"{digest(path)}  {ARCHIVE.name}\n".encode("ascii")


def members():
    return {PREFIX+p.relative_to(ROOT).as_posix(): p for p in sorted(files()+[INDEX])}


def check_zip(path):
    table = members()
    with zipfile.ZipFile(path) as src:
        require(src.namelist() == list(table), "unexpected ZIP inventory or member order")
        require(src.testzip() is None, "ZIP CRC failure")
        for name, file in table.items():
            require(src.read(name) == file.read_bytes(), f"different ZIP member {name}")


def pack(temp):
    # Use uncompressed members and fixed header fields, including on another host.
    check_reader_index()
    INDEX.write_bytes(manifest())
    path = temp / ARCHIVE.name
    with zipfile.ZipFile(path, "w", compression=zipfile.ZIP_STORED) as z:
        for name, p in members().items():
            info = zipfile.ZipInfo(name, date_time=(2026, 12, 27, 0, 0, 0))
            info.create_system = 3
            info.external_attr = 0o100600 << 16
            z.writestr(info, p.read_bytes())
    check_zip(path)
    shutil.copyfile(path, ARCHIVE)
    DIGEST.write_bytes(archive_line(ARCHIVE))
    verify_files()
    print("ZIP SHA-256", DIGEST.read_text(encoding="ascii"), end="")


def compile_tex(temp):
    folder = temp / "tex"
    folder.mkdir()
    for f in (ROOT / "paper").glob("*.tex"):
        shutil.copyfile(f, folder / f.name)
    env = dict(os.environ, SOURCE_DATE_EPOCH="1798300800", FORCE_SOURCE_DATE="1", TZ="UTC")
    for name in VOLUMES:
        proc = subprocess.run(["latexmk", "-norc", "-pdf", "-halt-on-error",
                               "-interaction=nonstopmode", name+".tex"], cwd=folder, env=env,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if proc.returncode:
            sys.stderr.buffer.write(proc.stdout[-6000:])
            proc.check_returncode()
        lines = (folder / (name+".log")).read_text(errors="replace").splitlines()
        issues = [line for line in lines if any(k in line for k in (
            "Warning:", "Overfull", "Underfull", "Missing character:", "LaTeX Error:", "! "))]
        require(not issues, "\n".join(issues))
        print(name, "clean PDF", digest(folder / (name+".pdf")), flush=True)
    return folder


def run_script(name, *args):
    cmd = [sys.executable, "-B", str(SCRIPTS / (name+".py")), *map(str, args)]
    proc = subprocess.run(cmd, cwd=ROOT, stdout=subprocess.PIPE)
    sys.stdout.buffer.write(proc.stdout)
    sys.stdout.buffer.flush()
    proc.check_returncode()
    return proc.stdout


def reading_index(pdf, tex):
    from hashlib import sha256
    return (f"{sha256(pdf).hexdigest()}  output/pdf/complete.pdf\n"
            f"{sha256(tex).hexdigest()}  output/reading-copy.tex\n").encode("ascii")


def documents(temp, write, links):
    directory = compile_tex(temp)
    products = {PDF / (name+".pdf"): (directory / (name+".pdf")).read_bytes()
                for name in VOLUMES}
    entries = concordance(directory)
    products[OUT / "concordance.tsv"] = entries
    flat = revision.expanded(ROOT/"paper")
    products[OUT/"reading-copy.tex"] = flat
    products[OUT/"READING.sha256"] = reading_index(products[PDF/"complete.pdf"], flat)
    products.update(revision.maps(entries))
    if links:
        (directory / "concordance.tsv").write_bytes(entries)
        products[OUT / "pdf-checks.txt"] = run_script("pdf_checks", directory)
        products[OUT / "links.tsv"] = (directory / "links.tsv").read_bytes()
    if write:
        PDF.mkdir(exist_ok=True, parents=True)
        for path, data in products.items():
            path.write_bytes(data)
        print("Wrote the built documents and label index.", flush=True)
    else:
        for path, data in products.items():
            require(data == path.read_bytes(), f"rebuilt product differs at {path}")
        print("Fresh PDFs and label index match byte for byte.", flush=True)


def small_tests(all_examples=False):
    tests = ("leaf_counts", "histories", "guard", "signed_example", "projections")
    if all_examples:
        tests += ("revision_checks",)
    for name in tests:
        log = run_script(name)
        require(log == (OUT / (name+".txt")).read_bytes(), f"different {name} output")
    print("Bounded tests match. No full covering was invoked.", flush=True)


def check_reports(temp, jobs, full):
    details = temp / "details"
    details.mkdir()
    flags = ["--jobs", jobs, "--details", details]
    if full:
        print("Replaying all certificates and examples, including the larger lattice game.",
              flush=True)
        log = run_script("verify", "--large-grid", *flags)
        expected = ROOT / "reference/serial.txt"
    else:
        print("Replaying the two complete successor coverings.", flush=True)
        log = b"".join(run_script("parallel", stage, *flags) for stage in ("mixed", "terminal"))
        expected = OUT / "parallel.txt"
    require(log == expected.read_bytes(), f"unexpected verification output for {expected.name}")
    for name in ("mixed.json", "terminal.json"):
        require((details/name).read_bytes() == (OUT/name).read_bytes(), f"{name} mismatch")
    print("Recomputed transcript and all signed statistics agree byte for byte.")


def main():
    if sys.version_info < (3, 10) or not __debug__:
        raise SystemExit("Use Python 3.10+ without -O or -OO.")
    parser = argparse.ArgumentParser(description=__doc__, epilog=(
        "Depth starts at zero for each signed root and survives task handoffs. "
        "JSON depth is the maximum leaf depth of that root. cumulative_depth "
        "is the running maximum in the current region or domain and resets at each change. "
        "Mixed output gives (leaves, depth). Terminal 'depth so far' gives cumulative_depth."))
    parser.add_argument("mode", choices=("check", "build", "audit", "covers", "replay", "package"),
                        nargs="?", default="check")
    parser.add_argument("-j", "--jobs", type=int, choices=range(1, 7), default=5)
    parser.add_argument("--links", action="store_true", help="also check PDF destinations with pypdf")
    parser.add_argument("--frozen", type=Path, help="optional original tree to check read-only")
    parser.add_argument("--mainline", type=Path, help="optional earlier parallel tree, read-only")
    parser.add_argument("--r1", type=Path, help="optional R1 tree to compare read-only")
    parser.add_argument("--r2", type=Path, help="optional R2 tree to compare read-only")
    opt = parser.parse_args()
    if opt.mode == "package":
        opt.links = True
    if opt.mode not in ("build", "package"):
        verify_files()
    evidence.check()
    lineage.inputs(opt.mainline)
    revision.inputs(opt.r1)
    revision.r2_inputs(opt.r2)
    if opt.frozen:
        evidence.source(opt.frozen)
    if opt.mode == "check":
        if opt.links:
            require(run_script("pdf_checks") == (OUT / "pdf-checks.txt").read_bytes(), "PDF check")
        return
    TMP.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=TMP, prefix="run-") as name:
        temp = Path(name)
        os.environ["TMPDIR"] = str(temp)
        if opt.mode != "covers":
            documents(temp, write=(opt.mode == "build"), links=opt.links)
        elif opt.links:
            require(run_script("pdf_checks") == (OUT / "pdf-checks.txt").read_bytes(), "PDF check")
        if opt.mode in ("audit", "package", "replay"):
            small_tests(all_examples=opt.mode == "replay")
        if opt.mode in ("covers", "replay"):
            check_reports(temp, opt.jobs, full=(opt.mode == "replay"))
        if opt.mode == "package":
            pack(temp)


if __name__ == "__main__":
    main()
