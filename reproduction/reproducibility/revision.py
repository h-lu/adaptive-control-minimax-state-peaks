"""Check R1 and R2 evidence and map all three earlier parallel editions."""
import hashlib
from pathlib import PurePosixPath
import re
import zipfile

from evidence import ROOT, OUTPUT, archived, digest, read_index, require
import lineage

MANIFEST = "8546512f56427d39ce65908e1dd1785649325e2535af551dc7434866945d2e13"
ARCHIVE = "d7f86b7fb9bf0538013c4cf754d57883d0ebb1e19caae4c8d5d501dee0eabdfe"
READING = "f77092a042d3f9b36f6099b35d8ce6b5388d507e9fdf281fc2f2f2cc6c43858f"
R1_LABELS = ROOT/"reference/r1.tsv"
R2_LABELS = ROOT/"reference/r2.tsv"
R2_INDEX = "be21f0040b01f53fe7c8ec76f3b56fdbe2106b0899ae61d7820a127bf941c469"
R2_ZIP = "e015d16d7254d6aaa3df9fb22c103b37b8cd2c950790b0a2e84bfbb45b20bbcb"
R2_READING = "a94ed11627c4c8153dfd1b88e5babffc2273d921e97d6d0a89797b5a9294ec99"
ADDED = {
    "sec:eliminate": "B.1", "sec:second": "E.2", "sec:balanced": "F.3",
    "tab:orders": "1", "tab:split": "2", "eq:olderpair": "E.15",
    "eq:actual": "E.16", "eq:actualX": "E.17", "eq:bothslabs": "E.18",
    "eq:detcuts": "E.19",
}


def inputs(base=None):
    index = read_index(ROOT/"reference/r1.sha256", MANIFEST)
    require(len(index) == 86 and digest(R1_LABELS) == index["output/concordance.tsv"],
            "different R1 label index")
    programs = {k for k in index if k.startswith("reproducibility/")}
    programs -= {"reproducibility/"+k+".py" for k in ("pdf_checks", "evidence", "lineage")}
    reports = {"output/"+name for name in (*lineage.REPORTS, "identities.txt",
               "regression.txt", "branch_checks.txt", "signed_example.txt")}
    require(len(programs) == 28 and len(reports) == 10, "R1 inventory")
    for name in sorted(programs | reports | {k for k in index if k.startswith("reference/")}):
        require(digest(archived(name)) == index[name], f"different R1 evidence {name}")
    print("R1 matches 28 retained programs, ten archived outputs and all prior references.")
    if base is None:
        return
    base = base.resolve()
    require(read_index(base/"SHA256SUMS", MANIFEST) == index, "different R1 source")
    for key, h in index.items():
        require(digest(base/key) == h, f"different R1 file {key}")

    def expand(name):
        text = (base/"paper"/(name+".tex")).read_text(encoding="ascii")
        return re.sub(r"\\input\{([^{}]+)\}", lambda m: expand(m[1]), text)

    require(hashlib.sha256(expand("complete").encode("ascii")).hexdigest() == READING,
            "different expanded R1 source")
    print("All 86 R1 member digests, the R1 manifest and expanded TeX match.")
    archive = base/"output/minimax-r1.zip"
    if archive.exists():
        require(digest(archive) == ARCHIVE, "different R1 archive")
        require(archive.with_suffix(".zip.sha256").read_bytes() ==
                f"{ARCHIVE}  {archive.name}\n".encode("ascii"), "R1 ZIP checksum")
        with zipfile.ZipFile(archive) as src:
            names = {"minimax-r1/"+k: base/k for k in (*index, "SHA256SUMS")}
            require(src.namelist() == sorted(names, key=PurePosixPath) and src.testzip() is None,
                    "R1 ZIP inventory")
            for name, path in names.items():
                require(src.read(name) == path.read_bytes(), f"different R1 ZIP member {name}")
        print("R1 archive, members and checksum match.")


def expanded(paper, stem="complete"):
    data = (paper/(stem+".tex")).read_bytes()
    return re.sub(rb"\\input\{([^{}]+)\}", lambda m: expanded(paper, m[1].decode("ascii")), data)


def r2_inputs(base=None):
    index = read_index(ROOT/"reference/r2.sha256", R2_INDEX)
    require(len(index) == 94 and index["output/concordance.tsv"] == digest(R2_LABELS), "R2 index")
    reports = {"output/"+k for k in (*lineage.REPORTS, "identities.txt", "regression.txt",
               "branch_checks.txt", "signed_example.txt", "projections.txt", "revision_checks.txt")}
    programs = {k for k in index if k.startswith("reproducibility/") and
                PurePosixPath(k).name not in {"pdf_checks.py", "evidence.py", "lineage.py", "revision.py"}}
    edits = {"introduction", "interval", "terminal", "disclosure", "references"}
    tex = {k for k in index if k.startswith("paper/") and PurePosixPath(k).stem not in edits}
    require((len(programs), len(reports), len(tex)) == (30, 12, 20), "R2 inventory")
    for key in programs | reports | tex | {k for k in index if k.startswith("reference/")}:
        require(digest(archived(key)) == index[key], f"R2 identity {key}")
    print("R2 matches 30 retained programs including the archived predicate, 12 archived "
          "outputs, 20 unchanged TeX files and all prior references.")
    if base is None:
        return
    base = base.resolve()
    require(read_index(base/"SHA256SUMS", R2_INDEX) == index, "different R2 source")
    for key, value in index.items():
        require(digest(base/key) == value, key)
    require(hashlib.sha256(expanded(base/"paper")).hexdigest() == R2_READING, "R2 expansion")
    print("All 94 R2 members, the R2 manifest and expanded TeX match.")
    archive = base/"output/minimax-r2.zip"
    if archive.exists():
        require(digest(archive) == R2_ZIP, "R2 archive")
        require(archive.with_suffix(".zip.sha256").read_bytes() ==
                f"{R2_ZIP}  {archive.name}\n".encode("ascii"), "R2 ZIP checksum")
        with zipfile.ZipFile(archive) as src:
            names = {"minimax-r2/"+k: base/k for k in (*index, "SHA256SUMS")}
            require(src.namelist() == sorted(names, key=PurePosixPath) and src.testzip() is None,
                    "R2 ZIP inventory")
            for name, path in names.items():
                require(src.read(name) == path.read_bytes(), f"different R2 ZIP member {name}")
        print("R2 archive, members and checksum match.")


def table(before, now):
    rows = ["id\tnumber\tvolume\tprior_page\tprior_joined\tprior_source\t"
            "page\tjoined\tsource"]
    for key, row in now.items():
        prior = ("", "", "")
        if key in before:
            require(row[:2] == before[key][:2], f"renumbered or moved {key}")
            prior = before[key][2:]
        rows.append("\t".join((key, *row[:2], *prior, *row[2:])))
    return ("\n".join(rows)+"\n").encode("ascii")


def maps(data):
    first = lineage.unique(lineage.EARLIER.read_bytes())
    r1 = lineage.unique(R1_LABELS.read_bytes())
    r2 = lineage.unique(R2_LABELS.read_bytes())
    now = lineage.unique(data)
    require(len(first) == 212 and first.keys() | lineage.EXTRA == r1.keys()
            and len(r1) == 220, "earlier label set")
    require(now.keys() == r1.keys() | ADDED.keys() and len(now) == 230,
            "R2 label set")
    for key, number in ADDED.items():
        require(now[key][:2] == (number, "supplement"), f"unexpected label {key}")
    require(r2.keys() == now.keys(), "final label set")
    products = {OUTPUT/"mainline-map.tsv": table(first, now), OUTPUT/"r1-map.tsv": table(r1, now),
                OUTPUT/"r2-map.tsv": table(r2, now)}
    print("All 230 R2 labels keep their numbers and volumes, including 220 carried from R1.")
    return products
