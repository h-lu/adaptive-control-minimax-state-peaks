"""Pin the earlier parallel verification and match all indexed labels across editions."""
import csv
import hashlib
from io import StringIO
from pathlib import Path
import re
import zipfile

from evidence import ROOT, INPUT_INDEX, LIST, archived, digest, read_index, require

MANIFEST = "d611dfbb09e8b32cf2edd35bfadd51b87ceb081c2a0e815763306c82a79ad7d5"
ARCHIVE = "00b7fbcd452ec90c07853c222b5db0104ae71e16d4b0fbb8248d11c277b7fc11"
READING = "ee27c45fcb2454f6e30f16722925e2dd7a4079f3deb3243017d78791f6285135"
EARLIER = ROOT/"reference/mainline.tsv"
EXTRA = {f"sec:{name}" for name in (
    "fourth", "cofactors", "highboxes", "lowboxes", "clipped", "positive",
    "interpolate", "integer"
)}
REPORTS = ("coverage-inputs.sha256", "mixed.json", "mixed.time", "terminal.json",
           "terminal.time", "parallel.txt")


def inputs(base=None):
    old = read_index(ROOT/"reference/mainline.sha256", MANIFEST)
    require(len(old) == 76 and old["output/concordance.tsv"] == digest(EARLIER),
            "unrecognized earlier locations")
    fixed = read_index(archived(LIST), INPUT_INDEX)
    require(len(fixed) == 23 and all(old[k] == v == digest(archived(k)) for k,v in fixed.items()),
            "different coverage input")
    programs = [k for k in old if k.startswith("reproducibility/") and
                Path(k).name not in {"pdf_checks.py", "evidence.py"}]
    for path in [*programs, *("output/"+name for name in REPORTS)]:
        require(digest(archived(path)) == old[path], f"changed dependency or report {path}")
    print(f"Earlier parallel version matches for {len(programs)} source files, all 23 "
          "archived coverage inputs and six retained evidence files.")
    if base is not None:
        source(base.resolve(), old)


def source(base, old):
    def expand(name):
        text = (base/"paper"/(name+".tex")).read_text(encoding="ascii")
        return re.sub(r"\\input\{([^{}]+)\}", lambda m:expand(m[1]), text)

    require(read_index(base/"SHA256SUMS", MANIFEST) == old, "different mainline source")
    for key,h in old.items():
        require(digest(base/key) == h, f"different mainline file {key}")
    require(hashlib.sha256(expand("complete").encode("ascii")).hexdigest() == READING,
            "different expanded mainline source")
    print("Earlier 76-file manifest, members and expanded TeX match.")
    archive = base/"output/minimax-mainline.zip"
    if archive.exists():
        require(digest(archive) == ARCHIVE, "different mainline ZIP")
        require(archive.with_suffix(".zip.sha256").read_bytes() ==
                f"{ARCHIVE}  {archive.name}\n".encode("ascii"), "mainline ZIP checksum")
        with zipfile.ZipFile(archive) as src:
            files = {f"minimax-mainline/{path}":base/path for path in (*old, "SHA256SUMS")}
            require(len(src.infolist()) == len(files) and set(src.namelist()) == files.keys(),
                    "mainline member list")
            require(src.testzip() is None, "mainline ZIP CRC")
            for member, path in files.items():
                require(src.read(member) == path.read_bytes(), f"mainline ZIP member {path}")
        print("Earlier parallel archive and digest match.")


def unique(data):
    result = {}
    for r in csv.DictReader(StringIO(data.decode("ascii")), delimiter="\t"):
        key = r["new_id"]
        row = (r["new_number"], r["volume"], r["volume_page"], r["joined_page"], r["new_source"])
        # A section of the original source and a separate statement there
        # can both lead to the same result in the next edition.
        require(result.setdefault(key, row) == row, f"inconsistent label alias {key}")
    return result


def compare(data):
    before = unique(EARLIER.read_bytes())
    after = unique(data)
    require(len(before) == 212 and before.keys() <= after.keys()
            and after.keys()-before.keys() == EXTRA, "label inventory changed")
    rows = ["id\tnumber\tvolume\tprior_page\tprior_joined\tprior_source\t"
            "page\tjoined\tsource"]
    for k, row in after.items():
        if k in before:
            require(before[k][:2] == row[:2], f"renumbered or moved {k}")
            previous = before[k][2:]
        else:
            previous = ("", "", "")
        rows.append("\t".join((k, *row[:2], *previous, *row[2:])))
    print("All 212 earlier labels keep their numbers and volumes, with eight new subsection links.")
    return ("\n".join(rows)+"\n").encode("ascii")
