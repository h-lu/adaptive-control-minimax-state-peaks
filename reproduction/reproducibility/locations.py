"""Match the two volumes to the joined edition and index the original source."""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
KINDS = {"con", "def", "lem", "prop", "thm"}
ALIASES = {
    # The upper estimate has its own proposition. The old key now denotes
    # the joint statement of the limiting coefficients in the introduction.
    "eq:fixed": "eq:sharpupper",
    # The medium-radius section is divided between the rule and its proof.
    "sec:intermediate": "con:intermediate",
    # See the concordance for the parallel role of Appendix G.
    "sec:dimension": "thm:joint",
}


def labels(path):
    pattern = r"\\newlabel\{([\w:-]+:[\w:-]+)\}\{\{([^}]+)\}\{(\d+)\}"
    pairs = {}
    for key, number, page in re.findall(pattern, path.read_text(encoding="utf-8")):
        if key in pairs:
            raise ValueError(f"duplicate in {path}: {key}")
        pairs[key] = number, page
    return pairs


def local_sources(folder):
    result = {}
    for path in sorted(folder.glob("*.tex")):
        for nr, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
            for key in re.findall(r"\\label\{([^}]+)\}", line):
                if key in result:
                    raise ValueError(f"duplicate {key}")
                result[key] = f"{path.name}:{nr}"
    return result


def concordance(folder):
    all_labels = labels(folder / "complete.aux")
    main = labels(folder / "article.aux")
    sup = labels(folder / "supplement.aux")
    loc = local_sources(folder)
    if (set(main) & set(sup) or all_labels.keys() != (main | sup).keys()
            or all_labels.keys() != loc.keys()):
        raise ValueError("inconsistent label inventory")
    old = (ROOT / "reference/labels.tsv").read_text(encoding="ascii").splitlines()
    result = [old[0]+"\tnew_id\tnew_number\tvolume\tvolume_page\tjoined_page\tnew_source"]
    seen = set()
    former = set()
    for row in old[1:]:
        key = row.split("\t")[0]
        if key in former:
            raise ValueError(key)
        former.add(key)
        dest = ALIASES.get(key, key)
        if key.split(":")[0] in KINDS and dest != key:
            raise ValueError(f"unmatched result {key}")
        seen.add(dest)
        result.append(line(row, dest, main, sup, all_labels, loc))
    if len(former) != 196 or sum(k.split(":")[0] in KINDS for k in former) != 38:
        raise ValueError("incomplete original label list")
    for k in all_labels:
        if k not in seen:
            result.append(line("\t\t\t", k, main, sup, all_labels, loc))
    return ("\n".join(result)+"\n").encode("ascii")


def line(original, key, main, sup, combined, loc):
    volume = "article" if key in main else "supplement"
    num, page = (main if key in main else sup)[key]
    joined_num, joined_page = combined[key]
    if num != joined_num:
        raise ValueError(f"inconsistent numbering {key}")
    return "\t".join([original, key, num, volume, page, joined_page, loc[key]])

def check_reader_index():
    """Check each result link in the human-readable concordance."""
    import csv

    with (ROOT / "output/concordance.tsv").open(encoding="ascii", newline="") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    names = {"thm": "Theorem", "con": "Construction", "lem": "Lemma",
             "prop": "Proposition", "def": "Definition"}
    contents = (ROOT / "CONCORDANCE.md").read_text(encoding="utf-8")
    source_lines = local_sources(ROOT / "paper")
    old, added = 0, 0
    for r in rows:
        key = r["new_id"]
        location = r["new_source"]
        if source_lines[key] != location:
            raise ValueError(f"bad TeX location {key}")
        kind = key.split(":")[0]
        if kind not in names:
            continue
        prefix = "| "
        if r["old_id"]:
            if r["old_id"].split(":")[0] not in names:
                continue  # section-level routing to the first applicable result
            old += 1
            prefix += f'{names[kind]} {r["old_number"]} (p. {r["old_page"]}) | '
        else:
            added += 1
        file, number = location.split(":")
        target = f'output/pdf/{r["volume"]}.pdf#page={r["volume_page"]}'
        prefix += (f'[{names[kind]} {r["new_number"]}]({target}) | '
                   f'[{location}](paper/{file}#L{number}) | ')
        if contents.count(prefix) != 1:
            raise ValueError(f"check the concordance for {key}")
    if (old, added) != (38, 4):
        raise ValueError(f"unexpected result counts {old}, {added}")
    print("The concordance links all 38 original results and four additional statements.")
