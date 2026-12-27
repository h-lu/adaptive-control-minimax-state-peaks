"""Resolve actual PDF actions and compare their targets to the TeX index.

All checks are local. For the source and edition checks see notes/bibliography.md.
No browser or PDF viewer is invoked.
"""
from collections import Counter
import csv
from pathlib import Path
import sys

from pypdf import PdfReader

OUT = Path(__file__).resolve().parents[1] / "output"
COMPANION = {"article.pdf": "supplement.pdf", "supplement.pdf": "article.pdf"}
REFERENCES = {
    "Basu": "https://www.math.purdue.edu/~sbasu/raag_survey2011_final-sep4-2014.pdf",
    "CH": "https://proceedings.mlr.press/v134/chen21c.html",
    "Ho": "https://arxiv.org/abs/2608.13651v1",
    "HD": "https://arxiv.org/abs/2010.00204",
    "HMD": "https://arxiv.org/abs/1812.10910",
    "Prekopa": "https://rutcor.rutgers.edu/Prekopa/pdf/SCIENT2.pdf",
    "Rantzer": "https://proceedings.mlr.press/v144/rantzer21a.html",
    "Dual": "https://arxiv.org/abs/2604.18550v3",
    "Fully": "https://arxiv.org/abs/2511.22753v1",
}


def anchor(key, number):
    if key.startswith("sec:"):
        if "." in number:
            return "subsection."+number
        return ("appendix." if number.isalpha() else "section.")+number
    if key.startswith("eq:"):
        return "equation."+number
    if key.startswith("tab:"):
        return "table."+number
    assert key.split(":")[0] in {"def", "prop", "thm", "con", "lem"}
    return "theorem."+number


def destinations(index, docs):
    labels = {name: {} for name in docs}
    with index.open(encoding="ascii", newline="") as f:
        for entry in csv.DictReader(f, delimiter="\t"):
            key, number = entry["new_id"], entry["new_number"]
            name = anchor(key, number)
            for file, page in ((entry["volume"]+".pdf", entry["volume_page"]),
                               ("complete.pdf", entry["joined_page"])):
                item = key, number, int(page)
                assert labels[file].setdefault(name, item) == item
    assert len(labels["complete.pdf"]) == 230
    assert labels["article.pdf"].keys().isdisjoint(labels["supplement.pdf"])
    assert (labels["article.pdf"].keys() | labels["supplement.pdf"].keys()
            == labels["complete.pdf"].keys())
    actual = {}
    for file, doc in docs.items():
        targets = actual[file] = {}
        for name, dest in doc.named_destinations.items():
            page = doc.get_destination_page_number(dest)+1
            assert 1 <= page <= len(doc.pages), name
            if name.startswith("page."):
                assert page == int(name[5:]), name
            if name.startswith("cite."):
                assert name not in targets, name
            targets[name] = page, dest.get("/Top")
        for name, (key, _, page) in labels[file].items():
            assert targets[name][0] == page, (file, key, page, targets[name])
        references = ["Prekopa"] if file == "supplement.pdf" else list(REFERENCES)
        assert {s[5:] for s in targets if s.startswith("cite.")} == set(references)
        for n, key in enumerate(references, 1):
            labels[file]["cite."+key] = "cite:"+key, str(n), targets["cite."+key][0]
    return labels, actual


def check(folder, index):
    docs = {k: PdfReader(folder / k, strict=True) for k in (*COMPANION, "complete.pdf")}
    labels, actual = destinations(index, docs)
    rows = ["file\tpage\trect_pt\taction\tfile_or_uri\tdestination\tid\tnumber\ttarget_page\ttop_pt"]
    for file, doc in docs.items():
        assert doc.metadata.author == "Haibo Lu"
        prefix = "Supporting proofs for " if file == "supplement.pdf" else ""
        assert doc.metadata.title == prefix+"Minimax state peaks in adaptive control"
        links, fonts, uris, cites = Counter(), set(), set(), set()
        for index, page in enumerate(doc.pages, 1):
            width, height = float(page.mediabox.width), float(page.mediabox.height)
            assert abs(width-595.276) < 0.05 and abs(height-841.890) < 0.05
            assert page.rotation == 0
            for font in page["/Resources"]["/Font"].values():
                font = font.get_object()
                fonts.add(font["/BaseFont"])
                desc = font["/FontDescriptor"]
                assert any(key in desc for key in ("/FontFile", "/FontFile2", "/FontFile3"))
            for ref in page.get("/Annots", []):
                annotation = ref.get_object()
                assert annotation["/Subtype"] == "/Link", (file, index)
                x0, y0, x1, y1 = annotation["/Rect"]
                assert 0 <= x0 < x1 <= width and 0 <= y0 < y1 <= height
                xy = ",".join(f"{float(x):.3f}" for x in (x0, y0, x1, y1))
                action = annotation["/A"]
                kind = action["/S"]
                links[kind] += 1
                row = [file, str(index), xy, kind[1:]]
                if kind == "/URI":
                    uri = action["/URI"]
                    uris.add(uri)
                    key, = (k for k, v in REFERENCES.items() if v == uri)
                    assert "cite."+key in labels[file]
                    row.extend([uri, "", "cite:"+key, "", "", ""])
                else:
                    assert kind in ("/GoTo", "/GoToR")
                    target = file if kind == "/GoTo" else action["/F"]
                    if kind == "/GoToR":
                        assert target == COMPANION[file]
                    name = action["/D"]
                    dest_page, top = actual[target][name]
                    key, number, printed_page = labels[target][name]
                    assert dest_page == printed_page and 0 < top <= height
                    if name.startswith("cite."):
                        cites.add(name[5:])
                    row.extend([target, name, key, number, str(dest_page), f"{float(top):.3f}"])
                rows.append("\t".join(row))
        expected = {"Prekopa"} if file == "supplement.pdf" else set(REFERENCES)
        assert cites == expected and uris == {REFERENCES[k] for k in expected}
        assert links["/GoTo"] > 0 and (links["/GoToR"] > 0) == (file in COMPANION)
        print(f"{file}  {len(doc.pages)} A4 pages, {len(fonts)} embedded fonts, "
              f"{links['/GoTo']} internal links, {links['/GoToR']} companion links, "
              f"{links['/URI']} HTTPS annotations.")
    print("All named destinations resolve. All 230 indexed labels agree with the printed "
          "page index in both editions. Citation keys and HTTPS addresses match the bibliography.")
    return ("\n".join(rows)+"\n").encode("ascii")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use unoptimized Python for the checks.")
    if len(sys.argv) == 2:
        folder = Path(sys.argv[1])
        report = check(folder, folder / "concordance.tsv")
        (folder / "links.tsv").write_bytes(report)
    else:
        assert len(sys.argv) == 1
        assert check(OUT / "pdf", OUT / "concordance.tsv") == (OUT / "links.tsv").read_bytes()
