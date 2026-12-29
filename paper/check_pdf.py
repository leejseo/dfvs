"""Check the printed manuscript against the Lean ranges after paper/build.sh.

The current template puts source links to the right of x = 482 pt, except
on the title page. The center of each printed line must lie in its own
clickable rectangle. Requires pdftotext (Poppler) and mutool (MuPDF).
"""
from collections import defaultdict
from pathlib import Path
import re
import subprocess

PAPER = Path(__file__).resolve().parent
ROOT = PAPER.parent
TEMP = ROOT / "tmp/pdfs"
PDF = ROOT / "output/pdf/DFVS.pdf"
URL = "https://github.com/leejseo/dfvs/blob/main/"
MARGIN = 482
ROLES = {"statement": "Statement", "proof": "Proof", "def": "Definition"}


def run(*args):
    return subprocess.check_output(args, encoding="utf-8")


def expand(name):
    source = (PAPER / (name + ".tex")).read_text(encoding="utf-8")
    return re.sub(r"\\input\{([^}]+)\}", lambda m: expand(m[1]), source)


def expected():
    """Reconstruct the ordered tabs from the parser output and TeX sources."""
    declarations = {}
    for row in (TEMP / "index.tsv").read_text(encoding="utf-8").splitlines():
        module, name, lo, hi, _, last, first = row.split("\t")
        if lo != "0":
            path = module.replace(".", "/") + ".lean"
            if "/" not in path and module != "Tests":
                path = "frontier/" + path
            declarations[name.removeprefix("DFVS.")] = path, lo, hi, last, first
    for kind, names in re.findall(r"\\lean(statement|proof|def)\{([^}]+)\}", expand("main")):
        yield ROLES[kind]
        for name in names.split(","):
            path, lo, hi, last, first = declarations[name.strip()]
            if kind == "statement":
                hi = last
            if kind == "proof":
                lo = first
            yield URL + path + "#L" + lo + ("-L" + hi if hi != lo else "")


def annotations():
    """Read the page tree in display order, independent of PDF object order."""
    pages = run("mutool", "show", PDF, "pages")
    objects = {}
    for row in run("mutool", "show", PDF, "grep").splitlines():
        if row[:1].isdigit():
            objects[row.split()[0]] = row
    for pg, obj in re.findall(r"page (\d+) = (\d+) 0 R", pages):
        group = re.search(r"/Annots\[([^]]*)\]", objects[obj])
        if group:
            for num in re.findall(r"(\d+) 0 R", group[1]):
                row = objects[num]
                uri = re.search(r"/URI\(([^)]+)\)", row)
                if uri and "/Subtype/Link" in row:
                    rect = re.search(r"/Rect\[([^]]+)\]", row)
                    yield int(pg), tuple(map(float, rect[1].split())), uri[1]


def printed(links):
    """Match each filename and line range to the link underneath both."""
    pages = defaultdict(list)
    height = {}
    for row in run("pdftotext", "-tsv", PDF, "-").splitlines()[1:]:
        fields = row.split("\t")
        pg = int(fields[1])
        x, y, w, h = map(float, fields[6:10])
        if fields[0] == "1":
            height[pg] = h
        elif fields[0] == "5" and pg > 1 and x >= MARGIN:
            pages[pg].append((y+h/2, x+w/2, fields[-1]))
    for pg, words in sorted(pages.items()):
        for y, x, text in sorted(words):
            if text in ROLES.values():
                yield text
                continue
            found = [(r, u) for r, u in links[pg] if r[0] <= x <= r[2]
                     and r[1] <= height[pg]-y <= r[3]]
            if len(found) != 1:
                raise SystemExit(f"Page {pg}, {text} at {x:.1f}, {y:.1f} has {len(found)} links")
            _, url = found[0]
            path, span = url.split("#L")
            label = Path(path).name if text.endswith(".lean") else span.replace("-L", "–")
            if text != label:
                raise SystemExit(f"Page {pg} prints {text} over {url}")
            if text.endswith(".lean"):
                yield url
        for (left, low, right, high), url in sorted(links[pg], key=lambda x: -x[0][1]):
            if sum(left <= x <= right and low <= height[pg]-y <= high for y, x, _ in words) != 2:
                raise SystemExit(f"Page {pg} needs a filename and range over {url}")


def main():
    anchors = set()
    links = defaultdict(list)
    for pg, rect, url in annotations():
        if url.startswith(URL) and ".lean#L" in url:
            anchors.add(url[len(URL):])
        if pg > 1 and rect[0] >= MARGIN:
            links[pg].append((rect, url))
    tex = (TEMP / "links.tex").read_text(encoding="utf-8").replace(r"\#", "#")
    sources = set(re.findall(r"(?:DFVS/\w+|frontier/\w+|Tests)\.lean#L\d+(?:-L\d+)?", tex))
    if anchors != sources:
        raise SystemExit(f"Unexpected or missing PDF targets {anchors ^ sources}")
    want, got = list(expected()), list(printed(links))
    if not want or len(want) != len(got):
        raise SystemExit(f"Expected {len(want)} margin items, found {len(got)}")
    for i, (a, b) in enumerate(zip(want, got), 1):
        if a != b:
            raise SystemExit(f"Margin item {i} should be {a}, found {b}")
    rows = sum(map(len, links.values()))
    print(f"Verified {len(sources)} Lean targets and {rows} clickable rows in {len(want)-rows} tabs.")


if __name__ == "__main__":
    main()
