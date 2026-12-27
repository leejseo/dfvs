"""Check the companion's references against Lean and build its source links."""
from collections import defaultdict
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
PAPER = ROOT / "paper"
TEMP = ROOT / "tmp" / "pdfs"
SECTIONS = [
    ("2", "layers", "Basic Depth Exchange Layers"),
    ("3", "cuts", "Boundary MinCutTree Enumerate Candidate Pool Cut Tree"),
    ("4", "flow", "FlowBasic Path Augment Flow Network"),
    ("5", "primitives", "ReachScan SCC Cycle"),
    ("6", "branching", "Hierarchy Branching Profile Choices"),
    ("7", "algorithm", "Traversal Algorithm Meter Accounting Visits"),
    ("8", "compression", "Compression Lift Reduction Measured Arcs"),
    ("9", "recursive", "Recursive Blocks RootCut Median Pivot Decompose Chain Select SelectionCost SplitCost"),
    ("10", "conclusion", "Full Main"),
]
sections = {m: (num, sec) for num, sec, ms in SECTIONS for m in ms.split()}
if set(sections) != {p.stem for p in (ROOT / "DFVS").glob("*.lean")}:
    raise SystemExit("Update the module concordance in paper/index.py")
sources = defaultdict(list)
refs = defaultdict(list)
records = (TEMP / "index.tsv").read_text(encoding="utf-8").splitlines()
for row in records:
    module, name, start, end, raw = row.split("\t")
    if int(start):
        module = module.removeprefix("DFVS.")
        name = name.removeprefix("DFVS.")
        path = ROOT / "DFVS" / (module + ".lean")
        if not 1 <= int(start) <= int(end) <= len(path.read_text(encoding="utf-8").splitlines()):
            raise SystemExit(f"Invalid source range for {name}")
        sources[module].append((int(start), int(end), name, raw.startswith("_private.")))
        refs[name].append((module, start, end))

# Two namespace labels in the prose are not declarations.
links = {}
mentions = defaultdict(list)
for file in sorted(PAPER.glob("*.tex")):
    for line, sentence in enumerate(file.read_text(encoding="utf-8").splitlines(), 1):
        for name in re.findall(r"\\lean\{([^{}]+)\}", sentence):
            if name in {"DFVS", "Recursive"}:
                continue
            if len(refs[name]) != 1:
                raise SystemExit(f"{file.name}:{line} has no unique location for {name}")
            mod, start, end = refs[name][0]
            path = f"DFVS/{mod}.lean"
            links[name] = rf"\expandafter\def\csname src@{name}\endcsname{{{path}\#L{start}-L{end}}}"
            mentions[name].append((file.name, line))
(TEMP / "links.tex").write_text("\n".join(links[k] for k in sorted(links)) + "\n", encoding="utf-8")

code = chr(96)
lines = [
    "# Declaration index", "",
    f"Lean reports **{len(records):,} declarations** in the library, including elaborator-generated names. "
    f"This index covers all **{sum(map(len, sources.values())):,}** with source locations. "
    f"The companion names **{len(links)} distinct declarations** directly. "
    "The remaining rows include local lemmas, auxiliary definitions and generated eliminators.",
    "",
    "The left column links to the source range Lean recorded. The right column links to explicit "
    "mentions in the companion. For supporting declarations the section heading gives the surrounding "
    "argument. Names omit the common " + code + "DFVS." + code + " prefix. "
    "The audit also checks declarations without source locations.", "",
    "Regenerate this file with " + code + "./paper/build.sh" + code + ".", ""
]
for number, sec, mods in SECTIONS:
    title = re.search(r"\\section\{([^{}]+)\}", (PAPER / (sec + ".tex")).read_text()).group(1)
    lines += [f"## [{number}. {title}]({sec}.tex)", ""]
    for mod in mods.split():
        if not sources[mod]:
            raise SystemExit("Missing declarations for " + mod)
        lines += [f"### [{mod}](../DFVS/{mod}.lean)", "",
                  "| Lean declaration | Companion |", "|---|---|"]
        for start, end, name, private in sorted(sources[mod]):
            link = f"[{code}{name}{code}](../DFVS/{mod}.lean#L{start}-L{end})"
            if private:
                link += " (private)"
            seen = list(dict.fromkeys(mentions.get(name, ())))
            text = ", ".join(f"[{f[:-4]} L{i}]({f}#L{i})" for f, i in seen) or f"§{number}"
            lines.append(f"| {link} | {text} |")
        lines.append("")
(PAPER / "DECLARATIONS.md").write_text("\n".join(lines), encoding="utf-8")
print(f"Linked {sum(map(len, mentions.values()))} references to {len(links)} declarations.")
