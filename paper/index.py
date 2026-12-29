"""Check the manuscript's references against Lean and build its source links."""
from collections import defaultdict
from functools import lru_cache
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
PAPER = ROOT / "paper"
TEMP = ROOT / "tmp" / "pdfs"
SECTIONS = [
    ("2", "layers", "Basic Depth Exchange Layers"),
    ("3", "cuts", "Boundary MinCutTree Enumerate Candidate DFVS.Pool Cut Tree"),
    ("4", "flow", "FlowBasic Path Augment Flow Network"),
    ("5", "primitives", "ReachScan SCC Cycle"),
    ("6", "branching", "Hierarchy Branching Profile Choices"),
    ("7", "algorithm", "Traversal Algorithm Meter Accounting Visits"),
    ("8", "compression", "Compression Lift Reduction Measured Arcs"),
    ("9", "recursive", "Recursive Blocks RootCut Median DFVS.Pivot Decompose Chain Select SelectionCost SplitCost"),
    ("10", "conclusion", "Full Main"),
    ("11", "ram", "RamInput RamRows RamLayout RamCycle RamReach RamFilter RamCheck RamBridge RamStream RamMachine RamLabel RamLift RamMain"),
    ("12", "indexed", "RamProgram RamData RamLoad RamSubsets"),
    ("13", "indexedflow", "RamFlowBase RamFlowMachine RamFlowBuild RamFlowSearch RamFlowPath RamFlow RamFlowStorage RamFlowSafety RamFlowWords RamNetBase RamNet"),
    ("14", "indexedsplit", "RamSccMachine RamSccForest RamSccOrder RamSccRows RamScc RamSccBounds RamGraphSearch RamMedianProgram RamMedianOrder RamMedian RamMedianBounds RamDivision RamDivideRoot RamDivideRegion RamDivide RamDivideBounds"),
    ("15", "indexedticket", "RamTicketCode RamTicketProfile RamTicket RamTicketLoop RamTicketScalar RamTicketHierarchy RamTicketRows RamTicketInner RamTicketParse RamTicketProgram RamTicketWords"),
    ("16", "indexedsweep", "RamSides RamPool RamColor RamWalk RamFaithful RamWalkTime RamDisjoint"),
    ("17", "indexedsearch", "RamRestoreBase RamRestoreGuess RamRestore RamInduce RamSolveBound RamSolveJoin RamSolve RamSolveValid RamEnd"),
    ("18", "words", "RamStack RamAddress RamAddressLoad RamArena RamRegisters RamWord RamPhysical RamDriver"),
    ("19", "arrays", "RamArrayStack RamBuckets RamCertificate RamPacked"),
    ("20", "limbs", "RamLimb"),
    ("21", "flat", "Frontier Stack"),
    ("22", "recursion", "RamRecBase RamRecSafe RamRecStorage RamRecTrace RamRecDriver RamRec Control InitControl Induce Keys Merge Store Ports"),
    ("23", "slots", "Copy Scatter SplitStart Reinsert Isolate Slots Transfer Replies PackRoot GuessInput SubsetLoop Interleave GuessGuard Guesses SccBase SccStore SccUpdate SccStep SccSim SccPass SccRows SccReset PivotScan Pivot PivotReply SplitPivot Publish Restoration Accumulator Ascent Budgets Rounds Gates RegionStage RegionBanks RegionTest Regions RegionRounds MedianClear NetMasks NetNodes NetVertex NetArc NetLayout NetBuild FlowData FlowSetup FlowLink FlowRows FlowStep FlowLive FlowSim FlowScan FlowPath FlowRun FlowCall FlowReverse FlowFee NetFlow ResidualEdges ResidualRows ResidualPass Residual MedianRead MedianFill MedianScan MedianPair NetMedian RootQuery QueryRounds Timeline Visit Archive Schedule Account Joint Dedup Raw CheckCycle CheckMask CheckSet CutPath CutPick CutStage FarSide GateFilter GatePool GateWitness GuessIsolate GuessUnion GuessWork LinkArgs LinkCall LinkData LinkRun LinkStep LinkTransfer LinkWork Mixed MixedCall MixedFeed Pool TicketCost TicketCredit TicketDigits TicketLink TicketSupply TicketLoop TicketPort TicketSearch WalkBuild WalkCalls WalkReach WalkRun WorkMemory WorkTransfer GateLive MaskLoad GateMachine GateMove GateVisit GateLoop GateStart GateSelect WalkState WalkUpdate MaskDiff CutLoad CutFeed PoolResident GateResident GateResult Shade ShadeMark ShadeWrite ShadeRead ShadeFeed ShadeColor WalkBlock ThinCounter ThinStep ThinRun ThinNest WalkBranch WalkSelect FieldScan ProfileParse ParsedLoop RadixStep RadixRun RadixList ProfileScore ProfileAnchor ProfileLayout OuterInit RadixBatch RadixCharge CutControl CutDrive CutSide CutBridge LinkInput LinkScale LinkLaunch LinkDispatch LinkRows LinkPass LinkPivot LinkZero LinkReply LinkSplit LinkFront LinkBanks LinkMasks LinkWires LinkNet LinkFlow LinkForward LinkOut LinkBack LinkGuard LinkTables LinkQuery LinkRound ExactBoundary RowControl RowInstr RowPath RowMask RowInterval RowPlan RowOrder RowLive RowCharge RowBatch RowTotal Relocate LoadRegs ComposeRAM FuseStep FuseRows FuseCharge ProfileStart ProfileMachine ProfileCopy TicketCore TicketLift TicketEnter TicketWorker TicketWalk TicketController TicketBoot TicketMachine TicketTotal LinkChoice LinkTrial LinkCheck LinkSend LinkMerge LinkFinish LinkDoor LinkRoute LinkPause LinkService LinkExecute GateGuard TicketStatic LinkRanks LinkSubgraph LinkResidual LinkEvents LinkMedian LinkGate LinkRegions LinkFilter LinkAcyclic LinkDivision LinkIf LinkPlace LinkExit LinkSideExit LinkRoundMedian LinkAdvance LinkRounds LinkSeparator LinkRawSplit LinkPorts LinkDriver LinkPathNet LinkPathSweep LinkPathMasks LinkPathQuery LinkPathInspect LinkPathEntry LinkPathFee LinkPathDrive LinkPathRun LinkProjectCopy LinkProjectFlow LinkProjectBuild LinkProjectReach LinkProject LinkWitness LinkSelectCall LinkSelect LinkExtract LinkTerminals LinkReserve LinkSelector LinkAnswer LinkCarry LinkVisits LinkCycle LinkRaise LinkReset LinkVisit LinkIterate LinkKeys LinkInitial LinkEnumeration LinkStage LinkArchive LinkPoolEnd ResidentISA ResidentISAFrame ResidentISAGuard ResidentISATrial ResidentISAGate ResidentISACut ResidentISAPool ResidentISARun ResidentISASolve WalkISAGate WalkISAFrame WalkISAState WalkISAThin WalkISAShade WalkISAJobs WalkISARead WalkISABatch WalkISACut WalkISANest WalkISAExpand WalkISAChoose WalkISAColor WalkISARoute WalkISAPlan WalkISAMotion WalkISAChildren WalkISAArchive WalkISAPivot WalkISACheck TicketFee WalkISACert WalkISATraversal RecMove RecData RecArchive RecChild RecHeader RecSpawn RecNext RecJoin RecPlan RecProgram RecDispatch RecContinue RecVisits RecRun RecRoot TicketPatch TicketWindow RecCallback RecLocal RecClean RecWide RecLift RecInit RecStart RecSolve TicketAccess TicketBridge TicketInit TicketService BackRegisters BackTrace TicketBackCode TicketWitness TicketClean TicketBack BackCompression BackCursor BackBank BackInsert BackScatter BackDelivery BackApply BackFrame BackLimit BackLoop BackMove BackWalk BackUnwind BackRewind BackBudget BackTries BackReturn BackSetup BackAPI RecAttachSetup TicketFinish RecAttachTrace RecAttach BackClear BackList BackSeed BackHeader BackDescent BackArchive BackSolve WalkISATicket WalkISAPlacement WalkISAScrub WalkISAPort WalkISACall WalkWork WalkVote WalkWorker TicketQueryCore TicketQueryRun TicketQueryArgs TicketQuery TicketLocate TicketStored WalkRepeat WalkParts WalkLive WalkRounds TicketFields WalkPaintRead WalkPaintLoop WalkPaintData WalkPaintCall WalkAscendScan WalkAscend WalkPaint WalkISAReadLoop TicketAddress WalkISALeaf TicketTally TicketSeekCode TicketSeekRow TicketSeekRun TicketOffset WalkOuter WalkOpen WalkSweep EndAssembly EndSpec WalkISANodeBase WalkISANodeThin WalkISANodeNest WalkISANodeRead WalkISANodeArgs WalkISANodePick WalkISANode EndPoint EndWidth"),
    ("24", "search", "RamRelax Search Boot Trial Branch DFS Solve Guarantees"),
]
EXTRA = {p.stem for p in (ROOT / "frontier").glob("*.lean")
         if p.stem not in {"Audit", "Replay"} and not p.stem.endswith("Tests")}
if EXTRA != set((ROOT / "frontier/modules.txt").read_text().split()):
    raise SystemExit("Update frontier/modules.txt")


def module_key(name):
    """Keep the qualified name when a frontier module has the same file name."""
    short = name.removeprefix("DFVS.")
    return name if short in EXTRA else short


sections = [m for _, _, ms in SECTIONS for m in ms.split()]
core = {module_key("DFVS." + p.stem) for p in (ROOT / "DFVS").glob("*.lean")}
if set(sections) != EXTRA | core or len(sections) != len(set(sections)):
    raise SystemExit("Update the module concordance in paper/index.py")


def source_path(module):
    if module in EXTRA:
        return f"frontier/{module}.lean"
    file = module.removeprefix("DFVS.")
    return "Tests.lean" if file == "Tests" else f"DFVS/{file}.lean"


@lru_cache(maxsize=None)
def source_lines(module):
    path = ROOT / source_path(module)
    return path.read_text(encoding="utf-8").splitlines()


sources = defaultdict(list)
refs = defaultdict(list)
tests = set()
records = (TEMP / "index.tsv").read_text(encoding="utf-8").splitlines()
for row in records:
    module, name, start, end, raw, sig_end, body = row.split("\t")
    start, end, sig_end, body = map(int, (start, end, sig_end, body))
    if start:
        module = module_key(module)
        name = name.removeprefix("DFVS.")
        if not 1 <= start <= end <= len(source_lines(module)):
            raise SystemExit(f"Invalid source range for {name}")
        if (sig_end or body) and not start <= sig_end <= body <= end:
            raise SystemExit(f"Inconsistent proof range for {name}")
        if module == "Tests":
            tests.add(name)
        else:
            sources[module].append((start, end, name, raw.startswith("_private."), sig_end, body))
        refs[name].append((module, start, end, sig_end, body))


def link(module, lo, hi):
    span = f"L{lo}-L{hi}" if lo != hi else f"L{lo}"
    return f"{source_path(module)}#{span}"


def tex_link(*args):
    return link(*args).replace("#", r"\#")


def margin_row(role, ref):
    module, start, end, sig_end, body = ref
    if role == "statement":
        end = sig_end
    if role == "proof":
        start = body
    if not start or not end:
        raise SystemExit(f"No {role} for {ref}. Check the referenced Lean declaration.")
    lines = f"{start}--{end}" if start != end else str(start)
    return rf"\sourcerow{{{tex_link(module, start, end)}}}{{{Path(source_path(module)).name}}}{{{lines}}}"


# A tag in the margin may cite several declarations for a combined statement.
links = {}
margins = {}
mentions = defaultdict(list)
count = defaultdict(int)
tag_pattern = re.compile(r"\\lean(statement|proof|def)?\{([^{}]+)\}")
env_pattern = re.compile(r"\\begin\{(theorem|lemma|corollary|proposition|example|proof|definition)\}")


def check_pairs(file, lines):
    """Each result must link both the types and the bodies of its Lean declarations."""
    pending = set()
    for line, sentence in enumerate(lines, 1):
        env = env_pattern.match(sentence.strip())
        if not env:
            continue
        expected = {"proof": "proof", "definition": "def"}.get(env[1], "statement")
        tag = tag_pattern.match(lines[line].strip()) if line < len(lines) else None
        if not tag or tag[1] != expected:
            raise SystemExit(f"{file.name}:{line} needs a {expected} tab")
        names = {name.strip() for name in tag[2].split(",")}
        if expected == "proof":
            if not pending or pending - names:
                raise SystemExit(f"{file.name}:{line} has a mismatched proof tab for {pending}")
            pending.clear()
        elif expected == "statement":
            if pending:
                raise SystemExit(f"{file.name}:{line} is missing the previous proof for {pending}")
            pending = names
    if pending:
        raise SystemExit(f"{file.name} is missing a proof for {pending}")


for file in sorted(PAPER.glob("*.tex")):
    contents = file.read_text(encoding="utf-8").splitlines()
    check_pairs(file, contents)
    for line, sentence in enumerate(contents, 1):
        for role, names in tag_pattern.findall(sentence):
            if names in {"DFVS", "Recursive"} and not role:
                continue
            rows = []
            for name in names.split(","):
                name = name.strip()
                if len(refs[name]) != 1:
                    raise SystemExit(f"{file.name}:{line} has no unique location for {name}")
                ref = refs[name][0]
                path = tex_link(*ref[:3])
                if not role:
                    links[name] = rf"\expandafter\def\csname src@{name}\endcsname{{{path}}}"
                mentions[name].append((file.name, line))
                if role:
                    rows.append(margin_row(role, ref))
            if role:
                count[role] += 1
                key = f"{role}@{names}"
                entries = "".join(rows)
                margins[key] = rf"\expandafter\def\csname {key}\endcsname{{{entries}}}"
(TEMP / "links.tex").write_text(
    "".join(d[k] + "\n" for d in (links, margins) for k in sorted(d)), encoding="utf-8"
)
if not tests:
    raise SystemExit("Missing examples from Tests.lean")
if tests - mentions.keys():
    raise SystemExit(f"Unreferenced examples in Tests.lean: {tests - mentions.keys()}")
print("Margin references:", dict(count))

code = chr(96)
lines = [
    "# Declaration index", "",
    f"Lean reports **{len(records) - len(tests):,} declarations** in the project, including the Word-RAM modules and elaborator-generated names. "
    f"This index covers all **{sum(map(len, sources.values())):,}** with source locations. "
    f"The manuscript cites **{len(mentions) - len(tests)} distinct declarations** directly. "
    "The remaining rows include local lemmas, auxiliary definitions and generated eliminators.",
    "",
    "Each name links to its full declaration. For theorems, the statement and proof links select the "
    "corresponding lines separately. The right column links to margin tabs and inline "
    "mentions in the manuscript. For supporting declarations the section heading gives the surrounding "
    "argument. Names omit the common " + code + "DFVS." + code + " prefix. "
    "The audit also checks declarations without source locations.", "",
    "The anonymous examples in [Tests.lean](../Tests.lean) are separate from the library. "
    "Their links appear in [Section 10.3](conclusion.tex#L" +
    str(min(i for t in tests for f,i in mentions[t] if f == "conclusion.tex")) +
    ") and [Section 11](ram.tex#L" +
    str(min(i for t in tests for f,i in mentions[t] if f == "ram.tex")) + ").", "",
    "Regenerate this file with " + code + "./paper/build.sh" + code + ".", ""
]
for number, sec, mods in SECTIONS:
    title = re.search(r"\\section\{([^{}]+)\}", (PAPER / (sec + ".tex")).read_text()).group(1)
    lines += [f"## [{number}. {title}]({sec}.tex)", ""]
    for mod in mods.split():
        if not sources[mod]:
            raise SystemExit("Missing declarations for " + mod)
        lines += [f"### [{mod}](../{source_path(mod)})", "",
                  "| Lean declaration | Manuscript |", "|---|---|"]
        for start, end, name, private, sig_end, body in sorted(sources[mod]):
            label = f"[{code}{name}{code}](../{link(mod, start, end)})"
            if private:
                label += " (private)"
            if sig_end:
                label += f" · [statement](../{link(mod, start, sig_end)})"
                label += f" · [proof](../{link(mod, body, end)})"
            seen = list(dict.fromkeys(mentions.get(name, ())))
            text = ", ".join(f"[{f[:-4]} L{i}]({f}#L{i})" for f, i in seen) or f"§{number}"
            lines.append(f"| {label} | {text} |")
        lines.append("")
(PAPER / "DECLARATIONS.md").write_text("\n".join(lines), encoding="utf-8")
print(f"Linked {sum(map(len, mentions.values()))} references to {len(mentions) - len(tests)} declarations and {len(tests)} examples.")
