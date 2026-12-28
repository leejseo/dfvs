#!/usr/bin/env python3
"""Check the generated C reachable from the indexed solver and physical interface.

First run ./runlean lake build DFVS.RamDriver. Then run python3 ProgramAudit.py
or python3 ProgramAudit.py --details. This reads the build artifacts as they
stand, including specialized functions, continuations and static closures.
It does not rebuild them.

This is a regression test for the pinned Lean compiler. In particular, Lean
may retain expensive type indices as arguments of partially applied functions.
A source search through executable definitions would miss that problem.

The check follows syntactic references, not the targets of dynamic lean_apply
calls. It inspects the code stored in continuations, without assuming that a
particular continuation runs. It does not certify the cost of the Lean
runtime, including functional updates, allocation or arithmetic. The time
theorems concern transitions of the indexed machine.
"""

import argparse
from collections import deque
from dataclasses import dataclass
from itertools import groupby
from pathlib import Path
import re
import sys

ROOTS = ["lp_dfvs_DFVS_Indexed_" + x for x in ("dfvs", "WordRAM_execute", "WordRAM_fetch", "WordRAM_stepAt", "WordRAM_boot", "WordRAM_runWith")]
IR = Path(__file__).resolve().parent / ".lake/build/ir/DFVS"

# Names before compiler specialization. Keep this list narrow. In particular,
# schedules, set enumeration, hierarchy specifications and Code.eval are absent.
def family(prefix, names):
    return {prefix + "." + name for name in names.split()}


HELPERS = (
    {"Function.update", "Flow.Network.reverse"}
    | family("Cut.Net", "gate orig sink")
    | family("Indexed", "capM children cup dfvs diff one single zero")
    | family("Indexed.Control", "pop start tickAt")
    | family("Indexed.WordRAM", "execute fetch input output stepAt boot dispatch result runWith")
    | family("RamAddress", """
        Layout.place Layout.single bit clear dedup digits emit lookup pair
        restrict stride tabulate test vertex write
    """)
    | family("Indexed.Code", "back certify clock keep keepMap scan size")
    | family("Indexed.Data", """
        acyclicRegion anyPath arcWire arcWires bottom boundary card checkSet
        chooseCut chooseStep clearBit color compressKnown disjoint divideAt emit
        enumSub find finishRegion flowTables hasSize induce internalEdge isolate
        join joinGuess keepArc keepVertex labels list load loadFrom loops
        materialize nested net nodes path pivot promote query radix rankStep
        reach regions restore restoreList restoreOne rootPair rounds run saveFirst
        searchValid select side smaller solveValid split subset subsets tab
        tablesFrom test thin traceChoice traverse tryBudgets tryGuess vertexWires
        vertices visit walkNet walkWire wireAt wires witness
    """)
    | family("RamFlow", "addCell blank deadline initial origin output step target usable")
    | family("RamMedian", "add advance arcTime clear entry fill pair program side")
    | family("RamScc", "blank clear emit empty enter leave load program programFrom reset step test")
    | family("RamTicket.Gen", "cells down load map pair radix table")
    | family("RamTicket.Index", "addCell allCells")
    | family("RamTicket.Meta", """
        begins budget cnt cutLoops cutRadix del interval last least loops
        maskLoops maskRadix optionRadix planLoops pos rowKeys rowLoop slotLoop
        splitLoop start width
    """)
    | family("RamTicket", """
        anchorAt attach batch best bump cell chooseAt climb countdown fields
        finKeys fromOne fromZero gather height layout metadata parseBits parser
        periodAt power prepare program score setKeys span store tickets total
        towerAt validate
    """)
)

# These functions can build call frames eagerly. Each directly recursive
# implementation has one self-call and places its result in Code.call.
DIRECT = (
    family("Indexed.Code", "back certify")
    | family("Indexed.Data", "arcWires enumSub nested tryBudgets vertices")
    | family("RamTicket", "attach best chooseAt Meta.least parseBits span")
)
# Other recursive components may refer to themselves via saved continuations.
RECURSIVE = (
    DIRECT
    | {"Indexed.children"}
    | family("Indexed.Code", "clock scan")
    | family("Indexed.Data", "anyPath path restoreList rounds searchValid traverse")
    | family("RamTicket", "climb countdown gather Gen.cells Gen.down")
)
LIBRARY = set("""
    lp_mathlib_Function_Embedding_refl___lam__0___boxed
    l_List_isEmpty___redArg l_Option_instDecidableEq___redArg l_instDecidableEqFin___boxed
    l_instDecidableEqProd___redArg l_instDecidableEqSum_decEq___redArg
    lp_mathlib_Function_update___boxed lp_mathlib_Function_update___redArg
""".split())
RUNTIME = {"LEAN_SCALAR_PTR_LITERAL"} | {"lean_" + x for x in """
    alloc_closure alloc_ctor apply_1 apply_2 apply_3 apply_4 apply_6
    array_fget_borrowed array_get_size array_push box closure_set ctor_get
    ctor_get_uint8 ctor_set ctor_set_tag dec dec_ref dec_ref_known del_object
    inc inc_n inc_ref inc_ref_n internal_panic_unreachable is_exclusive nat_add
    nat_dec_eq nat_dec_le nat_dec_lt nat_div nat_mod nat_mul nat_shiftl
    nat_shiftr nat_sub obj_once obj_tag unbox unsigned_to_nat
""".split()}

# Lean emits one declaration per line. Ignore prototypes. Follow both
# name(...) calls and references such as .m_fun = (void*)name. Fold the
# initializer _init_name into the symbol initialized by lean_obj_once.
NAME = r"(?:_init_)?lp?_\w+"
DEF = re.compile(r"^(?:LEAN_EXPORT |static )?(?:const )?\w+\*? (" + NAME + r")(\([^;{}]*\)\s*\{| = .*)")
REF = re.compile(r"\b" + NAME + r"\b")
CALL = re.compile(r"\b(\w+)\s*\(")
PRIMITIVE = re.compile(r"\blean_\w+\b")
C_TYPES = {"lean_object", "lean_array_object", "lean_closure_object", "lean_ctor_object"}


def key(name):
    return name.removeprefix("_init_")


def short(name):
    name = re.sub(r"^lp_dfvs_(?:__private_DFVS_\w+?_\d+__)?", "", name)
    name = re.split(r"___(?:at___|[e]?lam__|redArg|boxed|closed__)", name, maxsplit=1)[0]
    return name.removeprefix("DFVS_").replace("_", ".")


@dataclass
class Definition:
    loc: str
    body: str
    refs: set
    calls: set


def read_ir(directory):
    defs = {}
    for path in sorted(directory.glob("*.c")):
        lines = enumerate(path.read_text(encoding="utf8").splitlines(), 1)
        for number, line in lines:
            match = DEF.match(line)
            if not match:
                continue
            name, body = match.groups()
            name = key(name)
            loc = f"{path.name}:{number}"
            if name in defs:
                sys.exit(f"{loc} duplicates {defs[name].loc}")
            if body.startswith("("):
                depth = 1
                chunk = []
                for _, line in lines:
                    chunk.append(line)
                    depth += line.count("{") - line.count("}")
                    if depth == 0:
                        break
                if depth:
                    sys.exit(f"Unterminated definition at {loc}")
                body = "\n".join(chunk)
            elif not body.endswith(";"):
                sys.exit(f"Unexpected initializer at {loc}")
            refs = set(map(key, REF.findall(body)))
            calls = set(map(key, CALL.findall(body))) - {"if", "switch", "return", "sizeof"}
            defs[name] = Definition(loc, body, refs, calls)
    for root in ROOTS:
        if root not in defs:
            sys.exit(f"No {root} in {directory}. Build DFVS.RamDriver first.")
    return defs


def reachable(defs):
    pred = dict.fromkeys(ROOTS)
    queue = deque(ROOTS)
    while queue:
        name = queue.popleft()
        if name in defs:
            for target in sorted(defs[name].refs):
                if target not in pred:
                    pred[target] = name
                    queue.append(target)
    return pred


def cycles(graph):
    """Tarjan components containing a cycle, including self-calls."""
    stack, active, seen = [], set(), {}

    def visit(x):
        index = low = seen[x] = len(seen)
        stack.append(x)
        active.add(x)
        for y in sorted(graph[x]):
            if y not in seen:
                low = min(low, (yield from visit(y)))
            elif y in active:
                low = min(low, seen[y])
        if low == index:
            component = []
            while True:
                y = stack.pop()
                active.remove(y)
                component.append(y)
                if y == x:
                    break
            if len(component) > 1 or x in graph[x]:
                yield component
        return low

    for name in sorted(graph):
        if name not in seen:
            yield from visit(name)


def builds_call(name, body):
    # In the pinned backend Code.call has tag 2, two pointers and no
    # scalar fields. Look for the fresh allocation path beside any reuse.
    results = re.findall(r"(\w+) = " + name + r"\(", body)
    if len(results) != 1:
        return False
    frames = re.findall(r"(\w+) = lean_alloc_ctor\(2, 2, 0\);", body)
    return any(f"lean_ctor_set({x}, 0, {results[0]});" in body for x in frames)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ir", type=Path, default=IR, help="Directory containing generated DFVS C files")
    parser.add_argument("--details", action="store_true", help="List reachable helpers and recursion")
    args = parser.parse_args()
    defs = read_ir(args.ir)
    # The convenience wrapper additionally selects the hardware width.
    # Keep host-side sizing (length of the input, Size.bits, Control.ones)
    # separate from the step function and the driver.
    wrapper = "lp_dfvs_DFVS_Indexed_WordRAM_solve"
    calls = {short(f) for f in defs[wrapper].refs}
    expected = {
        "l.List.lengthTR", "Indexed.Control.ones", "Indexed.Size.bits",
        "Indexed.WordRAM.emptyBank", "Indexed.WordRAM.execute", "Indexed.WordRAM.fetch",
        "Indexed.WordRAM.runWith", "Indexed.WordRAM.solve",
    }
    if calls != expected:
        sys.exit(f"Unexpected changes to the driver wrapper: {sorted(calls ^ expected)}")
    pred = reachable(defs)
    nodes = defs.keys() & pred.keys()
    external = pred.keys() - nodes
    helpers = set(map(short, nodes))
    errors = {}

    def report(reason, name):
        # One shortest witness per diagnostic, skipping duplicate specializations.
        steps = []
        while name:
            steps.append(short(name))
            name = pred[name]
        route = " -> ".join(x for x, _ in groupby(reversed(steps)))
        if reason not in errors or len(route) < len(errors[reason]):
            errors[reason] = route

    for name in sorted(external - LIBRARY):
        report("unreviewed external symbol " + name, name)
    for name in sorted(nodes):
        d = defs[name]
        if short(name) not in HELPERS:
            report("unreviewed helper " + short(name), name)
        # Also catch a runtime primitive stored as a function pointer.
        primitives = (d.calls - d.refs) | (set(PRIMITIVE.findall(d.body)) - C_TYPES)
        for call in primitives - RUNTIME:
            report("unreviewed primitive " + call, name)
        # The driver has one tail loop. Its only recursive branch
        # decrements the remaining count and calls the transition once.
        if name == "lp_dfvs_DFVS_Indexed_WordRAM_dispatch___redArg":
            if (d.body.count("goto _start;") != 1 or d.body.count("lean_nat_sub(") != 1 or
                    d.body.count("lp_dfvs_DFVS_Indexed_WordRAM_stepAt___redArg(") != 1):
                report("unexpected dispatch loop", name)
        elif re.search(r"\bgoto _start;|\b(?:for|while)\s*\(", d.body):
            report("loop in " + d.loc, name)
    # A missing entry can indicate an incomplete build or a compiler format
    # change that stopped us following a continuation or specialized clone.
    missing = HELPERS - helpers
    if missing:
        errors["missing expected helpers"] = ", ".join(sorted(missing))

    direct = list(cycles({x: defs[x].calls & nodes for x in nodes}))
    full = list(cycles({x: defs[x].refs & nodes for x in nodes}))
    for group in direct:
        x = group[0]
        if len(group) != 1 or short(x) not in DIRECT or not builds_call(x, defs[x].body):
            report("unexpected direct recursion in " + defs[x].loc, x)
    for group in full:
        names = set(map(short, group))
        if len(names) != 1 or not names <= RECURSIVE:
            report("unexpected reference cycle in " + defs[group[0]].loc, group[0])

    print(f"Indexed solver entry points reach {len(nodes)} generated definitions "
          f"({len(helpers)} helpers) and {len(external)} library symbols")
    print(f"{len(direct)} direct recursive components, "
          f"{len(full)} including references in closures")
    if args.details:
        for caption, group in [("Helpers", helpers), ("Library", external),
                               ("Direct recursion", {short(x[0]) for x in direct}),
                               ("All recursion", {short(x[0]) for x in full})]:
            print(caption + "\n  " + "\n  ".join(sorted(group)))
    for reason, route in sorted(errors.items()):
        print(f"{reason}\n  {route}", file=sys.stderr)
    if errors:
        sys.exit("Generated C audit failed")
    print("Generated C audit passed")


if __name__ == "__main__":
    main()
