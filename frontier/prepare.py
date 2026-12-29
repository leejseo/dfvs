"""Prepare the pinned WordRAM modules in .lake and optionally run a command.

From the DFVS project root, after setting up the ordinary Lake dependencies:

    ./frontier/env.sh
    ./frontier/env.sh --offline lean -o .lake/dfvs-frontier/Frontier.olean frontier/Frontier.lean
    ./frontier/env.sh --offline leanchecker -v Frontier

The first invocation fetches only missing sources. To separate the download
from the build, use 'python3 frontier/prepare.py --fetch-only' first. The
upstream/ directory inside the cache can be copied to an offline machine.
The build uses the repository toolchain and Mathlib from 'lake env'.
"""

import fcntl
import hashlib
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
CACHE = ROOT / ".lake" / "dfvs-frontier"
REPOS = {
    "Cslib": "leanprover/cslib/563b555c8d96cd552e9943adf7bf560801c12603",
    "CslibFrontier": "cslib-community/cslib-frontier/f0eaf35eb76b91b54f5f62da8358e3f423a724d5",
}

# Topological order. These are SHA-256 digests of the unmodified upstream bytes.
MODULES = {
    "Cslib/Init": "7812733107476671016912f51414f4d81d93c642041d4504be6fe48047f2a787",
    "CslibFrontier/Init": "4b3f4ff971ba3714e317011aee101fe816beb2be0fb27ea1831560a378f6a27a",
    "Cslib/Foundations/Relation/RelatesInSteps": "b7ff2882ecf507652703192ec57a94522a96e1ce0b731d99af25b72d1d857e07",
    "Cslib/Computability/Circuit/Signature": "5f108a148398f9a443cdee3401f3e1daa713aa881154bea85cb20bf2e54aab16",
    "CslibFrontier/Computability/Circuit/SignatureHom": "99945a76ea19fb1fff5bd1a25b2ec64d5e475c415bc73433ef8c206514239a59",
    "CslibFrontier/Computability/GenericRAM/Defs": "032ee171e6297181f10773defa263d97f59e9dd8e9886c55c048c4956be0a4a8",
    "CslibFrontier/Computability/WordRAM/Basis": "a9ecdad3778f3d073e634552891e921e3de266a4ed98dcc999cdce746710cb69",
    "CslibFrontier/Tactic/WramOmega/Init": "3bec0973be6342bd30160ae191e4f6025e1641aa163aed24174efe18fa88eb25",
    "CslibFrontier/Computability/WordRAM/Defs": "99af085196f55611e480097122f6849e6684b381a96366b17315b196fe4310e3",
    "CslibFrontier/Computability/WordRAM/Allocation": "7871ed105387439eed8669b6eeedebc0414dd56f5cef67c5abe216be6a0fe79b",
    "CslibFrontier/Computability/WordRAM/Heap": "6d07431ad8e1bd0b9739d93df61c8aeed442b0cdb9bd426dc4a53a89787515c5",
    "CslibFrontier/Computability/WordRAM/ListArray": "2e125cf70a350666f8acbe6a4ff948780b6e618225446ae24b56dac4d7f3fab8",
}
LICENSE = "c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4"
NOTICE = "00ca7e7559d6e01ec16116193da48c3df1b0a6ee4b95e2ca4967d876f6919f9b"


def write(path, data):
    """Publish complete files only, keeping the time of unchanged files."""
    if path.is_file() and path.read_bytes() == data:
        return
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(path.suffix + ".part")
    tmp.write_bytes(data)
    tmp.replace(path)


def verified(package, name, expected, offline):
    repo = REPOS[package]
    path = CACHE / "upstream" / repo / name
    if path.is_file():
        data = path.read_bytes()
    else:
        if offline:
            raise SystemExit(f"Missing offline dependency {path}")
        url = f"https://raw.githubusercontent.com/{repo}/{name}"
        print(f"Fetching {package} {name}", file=sys.stderr, flush=True)
        data = subprocess.check_output([
            "curl", "--proto", "=https", "--fail", "--silent", "--show-error",
            "--retry", "2", "--max-time", "45", url,
        ])
    digest = hashlib.sha256(data).hexdigest()
    if digest != expected:
        raise SystemExit(f"SHA-256 mismatch for {path}\nexpected {expected}\nreceived {digest}")
    if not path.is_file():
        write(path, data)
    return data


def adapt(module, data):
    """The four local adaptations for Lean 4.33.1. Preserve all copyright headers."""
    if module == "Cslib/Init":
        data = b"".join(line for line in data.splitlines(keepends=True)
                        if not line.startswith((b"public import Cslib.", b"public import Batteries.")))
        change = "Omit CSLib linter and tactic imports and the Batteries linter import."
    elif module == "Cslib/Foundations/Relation/RelatesInSteps":
        prefix, marker, _ = data.partition(b"/-! ## Translating between")
        if not marker:
            raise SystemExit("Cannot locate the end of the required RelatesInSteps prefix")
        data = prefix.replace(b"public import Cslib.Foundations.Data.List.IsChainFromTo",
                              b"public import Cslib.Init\npublic import Mathlib.Logic.Relation")
        data += b"end Relation\n"
        change = ("Keep only the prefix before the list-chain translations. "
                  "Replace the IsChainFromTo import with Cslib.Init and Mathlib.Logic.Relation.")
    elif module == "CslibFrontier/Computability/Circuit/SignatureHom":
        data = data.replace(b"Mathlib.Basic.FunLike.Basic", b"Mathlib.Data.FunLike.Basic")
        change = "Use the Mathlib.Data.FunLike.Basic import path."
    elif module == "CslibFrontier/Computability/WordRAM/Allocation":
        prefix, marker, _ = data.partition(b"/-- A block below the frontier")
        if not marker:
            raise SystemExit("Cannot locate the end of the memory block definitions")
        data = prefix.replace(b"WordRAM.Notation", b"WordRAM.Defs")
        data = data.replace(b"\nimport CslibFrontier.Tactic.WramOmega\n", b"\n")
        data += b"end Block\nend Cslib.WordRAM\n"
        change = ("Keep the memory block definitions through Realizes. "
                  "Import Defs in place of Notation and omit the WramOmega tactic.")
    else:
        return data
    return f"-- Modified for DFVS on Lean 4.33.1. {change}\n".encode() + data


def prepare(offline):
    for package in REPOS:
        write(CACHE / package / "LICENSE", verified(package, "LICENSE", LICENSE, offline))
    write(CACHE / "CslibFrontier/NOTICE", verified("CslibFrontier", "NOTICE", NOTICE, offline))
    for module, expected in MODULES.items():
        name = module + ".lean"
        package = module.split("/")[0]
        data = verified(package, name, expected, offline)
        write(CACHE / name, adapt(module, data))


def build():
    # Rebuild the chain if the compiler, Lake pins or adapted sources change.
    # A failed build leaves no success marker. Never reuse a partial output.
    fingerprint = hashlib.sha256(subprocess.check_output(["lean", "--version"]))
    fingerprint.update((ROOT / "lake-manifest.json").read_bytes())
    for module in MODULES:
        fingerprint.update((CACHE / (module + ".lean")).read_bytes())
    marker = CACHE / "build.sha256"
    stamp = fingerprint.hexdigest().encode() + b"\n"
    if marker.is_file() and marker.read_bytes() == stamp and all(
        (CACHE / (module + suffix)).is_file()
        for module in MODULES for suffix in (".olean", ".olean.private", ".olean.server", ".ir")
    ):
        return
    if marker.exists():
        marker.unlink()
    for module in MODULES:
        print(f"Building {module}", file=sys.stderr, flush=True)
        subprocess.run(["lean", "-o", module + ".olean", module + ".lean"], cwd=CACHE, check=True)
    write(marker, stamp)


def main(args):
    offline = os.environ.get("DFVS_FRONTIER_OFFLINE") == "1"
    if args[:1] == ["--offline"]:
        offline = True
        args = args[1:]
    os.chdir(ROOT)
    CACHE.mkdir(parents=True, exist_ok=True)
    with (CACHE / "prepare.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        prepare(offline)
        if args == ["--fetch-only"]:
            return
        if not os.environ.get("LEAN_PATH"):
            raise SystemExit("Build with ./frontier/env.sh to use the project's Lake environment.")
        os.environ["LEAN_PATH"] = str(CACHE) + os.pathsep + os.environ["LEAN_PATH"]
        build()
    if not args:
        return
    if args[0] == "lean" and not any(x == "-R" or x.startswith("--root") for x in args):
        args[1:1] = ["-R", "frontier"]
    os.environ["DFVS_REPLAY_UPSTREAM"] = " ".join(m.replace("/", ".") for m in MODULES)
    os.execvp(args[0], args)


if __name__ == "__main__":
    try:
        main(sys.argv[1:])
    except subprocess.CalledProcessError as error:
        sys.exit(error.returncode)
    except OSError as error:
        sys.exit(str(error))
