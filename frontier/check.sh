#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
./runlean lake build
./frontier/build.sh
./frontier/env.sh lean frontier/Audit.lean
./frontier/env.sh lean --run frontier/Tests.lean
LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}" ./frontier/env.sh leanchecker -v Cslib CslibFrontier Frontier Stack
echo "CSLib, CSLib Frontier and DFVS Word-RAM proofs passed kernel replay"
