#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
./runlean lake build
./frontier/build.sh
./frontier/env.sh lean frontier/Audit.lean
for test in frontier/*Tests.lean; do
  ./frontier/env.sh lean --run "$test"
done
set -- Cslib CslibFrontier
while read -r module; do
  set -- "$@" "$module"
done < frontier/modules.txt
LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}" ./frontier/env.sh leanchecker -v "$@"
echo "CSLib, CSLib Frontier and DFVS Word-RAM proofs passed kernel replay"
