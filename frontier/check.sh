#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
./runlean lake build
./frontier/build.sh
./frontier/env.sh lean frontier/Audit.lean
for test in frontier/*Tests.lean; do
  ./frontier/env.sh lean --run "$test"
done
LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}" ./frontier/env.sh lean frontier/Replay.lean
echo "CSLib, CSLib Frontier and DFVS Word-RAM proofs passed kernel replay"
