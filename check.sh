#!/bin/sh
set -eu
cd "$(dirname "$0")"
./runlean lake env lean --version
./runlean lake build
./runlean Tests.lean
echo "Regression proofs passed"
./runlean --run MachineTests.lean
./runlean --run IndexedTests.lean
./runlean --run RecTests.lean
python3 ProgramAudit.py
./runlean Audit.lean
LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}" ./runlean lake env leanchecker -v DFVS
echo "Lean kernel replay passed"
