#!/bin/sh
# Run after 'lake build'. Compile the Word-RAM modules in dependency order.
set -eu
cd "$(dirname "$0")/.."
exec ./frontier/env.sh sh -ec '
  for module in Frontier Stack Control Search Boot Trial Branch DFS Solve Guarantees Induce InitControl Keys Merge Store Ports; do
    lean -R frontier -o ".lake/dfvs-frontier/$module.olean" "frontier/$module.lean"
  done
'
