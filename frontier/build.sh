#!/bin/sh
# Run after 'lake build'. Keep the project and upstream .oleans separate from Lake.
set -eu
cd "$(dirname "$0")/.."
for module in Frontier Stack; do
  ./frontier/env.sh lean -o ".lake/dfvs-frontier/$module.olean" "frontier/$module.lean"
done
