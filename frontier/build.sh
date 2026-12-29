#!/bin/sh
# Run after 'lake build'. Compile the Word-RAM modules in dependency order.
set -eu
cd "$(dirname "$0")/.."
exec ./frontier/env.sh sh -ec '
  while read -r module; do
    lean -R frontier -o ".lake/dfvs-frontier/$module.olean" "frontier/$module.lean"
  done < frontier/modules.txt
'
