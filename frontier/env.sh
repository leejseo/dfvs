#!/bin/sh
# Run in the project's Lake environment and add the separately checked modules.
set -eu
cd "$(dirname "$0")/.."
exec ./runlean lake env python3 frontier/prepare.py "$@"
