#!/usr/bin/env bash
# Populate a fresh base worktree using the base revision's SHA-256 pins.
set -euo pipefail
base=${1:?base directory}
cache="$base/.lake/coverage/compilers"
mkdir -p "$base/.lake/coverage"
ln -sT "$(realpath .lake/solidity-import)" "$cache"
trap 'unlink "$cache"' EXIT
python3 "$base/scripts/setup_solc_import.py" --all
