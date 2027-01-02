#!/usr/bin/env bash
# SPDX-License-Identifier: 0BSD
# From the repository root, after `lake build EnergyLib.Planning.SliceBound`:
#   lake env bash tests/check-slice-bound.sh [controls|fresh-replay]
# Without an argument both parts run.
set -euo pipefail
part=${1:-all}
case $part in all|controls|fresh-replay) ;; *) echo "unknown part: $part"; exit 2;; esac
src=EnergyLib/Planning/SliceBound.lean
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
echo "HEAD=$(git rev-parse HEAD) SOURCE=$(git hash-object $src)"

if [ "$part" != fresh-replay ]; then
  cp $src "$out/Same.lean"
  lean -DautoImplicit=false -DwarningAsError=true "$out/Same.lean"
fi
