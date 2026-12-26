#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
"${CXX:-c++}" -O3 -std=c++17 code/neighbour_ratios.cpp -o "$build/neighbour_ratios"
height=20
if [[ ${1:-} == --full ]]; then height=30; fi
"$build/neighbour_ratios" "$height" > "$build/ratios${height}.txt"
diff -u expected/ratios${height}.txt "$build/ratios${height}.txt"
echo "extreme-neighbours: pair ratios through height $height passed"
