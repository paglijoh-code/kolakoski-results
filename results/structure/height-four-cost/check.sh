#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
"${CXX:-c++}" -std=c++17 -O3 code/runs22.cpp -o "$build/runs22"
for length in 1 2; do
    "$build/runs22" "$length"
done > "$build/output"
diff -u expected/runs22.out "$build/output"
cat "$build/output"
