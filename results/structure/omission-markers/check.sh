#!/usr/bin/env bash
# Rerun the rank computation of section 6 of NOTE.md and compare with the stored output.
# Needs a C++17 compiler (g++). About ten seconds.
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
g++ -O3 -std=c++17 code/rank.cpp -o "$tmp/rank"
"$tmp/rank" | diff expected/rank.expected -
echo "omission-markers: all checks passed"
