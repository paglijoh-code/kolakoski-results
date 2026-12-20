#!/usr/bin/env bash
# Rerun the numerical remark (section 4 of NOTE.md) and compare with the stored output.
# Needs a C++17 compiler (g++). About one minute; about 0.5 GB of memory.
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
g++ -O3 -std=c++17 code/bench.cpp -o "$tmp/bench"
"$tmp/bench" 2> "$tmp/bench.out"
diff expected/bench.expected "$tmp/bench.out"
echo "o8-dichotomy: all checks passed"
