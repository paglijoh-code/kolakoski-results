#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
python3 -I code/check.py | diff expected/check.expected -
g++ -O2 -std=c++17 code/trace.cpp -o $tmp/trace
$tmp/trace | diff expected/trace.expected -
echo "parity-lock-morphicity: all checks passed"
