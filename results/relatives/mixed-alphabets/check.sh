#!/usr/bin/env bash
# Reruns the checks and compares them with expected/. Python 3 (standard library) and a C compiler. About 10 seconds, 200 MB of memory.
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
cc -O2 -std=c99 code/force.c -o "$tmp/force"
{ nice -n 10 "$tmp/force" 3 9 2 510; nice -n 10 "$tmp/force" 4 12 2 4094
  for b in 2 4 6 8; do nice -n 10 "$tmp/force" 3 7 $b $b v; done
  nice -n 10 "$tmp/force" 13 24 6 6 v; } | diff expected/force.expected -
nice -n 10 python3 -I -B code/check.py | diff expected/check.expected -
echo "mixed-alphabets: all checks passed"
