#!/usr/bin/env bash
# The remaining data of section 7 (about 3 minutes, one core, 2 GB). No proof uses them.
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
g++ -O2 -o "$tmp/gaps" code/gaps.cpp
{ for n in 21 22 23; do "$tmp/gaps" kappa "$n"; done
  "$tmp/gaps" delta 16 16; "$tmp/gaps" delta 18 18; } > "$tmp/gaps.out"
python3 -I code/compare.py expected/gaps_long.expected "$tmp/gaps.out"
echo "average-gap: long run passed"
