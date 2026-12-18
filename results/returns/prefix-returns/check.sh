#!/usr/bin/env bash
# Fast subset (about 4 min, < 1 GB): reruns every computation except the second
# independent scan cross91 (about 8e9 letters), whose stored output is checked for consistency only.
# Full command for cross91 is in README.md.
set -euo pipefail
cd "$(dirname "$0")"
here=$PWD
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-2}
for s in anchor isolate return_bound; do g++ -O2 -std=c++17 -fopenmp code/$s.cpp -o $tmp/$s; done
python3 -I code/control91.py   | diff expected/control91.log -
python3 -I code/staircase.py   | diff expected/staircase.log -
$tmp/return_bound              | diff expected/return_bound.log -
$tmp/isolate 23 51             | diff expected/isolate.log -
(cd expected && python3 -I "$here/code/stats91.py" | diff stats91.log -)
$tmp/anchor 26 700000000       | diff expected/anchor.log -
(cd expected && python3 -I "$here/code/proof_checks.py" | diff proof_checks.log -)
echo "prefix-returns: all checks passed"
