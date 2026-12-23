#!/usr/bin/env bash
# ./check.sh                default, about 6 minutes, 2 threads, up to 2.3 GB: all proofs' computations except the long scans; of
#                           the scan of Section 4.3 only the first 2.9e9 of 1.35e12 cuts, and its evaluation.
# ./check.sh --scan34 [DIR] the whole scan with the second program: 3.6 hours on 2 cores, 2.3 GB; a stopped run continues in DIR.
# ./check.sh --scan35 [DIR] the first program on the part that the bounds of Theorem 4' need, 1.19e11 cuts: about 45 minutes on 4 cores, 5 GB.
# ./check.sh --cross        the second program for Theorem 4 (about 8e9 letters), 4 threads.
# The long times are for a 2.1 GHz server processor with AVX-512; without it the scans are slower.  x86-64, g++, Python 3.
set -euo pipefail
cd "$(dirname "$0")"
here=$PWD
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
case "${1:-}" in
--scan34)
  dir=${2:-scan34-run}; mkdir -p "$dir"
  g++ -O3 -march=native -fopenmp -o $tmp/scan34 code/scan34.cpp
  $tmp/scan34 code/pieces.txt "$dir" 2
  python3 -I code/evaluate.py scan34 "$dir" 1352539905024 | diff expected/scan34_full.log -
  echo "prefix-returns: full scan with the second program passed"; exit;;
--scan35)
  dir=${2:-scan35-run}; mkdir -p "$dir"
  g++ -O3 -march=native -fopenmp -pthread -o $tmp/scan35 code/scan35.cpp
  (cd "$dir" && $tmp/scan35 118800000000 23 1 > scan35.out)
  python3 -I code/evaluate.py scan35 "$dir/scan35.out" 118741535290 | diff expected/scan35.log -
  echo "prefix-returns: scan with the first program passed"; exit;;
--cross)
  g++ -O3 -std=c++17 -fopenmp code/cross91.cpp -o $tmp/cross91
  OMP_NUM_THREADS=4 $tmp/cross91 | diff expected/cross91.log -
  echo "prefix-returns: cross91 passed"; exit;;
"") ;;
*) echo "unknown option $1"; exit 2;;
esac
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-2}
for s in anchor isolate return_bound; do g++ -O2 -std=c++17 -fopenmp code/$s.cpp -o $tmp/$s; done
python3 -I code/control91.py   | diff expected/control91.log -
python3 -I code/staircase.py   | diff expected/staircase.log -
$tmp/return_bound              | diff expected/return_bound.log -
$tmp/isolate 23 51             | diff expected/isolate.log -
(cd expected && python3 -I "$here/code/stats91.py" | diff stats91.log -)
$tmp/anchor 26 700000000       | diff expected/anchor.log -
(cd expected && python3 -I "$here/code/proof_checks.py" | diff proof_checks.log -)
echo "Sections 1-6 without 4.3: passed"
g++ -O2 -o $tmp/orbit code/orbit.cpp
$tmp/orbit                     | diff expected/orbit.log -
(cd expected && python3 -I "$here/code/scan_bounds.py" | diff scan_bounds.log -)
g++ -O3 -march=native -fopenmp -o $tmp/scan34 code/scan34.cpp
$tmp/scan34 test 100000000 2>/dev/null | diff expected/scan34_test.log -
head -n 2 code/pieces.txt > $tmp/pieces; mkdir $tmp/run
$tmp/scan34 $tmp/pieces $tmp/run 2 > /dev/null 2>&1
python3 -I code/evaluate.py scan34 $tmp/run 2866959044 | diff expected/scan34_short.log -
echo "prefix-returns: all checks passed"
