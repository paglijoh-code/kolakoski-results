#!/usr/bin/env bash
# About 1.5 minutes with two cores and 1 GB of memory. Needs g++ (128-bit integers) and Python 3 (standard library).
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
g++ -O2 -o "$tmp/table" code/table.cpp
g++ -O2 -pthread -o "$tmp/words" code/words.cpp
g++ -O2 -o "$tmp/gaps" code/gaps.cpp
python3 -I code/certificate.py code/certificate.txt | diff expected/certificate.expected -
python3 -I code/closing.py | diff expected/closing.expected -
python3 -I code/small_cases.py code/certificate.txt | diff expected/small_cases.expected -
python3 -I code/divergent_sum.py | diff expected/divergent_sum.expected -
python3 -I code/prefix_law.py | diff expected/prefix_law.expected -
# the two exact checks of the table at depth 23, over all 2^24 keys
"$tmp/table" code/certificate.txt | diff expected/table.expected -
"$tmp/words" code/certificate.txt | diff expected/words.expected -
# data only (floating point, compared up to 0.00002)
{ for n in $(seq 1 20); do "$tmp/gaps" kappa "$n"; done
  for n in 5 6; do "$tmp/gaps" delta "$n" 3 5; done
  for n in 7 8; do "$tmp/gaps" delta "$n" 3 5 7; done
  "$tmp/gaps" delta 9 3 5 7 9; "$tmp/gaps" delta 14 14; } > "$tmp/gaps.out"
python3 -I code/compare.py expected/gaps.expected "$tmp/gaps.out"
echo "average-gap: all checks passed"
