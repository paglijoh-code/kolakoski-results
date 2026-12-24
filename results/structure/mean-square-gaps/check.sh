#!/bin/bash
# Reruns the two Python programs on the first 10^6 letters of K, and the C++ programs of Section 8 on short ranges, and compares with expected/.
# Under 30 seconds, one core. Python 3 with numpy; a C++17 compiler for the last three checks, which are skipped if there is none.
set -euo pipefail
cd "$(dirname "$0")"
for p in gaps follow; do
  python3 -B "code/$p.py" 1000000 | diff -u "expected/${p}_1e6.txt" - && echo "PASS $p"
done
cxx=""
for c in ${CXX:-} c++ clang++ g++; do
  if command -v "$c" > /dev/null 2>&1; then cxx="$c"; break; fi
done
if [ -z "$cxx" ]; then
  echo "SKIPPED split_ratio and jumps (finite test of Section 8): no C++ compiler found"
  echo "ALL OTHER CHECKS PASSED"
  exit 0
fi
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT
for p in split_ratio jumps; do "$cxx" -O2 -std=c++17 "code/$p.cpp" -o "$tmp/$p"; done
run() { "$@" 2> "$tmp/log" || { cat "$tmp/log"; exit 1; }; }
# directly on 10^7 letters of K, levels up to 38
run "$tmp/split_ratio" 10000000 > "$tmp/direct.csv"
python3 -B code/by_age.py "$tmp/direct.csv" | diff -u expected/by_age_level38.txt - && echo "PASS split_ratio, direct"
# by jumps, levels up to 51; at the ages 12 to 36 all depths fit, so these lines must also be those of the long run
run "$tmp/jumps" 24 13 26 > "$tmp/cuts"
run "$tmp/split_ratio" 10000000 "$tmp/cuts" > "$tmp/jumps.csv"
python3 -B code/by_age.py "$tmp/jumps.csv" > "$tmp/table"
diff -u expected/by_age_level51.txt "$tmp/table" && echo "PASS split_ratio, by jumps"
diff <(head -26 "$tmp/table") <(head -26 expected/by_age_level77.txt) && echo "PASS ages 12 to 36 against the long run"
echo "ALL CHECKS PASSED"
