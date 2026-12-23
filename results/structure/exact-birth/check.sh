#!/usr/bin/env bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"
nice -n 10 python3 -I -B code/certificate.py | diff expected/certificate.expected -
nice -n 10 python3 -I -B code/identities.py | diff expected/identities.expected -
build=$(mktemp -d)
trap 'rm -r "$build"' EXIT
nice -n 10 "${CXX:-c++}" -O2 -std=c++17 -o "$build/width" code/width.cpp
{ for n in 5 6 7 8 9 10 11 12 13; do nice -n 10 "$build/width" A $n; done
  for a in "8 12" "9 13" "12 14"; do nice -n 10 "$build/width" B $a; done; } | diff expected/width.expected -
echo "exact-birth: all checks passed"
