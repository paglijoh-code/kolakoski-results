#!/usr/bin/env bash
# Finite checks against expected/. Needs python3 (standard library) and g++. A few seconds. Deeper values: long.sh.
set -euo pipefail
cd "$(dirname "$0")"
B=$(mktemp -d); trap 'rm -rf "$B"' EXIT
fail=0
same() { if diff -u "expected/$1.out" "$B/$1.out"; then echo "ok  $1"; else echo "FAIL $1"; fail=1; fi; }
g++ -O2 -std=c++17 code/delta.cpp -o "$B/delta"
nice -n 10 "$B/delta" 20 > "$B/delta.out"; same delta
nice -n 10 python3 -I -B code/words.py > "$B/words.out"; same words
exit $fail
