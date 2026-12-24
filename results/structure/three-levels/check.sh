#!/bin/bash
# Reruns all programs of the note and compares with expected/. About 5 seconds, one core, under 500 MB.
set -euo pipefail
cd "$(dirname "$0")"
W=$(mktemp -d); trap 'rm -rf "$W"' EXIT
python3 -I code/words.py | diff -u expected/words.txt - && echo "PASS Theorem 1(b), first program"
python3 -I code/factors.py | diff -u expected/factors.txt - && echo "PASS Theorem 1(b), second program"
{ python3 -I code/words.py 1 20 8; python3 -I code/words.py 2 30 8; } | diff -u expected/words18.txt - && echo "PASS Proposition 5 (letters 1 and 8)"
python3 -I code/onethree.py | diff -u expected/onethree.txt - && echo "PASS example, Lemma 3 and Proposition 4"
gcc -O2 -o "$W/data" code/data.c
{ for N in 100000 1000000 10000000; do "$W/data" 1 2 $N 4; done; "$W/data" 1 8 10000000 3; } | diff -u expected/data.txt - && echo "PASS data for K and for letters 1 and 8"
echo "ALL CHECKS PASSED"
