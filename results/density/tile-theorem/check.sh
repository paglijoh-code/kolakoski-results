#!/bin/bash
# Reduced rerun of the tile computations (about 1.5 minutes, under 300 MB):
#  * code/brute.py: exact brute force, depth <= 14, identity (I), recursion and monotonicity;
#  * tiles.c with a 2^24 table plus three extension levels: C_n for n <= 27;
#  * delta2.c likewise: F_j for j <= 27.
# The full computation (depth <= 33 for C_n, <= 30 for F_j; tables of 4 GB) is described in README.md.
set -euo pipefail
cd "$(dirname "$0")"
W=$(mktemp -d); trap 'rm -rf "$W"' EXIT
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-2}
python3 -I code/brute.py | diff -u expected/brute.log - && echo "PASS brute force depth <= 14"
gcc -O2 -fopenmp code/tiles.c  -o "$W/tiles"  -lm
gcc -O2 -fopenmp code/delta2.c -o "$W/delta2" -lm
nice -n 10 "$W/tiles" 24 3 1 | awk '!/^#/ {print $1,$2,$3}' | diff -u expected/tiles_k24_m3.txt - && echo "PASS C_n for n <= 27 (n, max length, C_n)"
nice -n 10 "$W/delta2" 24 3   | awk '!/^#/ {print $1,$2,$3,$4}' | diff -u expected/delta2_k24_m3.txt - && echo "PASS F_j for j <= 27 (j, max delta, min delta, F_j/1.5^j)"
echo "ALL CHECKS PASSED"
