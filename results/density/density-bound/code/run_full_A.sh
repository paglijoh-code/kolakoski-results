#!/bin/bash
# Full certificate with program A (passage.cpp): d=28 levels, r=15 counted rows, 50 ppm, all 2^28 roots, both signs.
# Needs about 4.2 GB RAM and 4 cores; about 2 hours per sign. Restart-safe: a chunk log containing CERTIFIED or OPEN is skipped.
# Usage: run_full_A.sh [PPM=50] [NCHUNKS=4]   (logs in ./full-run-A/)
set -u
cd "$(dirname "$0")"; mkdir -p full-run-A
g++ -std=c++17 -O3 -march=native -fopenmp passage.cpp -o full-run-A/passage || exit 1
p=${1:-50}; n=${2:-4}; nb=32768; w=$((nb/n))   # 2^28 roots = 32768 blocks of 2^13
for s in 1 -1; do for ((c=0;c<n;c++)); do
  f=full-run-A/ppm${p}_s${s}_c${c}of${n}.log
  grep -qE 'CERTIFIED|OPEN' $f 2>/dev/null && continue
  BLO=$((c*w)) BHI=$((c*w+w)) OMP_NUM_THREADS=4 full-run-A/passage 28 15 $p 2048 28 $s > $f 2>&1
done; done
grep -h '^sign' full-run-A/ppm${p}_s*_c*of${n}.log
grep -hx 'OPEN' full-run-A/ppm${p}_s*_c*of${n}.log && echo FULL_RUN_OPEN || echo FULL_RUN_CERTIFIED
