#!/bin/bash
# Full certificate with program B (search.cpp, independent implementation): same parameters as run_full_A.sh.
# Needs about 4.2 GB RAM and 4 cores; about 2 hours per sign. Restart-safe.
# Usage: run_full_B.sh [PPM=50] [NCHUNKS=4]   (logs in ./full-run-B/)
set -u
cd "$(dirname "$0")"; mkdir -p full-run-B
g++ -std=c++17 -O3 -march=native -fopenmp search.cpp -o full-run-B/search || exit 1
p=${1:-50}; n=${2:-4}; nb=65536; w=$((nb/n))   # 2^28 roots = 65536 batches of 2^12
for s in 1 -1; do for ((c=0;c<n;c++)); do
  f=full-run-B/ppm${p}_s${s}_c${c}of${n}.log
  grep -qE 'EXHAUSTED|OPEN' $f 2>/dev/null && continue
  BLO=$((c*w)) BHI=$((c*w+w)) OMP_NUM_THREADS=4 full-run-B/search run 28 15 $p 2048 28 $s 14 > $f 2>&1
done; done
grep -h '^sign' full-run-B/ppm${p}_s*_c*of${n}.log | sed -E 's/\(root.*unresolved/unresolved/'
grep -h 'OPEN$' full-run-B/ppm${p}_s*_c*of${n}.log && echo FULL_RUN_OPEN || echo FULL_RUN_EXHAUSTED
