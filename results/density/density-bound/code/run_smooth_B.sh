#!/bin/bash
# Theorem C with program B (search.cpp, separately implemented): same parameters as run_smooth_A.sh.
# One core per chunk, 1.1 GB; about 17 core-hours in all.  Restart-safe.  Usage: run_smooth_B.sh   (logs in ./full-run-smooth-B/)
set -u
cd "$(dirname "$0")"; mkdir -p full-run-smooth-B
g++ -std=c++17 -O3 -march=native -fopenmp search.cpp -o full-run-smooth-B/search || exit 1
for ((c=0;c<32;c++)); do                      # 2^26 roots = 16384 batches of 2^12; 32 chunks of 512 batches
  f=full-run-smooth-B/c$c.log
  grep -qE 'EXHAUSTED|OPEN' $f 2>/dev/null && continue
  BLO=$((c*512)) BHI=$((c*512+512)) OMP_NUM_THREADS=${OMP_NUM_THREADS:-1} full-run-smooth-B/search run 26 1 100 2048 26 1 > $f 2>&1
done
n=$(grep -l '^EXHAUSTED' full-run-smooth-B/c*.log | wc -l); echo "chunks exhausted: $n of 32"
sed -nE 's/^sign=\+1 .* live=([0-9]+) longest=([0-9]+) maxB=([0-9]+) .*/\1 \2 \3/p' full-run-smooth-B/c*.log |
  awk '{L+=$1; if($2>l)l=$2; if($3>M)M=$3} END{printf "live=%.0f longest=%d maxB=%.0f\n",L,l,M}'
