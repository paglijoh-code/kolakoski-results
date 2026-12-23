#!/bin/bash
# Theorem C with program A (passage.cpp): d=26 levels, r=1 counted row, 100 ppm, all 2^26 roots, sign +1.
# One core per chunk, about 1.7 GB while the table is built (1.1 GB afterwards); about 8 core-hours in all.
# Restart-safe: a finished chunk is skipped.  Usage: run_smooth_A.sh   (logs in ./full-run-smooth-A/)
set -u
cd "$(dirname "$0")"; mkdir -p full-run-smooth-A
g++ -std=c++17 -O3 -march=native -fopenmp passage.cpp -o full-run-smooth-A/passage || exit 1
for ((c=0;c<16;c++)); do                      # 2^26 roots = 8192 blocks of 2^13; 16 chunks of 512 blocks
  f=full-run-smooth-A/c$c.log
  grep -qE 'CERTIFIED|OPEN' $f 2>/dev/null && continue
  BLO=$((c*512)) BHI=$((c*512+512)) OMP_NUM_THREADS=${OMP_NUM_THREADS:-1} full-run-smooth-A/passage 26 1 100 2048 26 1 > $f 2>&1
done
n=$(grep -lx CERTIFIED full-run-smooth-A/c*.log | wc -l); echo "chunks certified: $n of 16"
sed -nE 's/^sign=1 live=([0-9]+) longest=([0-9]+) max_excess=([0-9]+) .*/\1 \2 \3/p' full-run-smooth-A/c*.log |
  awk '{L+=$1; if($2>l)l=$2; if($3>M)M=$3} END{printf "live=%.0f longest=%d maxB=%.0f\n",L,l,M}'
