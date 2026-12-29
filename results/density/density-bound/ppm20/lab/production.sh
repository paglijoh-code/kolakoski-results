#!/bin/bash
# Run from the top of the research bundle after compiling lab/bin/guard.
set -eu
set -o pipefail
mkdir -p evidence
export OMP_NUM_THREADS=4
for s in 1 -1; do
    date -u
    lab/bin/guard 29 29 25000 "$s" 5 6 4096 0 131072 1024 | tee "evidence/full${s}.log"
    date -u
done
