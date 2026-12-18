#!/bin/sh
# Rerun the computation and compare with the expected output.
set -e
cd "$(dirname "$0")"
python3 -I code/verifyreverse.py > /tmp/reversal-obstruction.out
if cmp -s /tmp/reversal-obstruction.out expected/verifyreverse.out; then echo "OK  verifyreverse"; else echo "DIFF verifyreverse"; exit 1; fi
