#!/bin/bash
# Exact-rational and literal-tower checks for the block-discrepancy note (a few seconds, standard library only).
set -euo pipefail
cd "$(dirname "$0")"
python3 -I code/checks.py | diff -u expected/checks.log - && echo "PASS: section 4 dual certificate, complement identity, literal towers"
python3 -I code/verify_variation.py | diff -u expected/variation.log - && echo "PASS: section 5 sign-branching certificates (50 leaves, < 82.09 ppm; without the second search 63 leaves, < 84.81 ppm)"
