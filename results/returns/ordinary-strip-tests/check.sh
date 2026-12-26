#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
for name in pairs18 replay18; do
    python3 -I "code/$name.py" | diff -u expected/pairs18.jsonl -
done
echo "ordinary strip tests: both pair-separation programs passed"
