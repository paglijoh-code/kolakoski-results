#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
for test in pure replay; do
    python3 -I -B "code/$test.py" | diff -u "expected/$test.out" -
done
