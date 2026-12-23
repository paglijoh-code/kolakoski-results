#!/usr/bin/env bash
# Reruns the counts and compares them with expected/. Python 3 (standard library) and a C compiler, one core, about 20 seconds.
set -euo pipefail
cd "$(dirname "$0")"
tmp="$(mktemp -d)"
trap 'rm -r "$tmp"' EXIT
nice -n 10 python3 -I -B code/count.py | diff expected/count-py.expected -
"${CC:-cc}" -O2 -o "$tmp/count" code/count.c -lm
nice -n 10 "$tmp/count" 1 12 | diff expected/count-c.expected -
echo "even-stretches: all checks passed"
