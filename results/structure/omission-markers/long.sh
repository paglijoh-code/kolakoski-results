#!/usr/bin/env bash
# Longer runs for section 7.5 (about 10 minutes, 0.5 GB of memory): the covering search for J = 7, and input (K26).
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
gcc -O3 code/cover.c -o "$tmp/cover"
"$tmp/cover" 7 10 | diff expected/cover7.expected -
gcc -O3 code/keys.c -o "$tmp/keys"
"$tmp/keys" 2400000000 | diff expected/keys.expected -
echo "omission-markers: long checks passed"
