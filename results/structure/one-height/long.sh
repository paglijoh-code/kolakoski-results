#!/usr/bin/env bash
# delta_m for all m <= 25: the last five rows of the table in NOTE.md, section 6. About 5 seconds and 1 GB of memory.
set -euo pipefail
cd "$(dirname "$0")"
B=$(mktemp -d); trap 'rm -rf "$B"' EXIT
g++ -O2 -std=c++17 code/delta.cpp -o "$B/delta"
nice -n 10 "$B/delta" 25 > "$B/long.out"
diff -u expected/long.out "$B/long.out" && echo "ok  long"
