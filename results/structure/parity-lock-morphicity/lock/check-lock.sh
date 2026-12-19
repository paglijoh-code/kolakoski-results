#!/usr/bin/env bash
# Theorem C and the column counts (§6): two independent implementations. About 15 minutes on one core, peak about 2.5 GB.
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
for p in witness cross columns check_witness verify_inventory; do
  g++ -O2 -std=c++17 "$p.cpp" -o "$tmp/$p"
  "$tmp/$p" | diff "$p.expected" -
  echo "$p: OK"
done
echo "parity-lock-morphicity lock bound: all checks passed"
