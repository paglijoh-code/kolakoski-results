#!/usr/bin/env bash
# Lemma 2(b), the number 2873, by two programs: about 7 minutes, about 1 GiB of memory.
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
for name in width_walk width_tables; do
  g++ -O3 -std=c++17 "code/$name.cpp" -o "$tmp/$name"
  "$tmp/$name" | diff "expected/$name.expected" -
  echo "parity-columns: $name passed"
done
