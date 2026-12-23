#!/usr/bin/env bash
# Lemma 5: from every string of 85 digits, 73 steps can reach twelve ones.  Under a minute, up to 1.5 GiB of memory.
# (The first 22 steps, to nine ones, are part of check-width.sh.)
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
g++ -O3 -std=c++17 code/force_ones.cpp -o "$tmp/force_ones"
{ "$tmp/force_ones" 11 9 27 28 2047 2048; "$tmp/force_ones" 12 11 27 29 4095 4096; } | diff expected/ones.expected -
echo "parity-columns: Lemma 5 checked"
