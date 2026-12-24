#!/usr/bin/env bash
# Lemma 2(c), given Lemma 5 (check-ones.sh): from twelve ones and any further digits all 4096 strings of 12 digits are reached.
#   check-all.sh 1       force_ones.cpp, 28 steps, everything: about 3 hours, about 0.8 GiB of memory
#   check-all.sh 2       walk_all.cpp, 27 steps, everything, by another method: about 40 minutes, a few MB
#   check-all.sh quick   under a minute: 26 steps are too few (eight exceptions, both programs), and 64 of the 32768 words of the second run
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
g++ -O3 -std=c++17 code/force_ones.cpp -o "$tmp/force_ones"
g++ -O3 -std=c++17 code/walk_all.cpp -o "$tmp/walk_all"
case "${1:-}" in
  1) "$tmp/force_ones" 12 12 28 30 0 4096 | diff expected/all_force.expected - ;;
  2) "$tmp/walk_all" 27 0 32768 | diff expected/all_walk.expected - ;;
  quick) { "$tmp/force_ones" 12 12 26 28 2896 2904; "$tmp/walk_all" 26 1558 1559; "$tmp/walk_all" 27 0 64; } | diff expected/all_quick.expected - ;;
  *) echo "usage: check-all.sh 1|2|quick"; exit 2 ;;
esac
echo "parity-columns: Lemma 2(c), check $1 passed"
