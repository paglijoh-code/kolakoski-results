#!/usr/bin/env bash
# Quick mode checks the known 26-step miss. Full mode also checks the 13-bit target.
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
g++ -O3 -std=c++17 code/force_ones.cpp -o "$tmp/force"
g++ -O3 -std=c++17 code/forward_sweep.cpp -o "$tmp/sweep"
{
  "$tmp/force" 12 12 26 28 2896 2897
  "$tmp/sweep" 12 26 12 2896
} | diff -u expected/cut3-control.expected -
if [[ ${1:-} == --full ]]; then
  {
    "$tmp/force" 13 12 30 31 7578 7579
    "$tmp/sweep" 12 30 13 7578
  } | diff -u expected/cut3.expected -
  echo "Cut 3 control and full transfers passed"
else
  echo "Cut 3 control passed"
fi
