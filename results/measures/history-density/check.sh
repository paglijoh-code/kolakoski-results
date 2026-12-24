#!/usr/bin/env bash
# Reruns the computations of Appendix F and compares them with expected/. Needs a C++ compiler and one core.
# Default: all tiles of the given heights, about 70 seconds. --long: also the random samples, about 2 minutes more.
# Less than 500 MB of memory. No proof in the note depends on these numbers.
set -euo pipefail
cd "$(dirname "$0")"
tmp="$(mktemp -d)"
trap 'rm -r "$tmp"' EXIT
for p in seam birth sample; do "${CXX:-c++}" -O2 -w -o "$tmp/$p" "code/$p.cpp"; done
run() { local name="$1"; shift; nice -n 10 "$@" | diff "expected/$name.expected" -; echo "$name: ok"; }
run seam-13 "$tmp/seam" 1 3 7 2
run seam-12-n6 "$tmp/seam" 1 2 13 6
run seam-12-n10 "$tmp/seam" 1 2 11 10
run letters-12 "$tmp/birth" 1 2 11 12
run letters-13 "$tmp/birth" 1 3 6 8
if [ "${1:-}" = "--long" ]; then
  run sample-h12 "$tmp/sample" 1 2 12 100000 32 16 3e4 2
  run sample-h16 "$tmp/sample" 1 2 16 40000 32 14 3e4 3
  run sample-h20 "$tmp/sample" 1 2 20 8000 32 12 1e5 4
fi
echo "history-density: all checks passed"
