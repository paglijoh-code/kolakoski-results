#!/usr/bin/env bash
# Reruns the checks and compares them with expected/.  Needs Python 3 (standard library) and a C++ compiler.
# Less than three minutes, less than 1 GB.  The programs do not use the network and write only to a temporary folder.
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
# 1. a_t < 0.67285 for t >= 2: exact check of the certificate
nice -n 10 python3 -I -B code/pairs.py code/certificate.txt > "$tmp/pairs"
diff expected/pairs.expected "$tmp/pairs"
# 2. the weight T(n) in the proof of Proposition 4
nice -n 10 python3 -I -B code/weight.py > "$tmp/weight"
diff expected/weight.expected "$tmp/weight"
# 3. window means and collision sums at N = 2^24 (numerical evidence; no proof uses them)
"${CXX:-c++}" -std=c++17 -O2 -o "$tmp/numbers" code/numbers.cpp
nice -n 10 "$tmp/numbers" windows 16777216 20 > "$tmp/windows"
diff expected/windows.expected "$tmp/windows"
nice -n 10 "$tmp/numbers" collisions 16777216 20 > "$tmp/collisions"
diff expected/collisions.expected "$tmp/collisions"
echo "two-decays: all checks passed"
