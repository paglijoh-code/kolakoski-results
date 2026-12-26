#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
for name in ap92 direct92; do
    "${CXX:-c++}" -std=c++17 -O3 "code/$name.cpp" -o "$build/$name"
    "$build/$name" > "$build/$name.txt"
    diff -u "expected/$name.txt" "$build/$name.txt"
done
python3 -I - <<'PY'
sequence = bytearray([1, 2, 2])
index = 2
while len(sequence) < 2_600_171:
    sequence.extend([1 + index % 2] * sequence[index])
    index += 1

for start, step, terms in [(926_016, 9, 86), (2_597_578, 27, 97)]:
    letters = sequence[start - 1 : start - 1 + step * terms : step]
    assert len(letters) == terms and len(set(letters)) == 1
PY
echo "constant-progressions: both searches and both witnesses passed"
