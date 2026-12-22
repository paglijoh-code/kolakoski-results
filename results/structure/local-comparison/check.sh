#!/usr/bin/env bash
# About 20 seconds on one core, under 1 GB. Needs Python 3 (standard library) and g++.
set -euo pipefail
cd "$(dirname "$0")"
W=$(mktemp -d); trap 'rm -rf "$W"' EXIT
g++ -O2 -std=c++17 code/data.cpp -o "$W/data"
python3 -I code/words.py > "$W/words.out";               diff expected/words.expected "$W/words.out"
"$W/data" > "$W/data.out";                               diff expected/data.expected "$W/data.out"
python3 -I code/certificates.py > "$W/certificates.out"; diff expected/certificates.expected "$W/certificates.out"
python3 -I code/identities.py > "$W/identities.out";     diff expected/identities.expected "$W/identities.out"
echo "local-comparison: all checks passed"
