#!/usr/bin/env bash
# About one minute on two cores, under 2 GB. Needs Python 3 (standard library) and g++. Slower second checks: long.sh.
set -euo pipefail
cd "$(dirname "$0")"
W=$(mktemp -d); trap 'rm -rf "$W"' EXIT
export PYTHONDONTWRITEBYTECODE=1
same() { diff "expected/$1.expected" "$W/$1.out"; }
# first core: line (B) of the table in the calculus of sections.py
( python3 -I -B code/sections.py B > "$W/sections-B.out"; same sections-B ) & job=$!
# second core: everything else
bad=0
( set -e
  g++ -O2 -std=c++17 code/data.cpp -o "$W/data"
  g++ -O2 -std=c++17 code/cancellation.cpp -o "$W/cancellation"
  python3 -I -B code/words.py > "$W/words.out";                                 same words
  "$W/data" > "$W/data.out";                                                    same data
  "$W/cancellation" > "$W/cancellation.out";                                    same cancellation
  python3 -I -B code/cancellation.py > "$W/cancellation-words.out";             same cancellation-words
  python3 -I -B code/identities.py > "$W/identities.out";                       same identities
  python3 -I -B code/certificates.py > "$W/certificates.out";                   same certificates
  python3 -I -B code/certificates.py S1_22 S1_21 > "$W/certificates-new.out";   same certificates-new
  python3 -I -B code/sections.py table S1_22 S1_21 S1_1 > "$W/sections.out";    same sections
) & rest=$!
wait "$job" || bad=1
wait "$rest" || bad=1
[ "$bad" = 0 ] || { echo "local-comparison: a check FAILED"; exit 1; }
echo "local-comparison: all checks passed"
