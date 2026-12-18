#!/usr/bin/env bash
# Full check, about 2 minutes, Python 3 (NumPy) and a C compiler.  Writes only to a temporary directory.
set -e
cd "$(dirname "$0")"
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
gcc -O2 -o "$T/rgen" code/rgen.c -lm
gcc -O2 -o "$T/beatty" code/beatty.c -lm
gcc -O2 -o "$T/tg" code/tg.c
# 1. enumeration of the class of rules; the aperiodic rules with property PCO-1; counts
"$T/rgen" 300000 64 > "$T/rgen.out"
{ echo "rules $(wc -l < "$T/rgen.out") invalid $(grep -c ' invalid$' "$T/rgen.out") periodic $(grep -c ' per=' "$T/rgen.out") aperiodic $(grep -c ' aper ' "$T/rgen.out")"
  echo "aperiodic with PCO-1: $(grep -c ' aper .*PCO1:' "$T/rgen.out")"; } | diff - expected/class_counts.txt
grep ' aper .*PCO1:' "$T/rgen.out" | diff - data/sturm42_rules.txt
# 2. Theorem S: exact Beatty form of the fixed point for the 42 open rules, 10^6 letters
python3 -I code/params.py data/sturm42_rules.txt 2>/dev/null > "$T/p42.txt"
"$T/beatty" 1000000 < "$T/p42.txt" | diff - expected/beatty42_1e6.txt
# 3. Theorem W: exact boundary-graph certificates for the 126 PC rules
python3 -I code/wcert.py -f data/pc_3a.txt | diff - expected/cert_3a.txt
python3 -I code/wcert.py R=6 -f data/pc_3b.txt | diff - expected/cert_3b.txt
# 4. number of distinct sequences (tail classes, up to shift and complement)
export TG="$T/tg" TCLS_ALL=1
python3 -I code/tcls.py data/sturm42_rules_words.txt 300000 100000 24 "$T/s42" | diff - expected/tailclasses_42.txt
python3 -I code/tcls.py data/pc126_rules_words.txt 300000 100000 24 "$T/p126" | diff - expected/tailclasses_126.txt
echo "sibling-sequences: all checks pass"
