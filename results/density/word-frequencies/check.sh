#!/usr/bin/env bash
# Reruns the reduced certificates (20 levels), the literal comparisons and the audit, and compares with expected/.
# Needs g++ and Python 3 (standard library only).  About two minutes, one core, below 0.5 GB.
set -euo pipefail
cd "$(dirname "$0")"
W=$(mktemp -d); trap 'rm -rf "$W"' EXIT
g++ -std=c++17 -O3 code/passage.cpp -o "$W/passage"
py() { nice -n 10 python3 -B "$@"; }
{
  echo "letter bound, totals published in density-bound (d = 20, 10 rows, 900 ppm; d = 24, 12 rows, 400 ppm)"
  for s in 1 -1; do nice -n 10 "$W/passage" search 20 10 900 $s 2048 1 -1 1 -2 2; done
  for s in 1 -1; do nice -n 10 "$W/passage" search 24 12 400 $s 2048 1 -1 1 -2 2; done
  py code/literal.py "$W/passage" expected/cert_d20.txt
  py code/certificates.py "$W/passage" expected/cert_d20.txt
  for d in 20 24; do
    cp expected/cert_d$d.txt "$W"
    py code/table.py expected/cert_d$d.txt > "$W/table_d$d.txt"
    py code/table.py expected/cert_d$d.txt --classes > "$W/classes_d$d.txt"
    py code/table.py expected/cert_d$d.txt --parity > "$W/parity_d$d.txt"
    for t in table classes parity; do diff "expected/${t}_d$d.txt" "$W/${t}_d$d.txt"; done
  done
  nice -n 10 python3 -I -B code/audit.py "$W" 20 24
} | tee "$W/check.out"
diff expected/check.expected "$W/check.out"
echo "word-frequencies: all checks passed"
