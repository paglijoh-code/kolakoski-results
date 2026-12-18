#!/usr/bin/env bash
# Rebuilds and reruns the finite certificates and diffs against expected/.
# Fast subset (about 4 min, < 1 GB). Full commands are in README.md.
set -euo pipefail
cd "$(dirname "$0")"
here=$PWD
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
for s in ratio94 spine94 force94 both94 mass95 gap95 relaxed95 verify95 ring95 spine95; do
  g++ -O2 -std=c++17 code/$s.cpp -o $tmp/$s
done
# Section 2 (ratios on all types to height 24; K to height 44)
$tmp/ratio94 24 > $tmp/r.log; diff expected/ratio94.log $tmp/r.log
$tmp/spine94 44 > $tmp/s.log; diff expected/spine94.log $tmp/s.log
python3 -I code/audit94.py $tmp/r.log $tmp/s.log --full
# Theorem 5 finite ingredient (two independent programs)
for p in force94 both94; do $tmp/$p 14 300 32 > $tmp/$p.log; diff expected/force94.log $tmp/$p.log; done
# Exponential alternative table and checks of the stored K logs
$tmp/mass95 > $tmp/mass.log; diff expected/mass95.log $tmp/mass.log
(cd expected && python3 -I "$here/code/audit95.py")
# Theorem 4 certificate rows
for k in 16 17 18 19 20; do
  n=$(tail -1 expected/gap$k.log | cut -d' ' -f1)
  $tmp/gap95 $k $n $((1400+100*k)) > $tmp/gap.log; diff expected/gap$k.log $tmp/gap.log
done
# Theorem 3 certificate, three implementations
$tmp/relaxed95 20 107 3500 > $tmp/p.log; diff expected/relaxed95.log $tmp/p.log
$tmp/verify95 2 20 107 3500 > $tmp/z.log; diff expected/verifyMixed.log $tmp/z.log
{ $tmp/verify95 1 20 107 3500; $tmp/verify95 0 16 247 3000; $tmp/verify95 0 18 468 3200; } > $tmp/c.log
diff expected/verify95.log $tmp/c.log
$tmp/verify95 0 20 1002 3400 > $tmp/g20.log; diff expected/verify20.log $tmp/g20.log
# K to height 44 with two programs
$tmp/ring95 44 13 > $tmp/ring.log; diff <(head -45 expected/ring95.log) $tmp/ring.log
$tmp/spine95 44 15 > $tmp/sp.log;  diff <(head -45 expected/ring95.log) $tmp/sp.log
echo "packing-ratio: all checks passed"
