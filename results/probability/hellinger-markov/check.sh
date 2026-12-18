#!/bin/sh
# Rerun the computation and compare with the expected output.
set -e
cd "$(dirname "$0")"
fail=0
for p in hellinger maximal; do python3 -I -B code/$p.py > /tmp/hellinger-markov-$p.out; if cmp -s /tmp/hellinger-markov-$p.out expected/$p.out; then echo "OK  $p"; else echo "DIFF $p"; fail=1; fi; done
exit $fail
