#!/bin/sh
# Rerun the computations and compare with the expected outputs.
set -e
cd "$(dirname "$0")/code"
fail=0
run() {
  name=$1; shift
  python3 -I -B "$@" > /tmp/marked-repetitions-$name.out
  if cmp -s /tmp/marked-repetitions-$name.out ../expected/$name.out; then echo "OK  $name"; else echo "DIFF $name"; fail=1; fi
}
run ten ten.py
run sixteen sixteen.py 30
run squares squares.py 50
run kcheck kcheck.py
exit $fail
