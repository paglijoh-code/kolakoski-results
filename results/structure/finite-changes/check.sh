#!/bin/sh
# Rerun the computations and compare with the expected outputs.
set -e
cd "$(dirname "$0")/code"
fail=0
run() {
  name=$1; shift
  python3 -I -B "$@" > /tmp/finite-changes-$name.out
  if cmp -s /tmp/finite-changes-$name.out ../expected/$name.out; then echo "OK  $name"; else echo "DIFF $name"; fail=1; fi
}
run surgery surgery.py
run collars collars.py
run brute brute.py 40 14
exit $fail
