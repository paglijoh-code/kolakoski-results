#!/bin/sh
# Slower controls for Sections 7 and 8; no proof rests on them.
# Standard-library Python 3, a little over a minute in all.  The main check is check.sh.
cd "$(dirname "$0")/code" || exit 1
out=$(mktemp -d) || exit 1
trap 'rm -rf "$out"' EXIT
fail=0
run() {
  name=$1; shift
  if python3 -I -B "$@" > "$out/$name.out" && cmp -s "$out/$name.out" "../expected/$name.out"
  then echo "OK   $name"; else echo "DIFF $name"; fail=1; fi
}
run two_core two_core.py
run buffer buffer.py
run independent independent.py
exit $fail
