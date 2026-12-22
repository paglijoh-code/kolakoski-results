#!/bin/sh
# Rerun the computations and compare with the expected outputs.
# Standard-library Python 3, about half a minute.
# check-long.sh runs three slower controls.
cd "$(dirname "$0")/code" || exit 1
out=$(mktemp -d) || exit 1
trap 'rm -rf "$out"' EXIT
fail=0
run() {
  name=$1; shift
  if python3 -I -B "$@" > "$out/$name.out" && cmp -s "$out/$name.out" "../expected/$name.out"
  then echo "OK   $name"; else echo "DIFF $name"; fail=1; fi
}
run surgery surgery.py
run collars collars.py
run brute brute.py 40 14
run repeats repeats.py
run repeats_direct repeats_direct.py
run windows windows.py
run core_checks core_checks.py
run controls controls.py
exit $fail
