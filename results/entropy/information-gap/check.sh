#!/usr/bin/env bash
set -e
cd "$(dirname "$0")/code"
for t in "digits_check.py 8:digits_check" "toy_back.py 16:toy_back" "toy_slope.py 18:toy_slope"; do
  cmd=${t%%:*}; name=${t##*:}
  python3 -I $cmd | diff - ../expected/$name.txt
done
echo "information-gap: all checks pass"
