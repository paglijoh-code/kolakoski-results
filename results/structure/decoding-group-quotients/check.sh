#!/usr/bin/env bash
# Needs GAP (on PATH as `gap`).  About 10 seconds.
set -euo pipefail
cd "$(dirname "$0")/code"
for f in coset identity depth; do
  gap -q -b "$f.g" < /dev/null | diff "../expected/$f.expected" -
done
echo "decoding-group-quotients: all checks passed"
