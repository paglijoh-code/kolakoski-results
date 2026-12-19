#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
for f in check_involution check_reversal check_transfer check_adic check_column_group; do
  python3 -I code/$f.py | diff expected/$f.expected -
  echo "ok   $f"
done
echo "smooth-hull: all checks passed"
