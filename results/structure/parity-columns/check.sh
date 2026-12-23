#!/usr/bin/env bash
# Fast checks (about 10 seconds).  Lemma 2(b) is checked by check-width.sh, Lemma 5 by check-ones.sh.
set -euo pipefail
cd "$(dirname "$0")"
python3 -I code/check.py | diff expected/check.expected -
echo "parity-columns: fast checks passed"
