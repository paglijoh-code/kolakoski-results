#!/usr/bin/env bash
# Tests of identities on small cases, and the numbers of Section 6. Standard-library Python 3, a few seconds. No proof uses them.
set -euo pipefail
cd "$(dirname "$0")"
python3 -I -B code/entropy.py | diff expected/entropy.expected -
echo "colour-entropy: all checks passed"
