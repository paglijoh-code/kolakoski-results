#!/usr/bin/env bash
# Tests of identities and inequalities on small cases, and the numbers of Section 6. Standard-library Python 3, a few seconds. No proof uses them.
set -euo pipefail
cd "$(dirname "$0")"
python3 -I -B code/entropy.py | diff expected/entropy.expected -
python3 -I -B code/formula.py | diff expected/formula.expected -
echo "colour-entropy: all checks passed"
