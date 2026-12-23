#!/usr/bin/env bash
# Tests on small models, exact numbers. Standard-library Python 3, a few seconds. No proof uses them.
set -euo pipefail
cd "$(dirname "$0")"
python3 -I -B code/masses.py | diff expected/masses.expected -
python3 -I -B code/example.py | diff expected/example.expected -
python3 -I -B code/programme.py | diff expected/programme.expected -
echo "balanced-hull: all checks passed"
