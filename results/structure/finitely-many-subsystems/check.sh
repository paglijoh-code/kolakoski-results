#!/usr/bin/env bash
# Tests of the lemmas on small cases, and the constants. Standard-library Python 3. Under a minute.
set -euo pipefail
cd "$(dirname "$0")"
python3 -I code/stays.py | diff expected/stays.expected -
python3 -I code/cycle.py | diff expected/cycle.expected -
echo "finitely-many-subsystems: all checks passed"
