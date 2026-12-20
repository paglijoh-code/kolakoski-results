#!/usr/bin/env bash
# Rerun the finite checks of section 6 of NOTE.md and compare with the stored output.
# Standard-library Python 3 only. A few seconds.
set -euo pipefail
cd "$(dirname "$0")"
python3 -I code/control.py | diff expected/control.expected -
echo "self-reader-control: all checks passed"
