#!/usr/bin/env bash
# Rerun the computations of NOTE.md and compare with the stored outputs.
# Standard-library Python 3 only. About thirty seconds.
#   prove_parity.py          the graph identities (14) behind Theorem 3 (a proof step; Section 7)
#   single_double_verify.py  the certificate checker of Section 2.3, on an example certificate
#   avoidance_scan.py        the avoidance pullbacks of Appendix B (not a proof step of any theorem)
set -euo pipefail
cd "$(dirname "$0")"
echo "8f38f92248321963bb8acad0e8693160f809dea9cc2ea4de718970cbe43222a6  code/prove_parity.py" | sha256sum -c -
echo "1d28ce1a5685638b861c6e89650c149458a8f356d98626ffa9075768b96508d1  code/single_double_verify.py" | sha256sum -c -
python3 -I code/prove_parity.py | diff expected/prove_parity.expected -
python3 -I code/single_double_verify.py < code/example_certificate_M2_H16.json | diff expected/single_double_verify.expected -
python3 -I code/avoidance_scan.py 26 8 | diff expected/avoidance_scan.expected -
echo "dekking-zero-one: all checks passed"
