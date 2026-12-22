#!/usr/bin/env bash
# Reruns the computations of NOTE.md and diffs against expected/.
#   ./check.sh          fast checks (about 1 minute in all, < 1 GB)
#   ./check.sh --full   also the width-27 certificate of Theorem 4.1 (about 5 minutes on 4 cores, about 2 GB)
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
g++ -O3 -march=native -fopenmp -std=c++17 code/psi.cpp -o "$tmp/psi"
g++ -O2 -std=c++17 code/surv.cpp -o "$tmp/surv"
g++ -O2 -std=c++17 code/hyb.cpp -o "$tmp/hyb"
run() { local name=$1; shift; "$@" > "$tmp/$name.out"; diff "expected/$name.expected" "$tmp/$name.out"; echo "ok  $name"; }

UF=$(python3 -I code/vf_digits.py 45)
run vf_digits   python3 -I code/vf_digits.py 45                              # Section 2: digits of u_f, two ways
run defs        python3 -I code/defs.py "$UF"                                # Section 1-2: conventions, Phi(v_f) = v_f
run cover       python3 -I code/cover.py                                     # Theorem 2.1: the cylinders partition
run cert        python3 -I code/cert_check.py code/cert.txt $(python3 -I -c "print(*['1'*(k-1)+'2' for k in range(4,19)])")
run cert-rest   python3 -I code/cert_check.py code/cert-rest.txt 2 122 1212 1122 111111111111111111
for w in 16 18; do                                                          # Section 3: psi at small width, two programs
  run psi$w     "$tmp/psi" small $w "$tmp/t$w.bin"
  run jacobi$w  python3 -I code/psi_jacobi.py $w "$tmp/t$w.bin"
done
run records     python3 -I code/records.py                                   # Proposition 6.5: L_45 = 41884043
hybrun() { "$tmp/hyb" 20 "112$(python3 -I code/vf_digits.py 42)" 40; "$tmp/hyb" 20 "$UF" 27 40
  "$tmp/hyb" 20 1121111211111111122212111122211222222212221111 44
  "$tmp/hyb" 20 11211112111111111222121111222112111222211111211 45; }
run hyb         hybrun                                                       # Cor. 2.4 remark, Prop. 6.5: exact l_h
run surv24      "$tmp/surv" 24 8                                             # Remark 6.6: depth-24 contact sets
if [[ "${1:-}" == "--full" ]]; then
  run psi27     "$tmp/psi" cert "$UF"                                        # Theorem 4.1
fi
echo "contact-set: all checks passed"
