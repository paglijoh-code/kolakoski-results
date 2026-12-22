# block-discrepancy

Statement and proof: `NOTE.md`.

`./check.sh` (a few seconds, Python 3 standard library only) verifies in exact rational arithmetic:
* the §4 dual certificate (feasibility for every index, value 87.910275563 ppm < 87.92 ppm), Σ(2/(3−4b))^j < 3 and q¹⁴ > c;
* the §5 sign-branching certificate `code/variation.json`: every multiplier and branch of all 63 leaves (`code/verify_variation.py`), bound 84.807700622 ppm < 84.81 ppm;
* the complement identity behind the penultimate flip on all words of length ≤ 13;
* the two-orientation facts on 4000 literal towers over factors of K.

The only large computation behind this result is the 50 ppm certificate of [`../density-bound`](../density-bound/README.md). `check.sh` here does not rerun that certificate.
