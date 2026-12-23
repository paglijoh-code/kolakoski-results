# block-discrepancy

Statement and proof: `NOTE.md`.

| bound for Theorem A | certificate | uses the second search of density-bound (its Theorem C) |
|---|---|---|
| 82.09 ppm (version 3) | `code/variation-100ppm.json`, 50 leaves | yes |
| 84.81 ppm (version 2) | `code/variation.json`, 63 leaves | no |
| 87.92 ppm (version 1, §4) | table in §4 | no |

`./check.sh` (a few seconds, Python 3 standard library only) verifies in exact rational arithmetic:
* the §5 sign-branching certificates: every multiplier and branch of all leaves of both files (`code/verify_variation.py`), bounds 82.083822284 ppm < 82.09 ppm and 84.807700622 ppm < 84.81 ppm;
* the §4 dual certificate (feasibility for every index, value 87.910275563 ppm < 87.92 ppm), Σ(2/(3−4b))^j < 3 and q¹⁴ > c;
* the complement identity behind the penultimate flip on all words of length ≤ 13;
* the two-orientation facts on 4000 literal towers over factors of K.

The large computations behind this result are the two searches of [`../density-bound`](../density-bound/README.md): the 50 ppm certificate, and for the
bound 82.09 ppm also the 100 ppm search for single smooth words. `check.sh` here does not rerun them.

The bound 82.09 ppm is new in version 3. Its proof was read by a separate blind referee, with Theorem C of density-bound taken as given; see the status in `NOTE.md`.
