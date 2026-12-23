# fit-error-rate

`NOTE.md`: lower bounds on the error of any line (or slowly bending trend) fitted to the partial sums of the Kolakoski sequence K.

- Theorems 1 and 2 (§§1–6): a power of log N for every slope b ≠ 3/2, and a slower rate with the slope refitted. For all large N.
- Theorem 3 (§8, version 2): if the first x letters of K contain βx + O(x^θ) letters 2 with θ ≤ 0.369, then β = 1/2, or two distinct cuts of K have the same parity column. It is not known whether the second case occurs. It does if K is morphic. No density is known for K.

Links: `../range-theorem` (used for the uniform bound), `../no-affine-trend` (same Pisot mechanism), `../../density/block-discrepancy` (gives the exponent 0.369 in Theorem 3), `../../structure/marked-repetitions` and `../../structure/parity-lock-morphicity` (cuts with equal columns).

`./check.sh` (about 50 s, python3 with numpy) reruns four finite checks and compares them with `expected/`:
- `audit.py`: exact arithmetic, literal checks on K, controls;
- `finite_lemma_check.py`: exhaustive count behind the finite lemma, 75 million shift checks;
- `pisot_enclosure.py`: no Pisot root in [1.499, 1.501];
- `power_errors.py`: the exponents of Theorem 3 in exact arithmetic, and tests of the two lemmas of §8 on 2²⁴ letters.

These test finite pieces only; they do not prove the theorems.

The bounds of Theorems 1 and 2 are asymptotic and not effective (see the "Qualifiers" in `NOTE.md` §1), and depend on a preprint (Cassaigne–Henry). Theorem 3 does not use the preprint. It is computer-assisted through the block-discrepancy note; its version by hand has θ ≤ 0.2389.
