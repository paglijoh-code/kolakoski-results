# fit-error-rate

`NOTE.md`: lower bounds on the error of any line (or slowly bending trend) fitted to the partial sums of the Kolakoski sequence.
Links: `../range-theorem` (used for the uniform bound), `../no-affine-trend` (same Pisot mechanism).

`./check.sh` (about 40 s, python3 with numpy) reruns three finite checks and diffs against `expected/`: `audit.py` (exact arithmetic,
literal checks on K, controls), `finite_lemma_check.py` (exhaustive count behind the finite lemma, 75 million shift checks),
`pisot_enclosure.py` (no Pisot root in [1.499, 1.501]). These test finite pieces only; they do not prove the theorems.
The bounds are asymptotic and not effective (see the "Qualifiers" in `NOTE.md` §1), and depend on a preprint (Cassaigne–Henry).
