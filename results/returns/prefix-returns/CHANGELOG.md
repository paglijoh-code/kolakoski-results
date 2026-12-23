# Changelog

## v2 (2026-12-23)
- **Theorem 4′ and Section 4.3 (new).** A scan to 9.9·10¹⁰ cuts, by two separately written programs, gives R(n) ≥ P^{57}(n+3) and R(n) > 10,811,872,312·n for every n > 8,622,646. Theorem 4, with 125,179,746 for n > 99,667, stays.
- No cut b with 1 ≤ b ≤ 99,012,092,369 has the column 0^∞. The version before covered 7·10⁸ cuts.
- The step from the scan to Theorem 4′ was checked by an independent reader. The long scans were not repeated.
- New programs `scan34.cpp`, `scan35.cpp`, `evaluate.py`, `orbit.cpp`, `scan_bounds.py`. `check.sh` has options for the long runs.
- All other statements, constants and numbers are unchanged.

## v1.1 (2026-12-22)
Corrections after an outside review. Theorem 2: 3 ≤ n ≤ 4 is band 0, not an extra band; its proof gave the wrong index and an empty column condition. Theorem 3 now says that the sequence (a_j) is bounded. In the proof of Theorem 4 the set A₂₅ contains its minimum a₂₅. The remark on repetitions needs returns along infinitely many lengths, not one return. The abstract now names the second computer-assisted input, Lemma 4.2. Della Corte's results are described exactly. The wording of Theorems 2 and 3 has changed but not their content; the proof of Theorem 2 changes only in the index of the first band. No constant or computation has changed.

## v1
Initial release.
