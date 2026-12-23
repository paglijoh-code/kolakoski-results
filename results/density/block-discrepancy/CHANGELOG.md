# Changelog

v3 (2026-12-23): Theorem A improved from 84.81 to 82.09 ppm. The new input is Theorem C of density-bound (version 2): |#2 − #1| ≤ 10⁻⁴·|w| + 2769 for every finite smooth word. It is now Lemma 3(a); the old Lemma 3 (150 ppm, without the second search) is Lemma 3(b), with its proof unchanged. §5 is written for both constants, and there is a new certificate with 50 leaves, `code/variation-100ppm.json`. The bound 84.81 ppm, its certificate and §4 stay as the versions that do not need the second search. In `code/verify_variation.py` the per-block constant became a parameter; `check.sh` checks both certificates. The new parts were read by a separate blind referee, with Theorem C of density-bound taken as given (no gap; the format of the certificate files is now described in §5, and one sentence of the abstract is corrected).

v2.1 (2026-12-22): corrections after an outside review. The reason given for Lemma 1 was wrong (the matching runs have the same letter, not complementary letters); the correct one-line proof is printed. In the proof of Lemma 2 the two last expansions are levels 2 and 1 in the numbering of §2, not 27 and 28, and the sign is fixed when a sum is zero (also in Lemma 3). The README says that `check.sh` does not rerun the density-bound certificate. No statement, constant or computation has changed.

v2 (2026-12-19): Theorem A improved from 87.92 to 84.81 ppm by a sign-branching certificate that keeps the sign of each cell (new §5; old proof kept as §4). Section 5 blind-refereed (source argument: no repairs; write-up: minor wording repairs applied); certificate checker added to `check.sh`.

v1
