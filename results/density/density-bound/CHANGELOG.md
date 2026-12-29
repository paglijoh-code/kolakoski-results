# Changelog

v3 (2026-12-29): new §6, Theorem D: the lower and upper frequency of 2 in K lie in [0.49998, 0.50002]. The bound before was [0.499975, 0.500025]; it stays as Theorem B, because other notes use Theorem A and Lemma 2. New are a search with 29 levels and six letters of the past, its programs and logs (`ppm20/`), and a formal proof in Lean that repeats the full search and trusts the Lean compiler. The former §6 is §7. The title changed with the constant. Theorems A, B and C are unchanged.

v2 (2026-12-23): new §5, Theorem C: in every finite smooth word w, so in every factor of K, the numbers of 2s and 1s differ by at most 10⁻⁴·|w| + 2769. The constant 10⁻⁴ replaces the 1.5·10⁻⁴ of `block-discrepancy`, Lemma 3. New are a search with 26 levels and one counted row, its logs, two run scripts, `code/ends.cpp`, `code/smooth_check.py`, and four checks in `check.sh`. The former §5 is §6. The bound for the prefixes of K (Theorems A and B), its proof and the two search programs are unchanged.
Both programs have completed the search, with equal totals.

v1.2 (2026-12-22): §5 now credits the method. Bounding the density by walks through a finite graph is due to Chvátal and was carried further by Nilsson; the note had cited them for their numbers only. A pointer in the README to a file that is not in the repository is removed. After an outside review. No statement or proof has changed.

v1.1 (2026-12-22): the end of the proof of Theorem B (§4) corrected. The estimate P(n) ≥ n + ⌊n/3⌋ needs a 2, not a 1, among three consecutive letters; the case a = 1 is now treated; and f(N) = O(log N) is replaced by the upper bound f(N) ≤ C log N, which is what is proved and used. Found by an outside review. The theorems, the constants and the computation are unchanged.

v1
