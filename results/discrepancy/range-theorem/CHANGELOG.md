# Changelog

## v1.2 (2026-12-23)
- Added: Section 9, a computation for all two-sided sequences over {1,2}: with 23 derivatives over {1,2} the range is at least 34, with 24 at least 41, and both are best possible. Two programs, `code/band_graph.c` and `code/columns.c`, agree. Then checked by a blind AI reader with a third program.
- `check.sh` runs both programs for r ≤ 20; `./check.sh --full` runs the larger values.
- No earlier theorem or constant has changed.

## v1.1 (2026-12-22)
Small corrections after an outside review. No theorem or constant has changed.
- Proof of Lemma 6: two rounded exponents were added wrongly (0.2813 + 0.3432 is not 0.6244). The step now uses exact fractions; its conclusion is the same.
- F4: a rounded exponent was printed as an equality; the exact exponent is printed.
- §6: for a general complexity exponent κ the choice of q failed for very small κ; it is now at least 2. A heading said "integer ratio" where "non-integer ratio" was meant.
- §7: the preprint of C. Liu and C. Liu (20 December 2026) is cited and compared.

## v1
First staged version.
