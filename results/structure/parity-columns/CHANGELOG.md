# Changelog

v1.5 (2026-12-26). Added the lower density bound from disjoint blocks and the joint occurrence around site 15. Added a replay of the fourteen-ones step.

v1.4 (2026-12-26). Appendix C now includes thirteen-bit matches and exact twelve-bit splits at cuts 3 and 4 with bounded gaps, and positive lower density for the sixteen-bit match at cut 4.

v1.3 (2026-12-26). Appendix C proves arbitrarily late 13-bit matches at cut 3 by two full transfers. Added a one-miss control.

v1.2 (2026-12-24): the search behind the length 31,795,869 (remark at the end of Appendix B) has now been made completely by two programs without common code, with the same number of paths of every length. The second run for 4096 was repeated in one piece with `code/walk_all.cpp`, with the expected result. Theorem A keeps the length 256,869,295. No theorem or proof has changed.

v1.1 (2026-12-24): Theorem 1 with 4096 in place of 2873 for k ≥ 12, and Theorem 4(a) with 4096·N in place of 2873·N. Each of the 4096 strings of 12 digits begins the columns of infinitely many cuts of K, with no hypothesis on K. New: Lemma 2(c), checked by two complete runs of two programs (28 and 27 steps from twelve ones; 26 are too few), `code/walk_all.cpp` and `check-all.sh`; a remark at the end of Appendix B on the length 31,795,869, which is not yet used in Theorem A. Lemma 2(b) and its number 2873 stay. Theorem A is unchanged.

v1 (2026-12-23): first version.
