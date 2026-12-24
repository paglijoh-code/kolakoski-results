# Changelog

## v5 (2026-12-23)
One new theorem after Corollary D2; everything else is kept.
- **Theorem D3** (new): suppose that K is recurrent and that some smooth word does not occur in K. (a) A word with a natural frequency has the same frequency as its reversal. (b) If 1122 has a natural frequency d, the density of 2 exists; it is x − 1 with (1 − 2d)x² = x + 1/2, x > 0, and it is 1/2 if and only if d = 1/18. The same holds for 2211. The proof uses only that a later cut has the column of cut 2. By hand; the hypotheses are not known to hold.
- The new text was read by an independent reader, who found no gap; the repairs asked for concern wording. Earlier wordings were checked by readers who were not blind.
- A remark after the proof: without any hypothesis, the density of 2 is 1/2 if and only if 1122 and 2211 together have the frequency 1/9. One direction is Corollary J1 of parity-lock-morphicity.
- New program `doubles.py` in `check.sh`, also with `--quick`.
- §11 now says that nothing *unconditional* follows on the density. All numbers of statements, formulas and sections are unchanged. The new formulas are (12b), (12c) and (12d).

## v4 (2026-12-23)
Additions next to Theorem D; everything else is kept.
- **Proposition D1** (new): if some cut M ≥ 3 has the column of cut 2, then the reversals of the prefixes of K₃K₄K₅… occur in K at linear distance, and these prefixes return at linear distance. **Corollary D2** (new): this, or L(K) = S, holds if K₃K₄K₅… is recurrent. By hand.
- **Remark on cut 1** (new): if K is recurrent and L(K) ≠ S, the column of cut 1 occurs at infinitely many cuts. In substance this is contained in Della Corte's Lemmas 8 and 9. The bound 66,008,055,103 for such cuts is computer-assisted.
- **Data on the column of cut 2** (§6.3): no repetition below 10⁸, by two programs, and none below 99,012,092,372, by one program. Version 3 had 13,084.
- The new text was read in full by an independent reader. Another one had checked Proposition D1 and Corollary D2 in an earlier wording.
- New programs `mirror.py`, `cut2_walk.c`, `cut2_heights.cpp`. `check.sh` takes about 4 minutes; `--quick` leaves out the last two.
- All numbers of statements, formulas and sections are unchanged. The new formula is (12a).

## v3 (2026-12-22)
Sharper bounds for the number R(t) of later letters needed at site t; everything else is kept.
- **Theorem B(c)** is replaced. For t uniform on {3,…,N}: Pr(R(t) > m) ≥ 1/(7m) for all m ≥ 1 and N ≥ 60m, and with any constant below 1/4 in place of 1/7 when m and N/m are large enough. Version 2 had an unspecified constant and an extra factor 1/(1+κ log m). The proof is new and shorter, uses Lemma 11 (new), and no band.
- **Theorem B(a)** now has a lower bound of the same order: the mean of R(t) has the exact order log N.
- **Proposition B1** (new): an exact formula for the number of windows (t, t+R(t)−1] that contain a given site. **Corollary B2** (new): bounds with explicit factors for a truncated mean.
- **Theorem B(b)**: the absolute constant is 3360 in place of 11760, by Proposition B1.
- The matching upper bound Pr(R(t) > m) ≤ C/m is still open. Theorem F is unchanged.
- Part (ii) of the old Lemma 7 was used only for the old Theorem B(c) and is removed; the old part (iii) is now (ii). The definition of cells has moved to §5. All other numbers of statements, formulas and sections are unchanged.
- `code/backward.py` has two new parts, for Theorem B(c), Lemma 11 and Proposition B1.
- An independent reader checked the lower bound with the constant 1/64 and the count with a bounded error, and then proved the sharper forms stated here and the constant 3360. A second independent reader then read the text of version 3 and checked all new proofs. The repairs asked for are applied.
- Correction to a remark on data at the end of §4: version 2 said that the mean of R(t) divided by log N is between 3.8 and 4.0 for N up to 200,000. This holds for the three values of N that were tested, not for all N in that range.

## v2 (2026-12-22)
New results; everything that version 1 proves is kept.
- **Theorem A.** From site 3 on, every letter of K is forced by the letters after it, and fewer than 7t of them are enough for site t. There is an exact formula, and the order t is attained. By hand.
- **Theorem B.** For t uniform on {3,…,N}: the mean number of letters needed is O(log N), and there are upper and lower bounds for the tail. Theorem F gives an equivalent form of the missing bound C/m, and two sufficient conditions.
- **Theorem C.** The factors of K of length n have pairwise different follower sets of length m, once m is large. This answers a question of version 1. Also a dichotomy on which factors of K have a continuation that forces them.
- **Theorem D.** K₃K₄K₅… is recurrent if and only if K contains every smooth word or some later cut has the same parity column as cut 2. The method, and the corresponding statement for K itself, are Della Corte's.
- **Theorem E.** For all smooth words of length n, continuations of length C·n^θ already separate the follower sets. This answers the other question of version 1.
- **Theorem 4.1** now gives the exact cost ⌈log₂ p(n)⌉ without coins in both languages, for long enough second words.
- The new parts were checked by an independent reader, and the whole text of version 2 by another independent referee. The repairs asked for are applied.
- The title is new. Theorem 1, Corollaries 2 and 3, Theorem 4 and Lemmas 1 to 4 keep their numbers; section numbers have changed. New program `code/backward.py`.

## v1 (2026-12-22)
Initial release. The proof was checked by independent referees and the repairs asked for are applied.
