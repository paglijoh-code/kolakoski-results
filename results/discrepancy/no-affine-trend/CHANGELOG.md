# Changelog

## v4 (2026-12-24)
- Added: Section 10A, on the words 1122 and 2211 one at a time. Both theorems are conditional, and computer-assisted through Proposition 9.2.
  - Theorem D4: if the fitted logarithmic cost of one word stays bounded along a sequence, the limiting letter law is not equivalent to its reversal; if neighbouring rows of the limit tower have the same letter mean, the two laws are mutually singular. The sufficient hypothesis (S) is weakened to (S″): every K-law satisfies (S) or is equivalent to its reversal.
  - Theorem D5: if some cut M ≥ 3 has the column of cut 2, the cost diverges for 1122 alone and for 2211 alone. There is such a cut if K is recurrent and some smooth word does not occur in K.
  - Proposition 10.7: the two laws are mutually singular if the mean letter is constant in every limit of the uniform laws on beginnings of K; if P(n)/n has a limit θ in logarithmic density, their common part is lost along the tower at an explicit exponential rate; with the slope held at 1/18 and θ ≥ 3/2 there is no common part (no import).
- The new parts were read by a blind reader, who found no gap; three clarifications in Proposition 10.7 are entered.
- Pointers in the abstract, the status, Sections 0, 1, 10.7 and 11; references [OM] and [TP]; `code/reversal_check.py`. No earlier statement or proof is changed.

## v3.1 (2026-12-23)
- Added: Theorem E and its Corollary, on all smooth sequences at slope 3/2 (Section 12), with `code/rows_check.py`. In every H ≥ H₀(B) consecutive derivative rows, the rows with |#2 − #1| > B on factors of a bounded length have total logarithm more than H/20. Checked by two AI referees who were not blind; the first of them proved the form stated. Then read blind by an AI reader, who found no gap.
- Pointers to it in the abstract, the status, Section 0 and Section 1. No other statement is changed.

## v3 (2026-12-22)
- Added, each checked by an independent referee whose repairs are built in; a further independent referee then checked the merged text.
  - Theorem A* and Corollary A*: Theorem A with explicit constants, B(M) = 2^2^2^2^(24600(M+2)) for every N ≥ 1 and every slope, and 2^2^(24600M) at slope 3/2 without imports (Section 8; the constants are in Appendix A).
  - Theorem C4: one logarithm diverges, with the slope refitted for every N, for the number of runs, for P + bJ uniformly in |b| ≤ 1, and for the counts of all ten words of length 2 and 3 (Section 9). The new step is a backward estimate through the ancestors of a cut. With the slope held at its central value no import is needed (Remark 9.5).
  - Theorems D1, D2 and Corollary D3 on the double pairs 1122 and 2211: divergence for the sum of the two counts; for one word alone, a bounded cost forces an eigenvalue, a readable parity and, at slopes such as 1/18, a locked limit law of type T (Section 10). Divergence for one word alone is open.
  - Appendix B: Chvátal's bound on the machine of Lemma 6.3, and the absence of Pisot numbers in [1.499, 1.501], recomputed without the printed list; not used in any proof.
- Lemma 6.3 has a shorter proof, through a finite machine, with the explicit constant 2⁴³; it now cites [Ch] for periodic 22-feasible words.
- Section 0 lists which statements use [Ch], the Pisot list and the new input [DZ, (7.1)]; Section 11 (formerly Section 8, Scope) says what the new parts give and do not give for the density of 2s. Sections 0–7 keep their numbers.
- The citation of the preprint of Liu and Liu now says that its number on hexagonmath.org is not an arXiv number. New references [BC], [BCE] (read in part), [DZ] and [SH].
- `explicit_check.py`, `runs_check.py`, `pairs_check.py` and the option `./check.sh --inputs` are added.

## v2 (2026-12-22)
- New main results. Theorem A: local excursions about every line, for a positive proportion of starts, with one length and one proportion for all slopes; also for stacks of words (Theorem A′). Theorem B: the mean of one logarithm of the increments diverges with the slope refitted for every N; Corollary B(e) gives divergence of the averaged variance of the discrepancy, without a rate. Theorems C1–C3: the counts of all words of length at most 3.
- The case of slope 3/2 in Theorem A, and its upper-limit form in Theorem B, are due to C. Liu and C. Liu (preprint, 20 December 2026), with explicit constants in the first.
- Theorem 1 of version 1 (P(n) − βn is unbounded for every real β) is unchanged. It now follows from Theorem A.
- Part II of version 1 is removed. Its straight-line case is replaced by Theorem B, with one logarithm in place of a cubed logarithm and with a complete proof. Its remaining statements (higher logarithmic moments for iterated returns and for analytic, oscillating or moving trends) had proofs that were sketched in part. They are no longer claimed; they can be found in version 1 in the repository history.
- `identities_check.py`, which served mainly Part II, is removed; three check scripts are added. `check.sh` takes about a minute.

## v1
First staged version.
