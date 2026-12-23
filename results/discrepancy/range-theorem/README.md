# range-theorem

`NOTE.md` states and proves that the discrepancy of the Kolakoski sequence is unbounded (range > log₂log₂N/6150).
Section 9 (added in version 1.2, computer-assisted) shows that every two-sided sequence over {1,2} with 24 derivatives over {1,2} has a factor
with |#2 − #1| ≥ 41; with 23 derivatives, ≥ 34. Both are best possible. Two programs by different methods agree; a blind AI reader confirmed the two values with a third.

`./check.sh` (about 15 seconds) rebuilds `code/` and diffs five outputs against `expected/`: exact constants (`consts.py`),
injectivity of the chunk code on K (`code.c`, 2·10⁷ terms), and the pointwise transfer of Lemma 7 (`avg.c`).
These three checks test intermediate identities on the real sequence; they are not part of the proof. The other two are the programs of Section 9 for r ≤ 20.

`./check.sh --full` also runs both programs of Section 9 for r = 21, …, 29, 33, 34, 40, 41 (about 10 minutes on one core, under 1 GB). Section 9 rests on these runs.

Larger runs used for the refereed version: `code K 100000000 m I` and `avg N m I M` for several parameter sets
(each under two minutes, under 2 GB).
