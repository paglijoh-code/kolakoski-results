# range-theorem

`NOTE.md` states and proves that the discrepancy of the Kolakoski sequence is unbounded (range > log₂log₂N/6150).

`./check.sh` (about 4 seconds) rebuilds `code/` and diffs three outputs against `expected/`: exact constants (`consts.py`),
injectivity of the chunk code on K (`code.c`, 2·10⁷ terms), and the pointwise transfer of Lemma 7 (`avg.c`).
The checks test intermediate identities on the real sequence; they are not part of the proof.

Larger runs used for the refereed version: `code K 100000000 m I` and `avg N m I M` for several parameter sets
(each under two minutes, under 2 GB).
