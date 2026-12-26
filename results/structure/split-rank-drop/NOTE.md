# Two-return rank can fall across one expansion of the Kolakoski sequence

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** For adjacent expansion rows of K, the first single-row rank decrease occurs from row 22 to row 23, from 4 to 3. The rank recovers to 4 at row 24. This gives a counterexample to monotonicity on single rows. The stronger transfer method using three marked copies has a different premise.

**Status.** Computer-assisted. Two independently written implementations agree through row 24. A third, longer implementation gives numerical observations about later rows. No general result about consecutive pairs of rows follows.

**Disclosure.** These results were discovered with AI research tools, directed by the author.

---

## Definition and statement

Let P sum the first n letters of K=122112…, let a₀=2, aᵢ₊₁=P(aᵢ), and put Iᵢ=K(aᵢ,aᵢ₊₁]. Use [two-return rank](../omission-markers/NOTE.md). A mixed word has rank ≥0. For ≥s+1 we need two distinct nonzero return vectors among pairs of identical subwords of rank ≥s. Count 1s and 2s modulo two between starts. Overlaps are allowed.

**Finite result.** The first single-row decrease is 4 to 3 at I₂₂ → I₂₃. At threshold 3 the return vectors in I₂₂ are precisely (1,0) and (0,1). Both give odd distances, so their direct expansions start in opposite colours. Exhaustion also rules out every replacement pair in I₂₃, even with zero vector. Rank recovers to 4 at I₂₄.

| row | cuts | rank | counts of equal rank ≥3 start pairs, by vector 00,10,01,11 |
|---|---|---|---|
| 21 | 9789–14688 | 3 | 0,0,8,0 |
| 22 | 14688–22029 | 4 | 0,10,126,0 |
| 23 | 22029–33051 | 3 | 0,0,0,0 |
| 24 | 33051–49577 | 4 | 0,14,113,34 |

Offsets within each row start at zero. In I₂₂ take (first start, second start, length) = (350,6139,159) and (147,1084,206), respectively. There are zero pairs at threshold 4. In I₂₃ at threshold 2 take (23,176,27) and (55,452,27).

**Upper and lower check.** In a word of length n, Eₛ(i) is the first exclusive end giving rank ≥s from i, or n+1 if absent. It is nondecreasing by containment. For s=0 scan to the first different symbol and include it. For each i<j the pair contributes exactly when the common prefix length is at least Eₛ(i)−i. The earliest second end is then j+Eₛ(i)−i. This counts starts once regardless of how many lengths work. Over all first starts ≥x, minimize these ends separately for each nonzero vector. The middle of the three minima, including n+1 sentinels, is exactly Eₛ₊₁(x). Thus a missing second direction is an exhaustive upper check.

[literal.cpp](code/literal.cpp) uses all start pairs and the common-prefix recurrence `L(i,j)=[wᵢ=wⱼ] × (1+L(i+1,j+1))`. See [literal.out](expected/literal.out) for s, Eₛ(0), four counts and earliest finishing witnesses d1,d2,d3 for 10,01,11. This covers rows 21–24 and adjacent blocks ending there.

[rows.cpp](code/rows.cpp) adapts [the omission-marker rank check](../omission-markers/NOTE.md) to a single prefix. Keep only Eₛ(i)<Eₛ(i+1), exactly the inclusion-minimal words. Shrink any qualifying matched pair identically to such a word. The two starts cross identical prefixes so the vector stays unchanged, and the second end cannot increase. For each exact word and parity class keep the nearest later start. Query each row and block against its own right boundary. K is generated from 122 by appending run i+1 of length Kᵢ₊₁ and colour 1+(i mod 2) for zero-based i≥2. The initial cut and actual unbroken alternating phase matter.

[Full table](expected/rows.out) through 41 gives first single-row hits of ranks 0…5 at 2,5,9,14,22,37 and first adjacent hits at 1,5,8,14,21,37. No adjacent rank decreases here. The block I₂₂ I₂₃ still contains the old witnesses and I₂₃ I₂₄ contains new ones. These observations decide neither eventual monotonicity nor preservation after arbitrarily long stretches from [the conditional transfer result](../rank-transfer-at-splits/NOTE.md).

## Independent replay

The [separate implementation](code/reproduce.cpp) scans fixed gaps backwards to compute common-prefix lengths. Its [output](expected/results.txt) agrees through row 24 for the single-row and adjacent-row ranks and for the counts at threshold 3 in rows 21–24. Its labels order 01 before 10. This replay does not cover the first program's adjacent-row data beyond row 24.

Run `./check.sh` for the literal and independent searches. The longer search is available with `./check.sh --full`.
