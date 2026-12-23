# returns/prefix-frequencies

`NOTE.md`: when two long beginnings of the Kolakoski sequence K with positive frequency give every word of K a positive frequency. All statements on K are conditional.

- **Main theorem.** If K misses a smooth word and Σ Pⁿ(2)λ⁻ⁿ diverges, there is a length L₀, with no known bound: if for one n ≥ L₀ the first n and the first 2n letters of K both have a positive natural frequency, then every word of K has one, and the density of 2 is λ − 1.
- **Proposition.** Without the hypothesis on the series: if the beginnings of two certain neighbouring lengths have positive natural frequencies, the letter 2 has a density, and every beginning with at least L₀ letters has a positive natural frequency.
- **Theorem 1, the main tool.** Go up from a random place through the levels of run lengths until a letter that looks like the second letter of K (a 2 with the same history of parities). The number of steps is the age. The ages are tight if and only if a certain series diverges and the letter 2 and these places have natural frequencies, the latter a positive one. Then every word of K has a positive natural frequency, and the density of 2 is λ − 1, where λ is the growth rate of Pⁿ(2).
- **Corollary 2.** If K misses a smooth word and Pⁿ(2) ≥ cλⁿ for some c > 0, then either every sufficiently long beginning of K has frequency zero, or every word of K has a positive frequency.
- **Theorems 3 and 4.** With tight ages the frequencies form one ergodic law, fixed under taking run lengths and invariant under reversal. A weaker form along most levels, with weaker hypotheses.
- **Theorem 5.** If K misses a smooth word, has a second place like the second letter and is not morphic, its two-sided limits contain a smaller system without any long beginning of K.
- **Theorem 7.** If Pⁿ(2) is exactly of order λⁿ, take the places of one kind whose n-fold expansions also have at least this order. If their reciprocal sum is infinite, there are exponentially many sequences that are periodic under taking run lengths.
- **Numbers (computer-assisted).** No other place like the second letter is known, and there is none below 6.6·10¹⁰. If the ages are tight, such places have frequency at most 0.0252.

**Not claimed:** that K misses a word, or that it does not; the divergence of the series or the growth hypothesis; any bound for L₀; that a long beginning has a positive frequency; which alternative holds; that λ − 1 = 1/2.

## Checking

`./check.sh` needs Python 3 (standard library), one core, about 5 seconds. No proof in the note depends on it; the numbers in Section 6 do.

| File | Content |
|---|---|
| `NOTE.md` | statements, proofs, numbers, control |
| `code/check.py` | renewal identities in finite systems made from K; Step 1 of Section 3 on the first cuts of K; the numbers of Section 6; the letters 1 and 3 |
| `expected/` | stored output |
| `CHANGELOG.md` | versions |
