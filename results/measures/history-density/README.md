# measures/history-density

`NOTE.md`: in a random smooth sequence over {1,2}, does the complete history of a typical place (its letter and the first letters of all its iterated expansions) come back with positive frequency? The note does not decide this. It proves that there are only two cases, and gives a test. Section 1 needs no special knowledge.

- **Dichotomy (Theorem 1).** The places with the same history as site 0 have a natural density d. Either d > 0 almost surely, or d = 0 almost surely.
- **One sequence of finite averages decides (Theorem 2).** Explicit weighted averages over finite words converge to a fixed positive number times the mean of d. So d = 0 if and only if they tend to 0 along one sequence of heights. The same holds for fair columns, with the mean of d under that law.
- **The same with each new word counted once (Theorem 3, computer-assisted).**
- **What d > 0 would force (Theorem 4).** No component of Dekking's law would be invariant under the exchange of 1 and 2; a history would be fixed at almost all later copies of a long word, uniformly over the number of the copy; and (computer-assisted) at every large height there would be exponentially many new words that fix almost all columns. So if Dekking's law is ergodic, d = 0.
- **Link with [two-copies](../two-copies/NOTE.md) (Theorem 5).** Let o(n) be the probability that two copies of the word of length n at a random site have an odd distance. Either Σ o(2^k) = ∞, or d > 0 almost surely.
- **Fair columns (Theorem 6, Appendix E).** The mean density is the infimum of the pair counts F(n, h), and a stronger condition on o(n) gives d > 0.

**Not claimed:** that d > 0 or that d = 0; a zero–one law for fair columns; any rate or explicit height; anything about the Kolakoski sequence. The tables look like d = 0, but they are evidence only. For the letters 1 and 3 the density is positive.

## Checking

`./check.sh` needs a C++ compiler, one core, less than 500 MB of memory and about 70 seconds. `./check.sh --long` takes about 2 minutes more. No proof in the note depends on it. The computer-assisted input of Theorems 3 and 4(c) is inequality (1) of [exact-birth](../../structure/exact-birth/NOTE.md) and is checked there.

| File | Content |
|---|---|
| `NOTE.md` | statements, proofs, tables, credits |
| `code/seam.cpp` | the averages of Theorem 2, over all tiles of small height |
| `code/birth.cpp` | the averages of Theorem 3, over all new words of small height |
| `code/sample.cpp` | random samples for the averages of Theorem 3 at heights 12, 16 and 20, with fixed seeds |
| `expected/` | stored outputs |
| `CHANGELOG.md` | versions |
