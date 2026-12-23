# structure/fixed-columns

`NOTE.md`: expand a word V over {1,2} again and again (each letter becomes a run of that length). The first letters of the expansions can be chosen freely; an infinite list of choices is a *column*. Crossing V from left to right changes the column. Which columns come back unchanged?

- **Theorem A (almost every word).** The share of the words of length N that fix at least one infinite column tends to 0 as N → ∞. The mean share of columns fixed by a word of length N is at most 10·(log N/N)^{1/2}. Part (a) uses the exact law of a random group element from `../decoding-group-random-elements`.
- **Theorem B (one word decides for all).** Let (E) be the statement that every nonempty word fixes a set of columns of measure 0. It is open. If it holds, no directed cycle of crossings exists on almost every orbit. If one word violates it, almost every orbit is strongly connected, and every measurable set of columns is approximately the fixed set of a word.
- **Theorem C (zero or one half).** Let a_j be the largest share fixed by a word with 4j + 2 ones and 4j + 2 twos. Either (E) holds and all a_j are 0, or (E) fails, all a_j are less than 1/2, and a_j → 1/2. So a uniform gap below 1/2 is equivalent to (E). It is not an easier target.
- **Theorem D.** The same question can be read from the squares of the palindromes R 2 rev(R).
- **Theorem E (finite check).** No word of length at most 8 and no smooth word of length at most 14 fixes any column. The smooth case is also in `../marked-repetitions`.
- **Proposition F.** If letters may also be crossed backwards, a word can fix exactly half of the columns, even if its letters, counted with sign, have a positive sum. So a proof of (E) must use positivity.

**Not claimed:** (E) itself; that no word fixes a column; anything about smooth words in Theorems A and C; anything about the frequency of 2s in the Kolakoski sequence K.

**Reading status:** one independent blind AI referee read the whole note and found no gap; see the status paragraph of `NOTE.md`.

`./check.sh` (about 15 seconds, Python 3, standard library) reruns the finite search of Theorem E and tests the other statements on small cases.
