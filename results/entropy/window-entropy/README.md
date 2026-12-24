# entropy/window-entropy

Take a uniform place among the first N places of the Kolakoski sequence K and read n letters from there. Let H(n, N) be the entropy of this word (natural logarithm). `NOTE.md` proves:

- **Theorem 1 (no hypothesis, computer-assisted through an imported lemma):** H(n, N) ≥ log n − log 2 for N ≥ n ≥ 29.
- **Theorem 2:** if K is morphic, H(n, N) ≤ log n + O(1). A remark gives the same bound for every letter-to-letter image of a fixed point of a substitution in which every letter that occurs grows exponentially.
- **Theorem 3 (conditional):** under an average condition on the expansion tree of K, from [mean square gaps](../../structure/mean-square-gaps/NOTE.md), with the weight a², H(n, N) ≤ log n + O(1) if the density of 2 is not 1/2. With the weight a^{3/2}, and again if the density of 2 is not 1/2, the excess over log n is o(√log n) as n → ∞, uniformly in N. **Both conditions are open.**
- **Corollary 4:** if H(n, N) − log n is unbounded over the pairs n ≤ N, then K is not morphic, and under the condition with the weight a² the letter 2 has density 1/2.

**Whether H(n, N) − log n is unbounded is open.** The converse is not claimed. Many different words do not by themselves give an unbounded excess; they must also have mass at a uniform place.

There is no program and no `check.sh` in this folder: no proof here makes a computation of its own. Theorem 1 uses Lemma 2(b) of [finite changes](../../structure/finite-changes/NOTE.md), whose enumeration is checked by the programs in that folder. The note contains no numerical data.
