# measures/two-copies

`NOTE.md`: a simple test for the question whether Dekking's law, a natural shift-invariant probability ν on the smooth sequences over {1,2}, is ergodic. This is open, and the note does not decide it. Section 1 needs no special knowledge.

- **Two copies (Theorem 1).** Take a random site, its word of length n, and a random later copy of this word. If ν is ergodic, the distance is odd with probability exactly 1/2, for every n. If not, this probability tends to 𝔟/2 < 0.2006 as n grows, where 𝔟 is the mass of the ergodic components that are invariant under the exchange of 1 and 2.
- **A lower bound without hypothesis (Theorem 2, Corollary 3).** This probability does not increase in n, it is at least n^(−1.021) for all large n, and at least n^(−0.475) for infinitely many n (with a computer-assisted input: 1.0001 and 0.4609). This proof cannot give better than 1 and 0.46085…, even if every long smooth word had the mean letter 3/2. If the letter sum or the length of the gap to the next copy has, with probability bounded below, a bounded power of 2, then 𝔟 > 0.
- **The next copy (Theorem 14).** For the next copy alone, neither the probability of an odd distance nor that of an odd letter sum in between is O(n^(−0.493)). More exactly, in every range [N, N^D] there is a block [M, 2M] on which these probabilities have a sum above M^0.507. This says nothing about 𝔟.
- **Three copies (Theorem 4).** Label each place by the parity of its distance and of the letter sum. For two random later copies the three labels are pairwise different with probability 3/8 for every n, or this probability tends to 0.
- **Along the Kolakoski sequence (Theorem 5).** With near copies in place of random ones the tests become conditions on K. A positive share of three different labels would give that K contains every smooth word. A positive share of odd distances would give that K is not morphic. We do not know whether these hypotheses hold.
- **Appendix.** Fixed copy numbers, the test at the places where the next letter is not forced (limit 7/40 or 0), an exact rule that reads the labels off the row above, two control models, two further tests with alternating sums modulo 4, and a lower bound for how often a two-valued function of n letters must repeat.

**Not claimed:** that ν is ergodic or not, or that 𝔟 > 0; any constant c > 0 as a lower bound for infinitely many n (the bounds of Theorems 2 and 14 tend to 0); a bound for the next copy at all large n; any unconditional statement about the Kolakoski sequence. The tests are restatements, and the numbers in the note say nothing about n → ∞.

## Checking

`./check.sh` needs Python 3 (standard library) and a C++ compiler, one core, 700 MB of memory and about 2 minutes. `./check.sh --long` takes about 7 minutes more. No proof in the note depends on it; Theorems 2 and 14 have no computer-assisted input except in remarks.

| File | Content |
|---|---|
| `NOTE.md` | statements, proofs, tables, credits |
| `code/exact.py` | exact checks: the counting steps for lists of labels, the rules of A4 and A7 on all upper words of a given length, masses for n ≤ 3, the limits in Theorem 8 for j ≤ 8, the two controls, and Lemma D of Section 4 on all smooth words of length ≤ 12 whose letter sum is not divisible by 16 |
| `code/count.py` | the count of A10.2 (Lemma G) on finite smooth rows with fixed seeds: equal words at both ends, the first odd gap inside the range, at most one charge per site and presentation (a few seconds) |
| `code/sample.cpp` | the samples in Section 6 and the appendix, with fixed seeds |
| `expected/` | stored outputs |
| `CHANGELOG.md` | versions |
