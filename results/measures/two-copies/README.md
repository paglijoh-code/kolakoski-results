# measures/two-copies

`NOTE.md`: a simple test for the question whether Dekking's law, a natural shift-invariant probability ν on the smooth sequences over {1,2}, is ergodic. This is open, and the note does not decide it. Section 1 needs no special knowledge.

- **Two copies (Theorem 1).** Take a random site, its word of length n, and a random later copy of this word. If ν is ergodic, the distance is odd with probability exactly 1/2, for every n. If not, this probability tends to 𝔟/2 < 0.2006 as n grows, where 𝔟 is the mass of the ergodic components that are invariant under the exchange of 1 and 2.
- **A lower bound without hypothesis (Theorem 2, Corollary 3).** This probability does not increase in n, it is at least n^(−1.046) for all large n, and at least n^(−0.493) for infinitely many n (with a computer-assisted input: 1.0002 and 0.461). If the letter sum of the gap to the next copy has, with probability bounded below, a bounded power of 2, then 𝔟 > 0.
- **Three copies (Theorem 4).** Label each place by the parity of its distance and of the letter sum. For two random later copies the three labels are pairwise different with probability 3/8 for every n, or this probability tends to 0.
- **Along the Kolakoski sequence (Theorem 5).** With near copies in place of random ones the tests become conditions on K. A positive share of three different labels would give that K contains every smooth word. A positive share of odd distances would give that K is not morphic. We do not know whether these hypotheses hold.
- **Appendix.** Fixed copy numbers, the test at the places where the next letter is not forced (limit 7/40 or 0), an exact rule that reads the labels off the row above, two control models, two further tests with alternating sums modulo 4, and a lower bound for how often a two-valued function of n letters must repeat.

**Not claimed:** that ν is ergodic or not, or that 𝔟 > 0; any constant c > 0 as a lower bound for infinitely many n (the bound of Theorem 2 tends to 0); any unconditional statement about the Kolakoski sequence. The tests are restatements, and the numbers in the note say nothing about n → ∞.

## Checking

`./check.sh` needs Python 3 (standard library) and a C++ compiler, one core, 700 MB of memory and about 2 minutes. `./check.sh --long` takes about 7 minutes more. No proof in the note depends on it; Theorem 2 has no computer-assisted input except in one remark.

| File | Content |
|---|---|
| `NOTE.md` | statements, proofs, tables, credits |
| `code/exact.py` | exact checks: the counting steps for lists of labels, the rules of A4 and A7 on all upper words of a given length, masses for n ≤ 3, the limits in Theorem 8 for j ≤ 8, the two controls, and Lemma D of Section 4 on all smooth words of length ≤ 12 whose letter sum is not divisible by 16 |
| `code/sample.cpp` | the samples in Section 6 and the appendix, with fixed seeds |
| `expected/` | stored outputs |
| `CHANGELOG.md` | versions |
