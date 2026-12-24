# measures/even-stretches

`NOTE.md`: a count on finite words that would prove that Dekking's law, a natural shift-invariant probability on the smooth sequences over {1,2}, is ergodic. This is open, and the note does not prove it.

- **The count.** Take a random d-fold expansion of a letter, weighted by length, and two random letters in it. F(n,d) is the probability that they are equal and that the stretch between them keeps an even length through n − 1 further expansions with fair first letters.
- **Theorem 1.** If F(n,n) ≤ 2^{−0.402n} for infinitely many n, the law is ergodic. If F(n,n) ≤ 2^{−cn} for infinitely many n with one c > 5.03·10⁻¹⁰, there are smooth sequences in which both letters have frequency exactly 1/2. The rate 0.402 is proved by hand. The number 5.03·10⁻¹⁰ is computer-assisted through one constant of an earlier note; by hand it is 1.76·10⁻⁴.
- **Theorem 2.** A signed form of the count, with a weaker hypothesis.
- **Theorem 3.** If d may be chosen freely for each n, the condition is equivalent to ergodicity. The content is a rate.
- **Numbers.** For n ≤ 12 and d = n the count is close to its trivial part (2/3)ⁿ, below the threshold. This proves nothing about large n.

**Not claimed:** any upper bound for the count at large n; ergodicity of Dekking's law; anything about the Kolakoski sequence itself.

## Checking

`./check.sh` needs Python 3 (standard library) and a C compiler, one core, about 20 seconds. No proof in the note depends on it.

| File | Content |
|---|---|
| `NOTE.md` | statements, proofs, table, controls |
| `code/count.py` | F and Z in rational numbers for n ≤ 9; comparison with the definition by stretches; Proposition 4 and the signs for n ≤ 6, d ≤ 8; the controls with the letters 1, 3 and with one permutation |
| `code/count.c` | the table for n ≤ 12 from exact integer counts |
| `expected/` | stored outputs |
| `CHANGELOG.md` | versions |
