# relatives/different-means

`NOTE.md`: smooth sequences whose successive run-length sequences (derivatives) have different letter frequencies. A sequence over two integers is smooth if its sequence of run lengths can be taken again and again without leaving the alphabet.

- Theorem 1: a cycle of four sequences over {1,3}, each the run-length sequence of the next. The letter 3 has the uniform frequencies 0.62705… and 0.37294… in turn, given by the root α of 2α³+5α²+α−1. The frequencies follow from known results; the note has a short proof by hand.
- Theorem 2 (computer-assisted): for every b = 16k a cycle of three sequences over {1,b} in which b has three different uniform frequencies f₁ < f₀ < 1/2 < f₂. The proof uses a table of 116 symbols, checked with exact integers for all k at once.
- Theorem 3 (computer-assisted): over {1,16k} two recipes of 18 expansions can be used in any order. Every infinite sequence of choices gives its own minimal and uniquely ergodic space of smooth two-sided sequences, and different choices give disjoint spaces. So there are continuum many minimal subsystems. Over {1,3} such a family was known.
- Theorem 4 (computer-assisted): for b ≡ 16 mod 32 a cycle of six sequences with six different frequencies and only finitely many columns (the letters below a place, read down through all rows), in which a positive share of the runs of length b has different columns at its two ends. So a finite table need not be returning. This answers a question in `../two-adic`, section 8, for these b only.
- Consequence: exact expansion at every level does not force one letter frequency.

**Not claimed:** anything about {1,2} or the Kolakoski sequence; anything about sequences that equal their own run-length sequence; different letter frequencies in the rows themselves for the spaces of Theorem 3.

`./check.sh` (less than a minute, Python 3, standard library) checks the finite tables for Theorems 2, 3 and 4 with two programs each, and tests Theorem 1.

Companions: `../two-adic` (when crossing a run returns), `../mixed-alphabets` (unbalanced smooth sequences over {1,b}, 8 | b).
