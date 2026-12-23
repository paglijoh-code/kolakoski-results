# relatives/mixed-alphabets

`NOTE.md`: smooth sequences over {1,b}, b divisible by 8, that are not balanced. A sequence over {a,b} is smooth if its sequence of run lengths can be taken again and again without leaving the alphabet.

- Theorem 1: let x start with b, let its run-length sequence start with 1, and let x equal its second run-length sequence. Then x is morphic and linearly recurrent, and the letter b has in x a uniform, irrational frequency below 1/2 (0.46496… for b = 8).
- Theorem 2: long smooth words over {1,b} are not balanced; x does not contain all smooth words; the space of two-sided smooth sequences is neither minimal nor uniquely ergodic.
- Over these alphabets this refutes Conjecture 1.20 and parts (i), (iv), (vi), (vii), (viii) of Conjecture 1.21 in arXiv:2611.38850v2 (part (v) for b = 8), and Conjecture 1.16 in arXiv:2603.10733v6, all by J. Cassaigne and R. Henry.

**Not claimed:** anything about {1,2}, where these conjectures and Keane's question stay open; anything about the sequences over {1,b} that equal their own run-length sequence; anything about other mixed alphabets.

The proof is by hand from a printed table of 24 symbols. Only the decimals of the frequencies and part (v) for b = 8 are computed.

`./check.sh` (a few seconds, Python 3, standard library) reads the table from `NOTE.md`, checks it and the inequality for all b = 8k, encloses the frequencies, and compares x with a construction from run lengths alone.

Companions: `../odd-alphabet-complexity`, `../odd-fine-structure` (smooth words over two odd letters).
