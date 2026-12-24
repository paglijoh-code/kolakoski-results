# relatives/mixed-alphabets

`NOTE.md` (version 1.4): smooth sequences over {1,b}, b divisible by 8, that are not balanced, and words that all two-sided smooth sequences over {1,b} contain. A sequence over {a,b} is smooth if its sequence of run lengths can be taken again and again without leaving the alphabet.

- Theorem 1: let 8 divide b, let x start with b, let its run-length sequence start with 1, and let x equal its second run-length sequence. Then x is morphic and linearly recurrent, and the letter b has in x a uniform, irrational frequency below 1/2 (0.46496… for b = 8).
- Theorem 2: long smooth words over these {1,b} are not balanced; x does not contain all smooth words; the space of two-sided smooth sequences is neither minimal nor uniquely ergodic.
- Over these alphabets this refutes Conjecture 1.20 and parts (i), (iv), (v), (vi), (vii), (viii) of Conjecture 1.21 in arXiv:2611.38850v2, and Conjecture 1.16 in arXiv:2603.10733v6, all by J. Cassaigne and R. Henry.
- Theorem 3, for every b ≥ 2: the space of two-sided smooth sequences over {1,b} is minimal if and only if every element contains all of an explicit list of words B₁, B₂, … (in substance known for b = 2, from `../../structure/parity-columns`).
- Theorem 4, for even b: every element contains B₄ if and only if 8 does not divide b. "If" is computer-assisted, one finite check for all such b; "only if" is by hand.
- Theorem 5 (computer-assisted): every two-sided smooth sequence over {1,6} contains the first 11,839,284 letters of the sequence that starts with 1 and equals its own run-length sequence.

**Not claimed:** anything new about {1,2}, where these conjectures and Keane's question stay open; anything about the frequencies in the sequences over {1,b} that equal their own run-length sequence; minimality for any even b that 8 does not divide, which stays open.

Theorems 1 to 3, the failure of part (v) and "only if" in Theorem 4 are proved by hand, from a printed table of 24 symbols where x is concerned. In them only the decimals of the frequencies are computed. The status line of the note says who has read what; the new parts were read once by a blind AI reader, and the wording repairs from that reading were not read again.

`./check.sh` (about 10 seconds, 200 MB of memory; Python 3, standard library, and a C compiler) reads the table from `NOTE.md`, checks it and the inequality for all b = 8k, encloses the frequencies, compares x with a construction from run lengths alone, and makes the computations for Theorems 4 and 5.

Companions: `../two-adic` (when crossing a run returns, over {1,b}), `../odd-alphabet-complexity`, `../odd-fine-structure` (smooth words over two odd letters), `../../structure/parity-columns` (Theorem 3 and longer forced words over {1,2}).
