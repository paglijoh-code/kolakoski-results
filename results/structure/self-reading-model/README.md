# structure/self-reading-model

`NOTE.md` constructs a word W over {1, 2} that is **not** the Kolakoski sequence K but obeys the reading rule of K outside a sparse set of places. A *conflict of length n* is a word of n letters that begins at places of both parities. The note proves:

- **Theorem 1.** For any d ≥ 2 fixed in advance there is such a W without 111 and 222 in which the rule fails at only O(N(log log N/log N)^d) places below N. W is not morphic, each finite string of parities begins the parity history of some place, each smooth word occurs at both parities, and 2 has density 1/2. Yet, for large n, the first conflict of length n comes only after exp(n^c) letters, and before exp(n^C).
- **Theorem 2.** With a suitable choice of the free bits, the parity histories are also equidistributed at each fixed depth, no single history has positive density, all finite words have the frequencies of Dekking's law, and for every B and large n the first n^B windows of n letters are all different.

So these facts, with these rates, do not by themselves give a conflict of length n within a power of n letters. A remark, **under an open assumption** on smooth words, says that such conflicts would follow, for infinitely many n, if the errors saved a fixed power of N.

**This is a model, not a statement on K.** Density 1/2 holds in W, so no criterion for density 1/2 is refuted.

There is no program and no `check.sh` in this folder: all proofs are by hand and use no computation. What has been read, and by whom, is said in the status of the note.
