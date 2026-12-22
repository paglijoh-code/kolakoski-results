# structure/omission-markers

`NOTE.md` (version 5) asks what follows if the Kolakoski sequence K omits a smooth word, that is, if Dekking's conjecture fails. Nobody knows whether any smooth word is missing from K.

**Parity markers (Sections 1 to 6).** If K misses some typed phase key of depth h (which happens if K omits a smooth word, by a tile-embedding lemma proved in the note), then:
- every factor of K has two-return rank at most 2^h − 2;
- every ergodic invariant law on the hull of K, or its run-length derivative, has a parity marker on its support, so every adjacent pair of derivative levels carries a measurable parity lock;
- every minimal subsystem, or its derivative, carries a continuous parity lock;
- if the hull has a unique minimal subsystem, K has a parity lock of finite length.

**Few minimal subsystems (end of Section 4; all but the first item new in version 5).** It is not known whether the hull of K has only finitely many minimal subsystems. K is morphic or contains every smooth word in each of these cases:
- there are at most two of them (Corollary 4.2);
- there are at most five, and reversal permutes them (Corollary 4.3); if K is recurrent, the second condition holds;
- there are finitely many, and each is invariant under reversal (Corollary 4.3).

Without recurrence, at most four minimal subsystems still suffice under a conjecture of Della Corte (Proposition 4.6). The sister note `structure/finitely-many-subsystems` treats any finite number, under further open hypotheses.

**Cost in complexity (Section 7, added in version 3).** There are at least c·n^ρ smooth words of length n, ρ = log 3/log(3/2) = 2.7095…. If K omits one smooth word, K has at most n^{ρ−ε} factors of length n for large n, under any one of three open hypotheses: the frequency of 2 converges uniformly over the factors of K, or the number of smooth words has order n^ρ, or the extreme expansions of a 2 grow at equal rates. Without a hypothesis, either this loss occurs or K contains arbitrarily long complementary pairs of words with a fixed imbalance of letters. The loss is unconditional, with computer-assisted inputs, for missing words of height at most 32. By a computation, every smooth word of height at most 26 occurs in K, so this covers heights 27 to 32 only.

`check.sh` (under a minute; gcc, g++ and Python 3) reruns the rank computation of §6 (K has factors of rank at least 5), the covering search used in §7.5, the numbers of the criterion, and tests on small cases, one of them for Section 4. `long.sh` (about 10 minutes, 0.5 GB) reruns the search for all typed keys (2; b) of depth 26 and one larger covering search.

Prior art: measurable versus continuous eigenvalues for linearly recurrent and finite-rank systems (Bressaud–Durand–Maass, arXiv:0801.4619 and arXiv:1208.3348); the complexity of smooth words (Cassaigne–Henry, arXiv:2603.10733); recurrence implies closure under reversal (Della Corte, arXiv:2002.08306, Theorem 3); the loss of tile mass from a missing key is Theorem 1 of the note `structure/dekking-chain`. The note says what is new.
