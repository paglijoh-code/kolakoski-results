# structure/omission-markers

`NOTE.md` proves that if the Kolakoski sequence K misses some typed phase key of depth h (which happens if K omits a smooth word, by a tile-embedding lemma proved in the note), then:
- every factor of K has two-return rank at most 2^h − 2;
- every ergodic invariant law on the hull of K, or its run-length derivative, has a parity marker on its support, so every adjacent pair of derivative levels carries a measurable parity lock;
- every minimal subsystem, or its derivative, carries a continuous parity lock;
- if the hull has a unique minimal subsystem, K has a parity lock of finite length.

`check.sh` (about ten seconds; a C++17 compiler) reruns the rank computation of §6, which shows that K has factors of rank at least 5.

Prior art: measurable versus continuous eigenvalues for linearly recurrent and finite-rank systems (Bressaud–Durand–Maass, arXiv:0801.4619 and arXiv:1208.3348). The note says what is new.
