# structure/finite-changes

`NOTE.md` (version 2.1) is about two-sided smooth words, the words over {1,2} all of whose iterated run-length words are again over {1,2}, and about factors of the Kolakoski sequence K.

**From version 1.** Exactly 128 pairs of two-sided smooth words differ at only finitely many sites, up to translation and swap. The differences span at most 25 sites and number at most 9. If the right tails may agree after a shift, there are 272 pairs. If AuB and AvB are factors of K, u and v differ at both ends, and A and B are long enough, then (u, v) is on this finite list. If K is morphic, its two-sided hull contains at most three of the 128 pairs.

**New in version 2.**
- For n ≥ 46, all windows of length n that meet the interval of differences of one of the 128 pairs are different words; 46 is best possible.
- How long is "long enough"? For centres of equal length s that differ in at most r places, flanks of length 10s are enough once s is larger than a bound depending on r. There is a similar bound for isolated differences.
- For all pairs, flanks of length C·s are enough **if** the longest and the shortest n-fold expansions of the letter 2 have a bounded length ratio. This hypothesis is an open problem, and so is the bound C·s without it.

The results on flanks hold for all smooth words, so for factors of K. Not claimed: that any of the 128 pairs lies in the hull of K, or anything about the density or recurrence of K. Nothing in the note is probabilistic.

**Files.**
- `code/surgery.py`: builds the finite graph, finds the ten-state core, enumerates every exit, and prints the counts (128, 272, lags, 25 sites, 9 changes) and witnesses.
- `code/collars.py`: recomputes the core, shows there is no five-edge walk outside it, and tabulates the flank lengths of Theorem B.
- `code/brute.py N L`: an independent brute force over smooth words; compares the central pairs found with the records of `surgery.py`.
- `code/repeats.py`, `code/repeats_direct.py`: the longest repeats of small gap, by decoding and directly (Lemma 2).
- `code/windows.py`: the windows of the 128 pairs (Theorem D).
- `code/core_checks.py`: the finite facts used for Theorem F.
- `code/controls.py`: the same questions over {1,3} and for a Sturmian pair.
- `code/two_core.py`, `code/buffer.py`, `code/independent.py`: slower controls for Theorems E and F. No proof rests on them.
- `expected/`: expected outputs.
- `check.sh`: reruns the first eight programs and compares (about half a minute, standard-library Python 3). `check-long.sh`: reruns the three slower ones (a little over a minute).
