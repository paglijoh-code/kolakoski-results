# structure/parity-columns

`NOTE.md` (version 1.5) has two subjects: the first 340 letters of the Kolakoski sequence K in all long smooth words, and the number of parity columns of K. The column of a cut n of K is the list of the parities of n, P(n), P(P(n)), …, where P(n) is the sum of the first n terms. V(k) counts the beginnings of k digits. V is bounded if and only if K is morphic (known; which of the two holds is open).

- Theorem A (computer-assisted): every smooth word of at least 256,869,295 letters contains the first 340 letters of K, their reversal, and both with 1 and 2 exchanged. More exactly, it contains one explicit word of 565 letters. A length of 4,177,387 is not enough. That all beginnings of K occur in all sufficiently long smooth words is equivalent to an open conjecture, the minimality of the space of smooth sequences.
- Theorem 1 (computer-assisted): if K is not morphic, V(k+1) − V(k) ≥ 64 for k ≥ 6 and ≥ 4096 for k ≥ 12 (2873 in version 1). This is new only for k ≥ 23; for k ≤ 22 a count gives V(k+1) − V(k) = 2^k.
- Theorem 2: if no smooth sequence is linearly recurrent (open), liminf V(k)/(k·log₂k) ≥ 0.18, and the differences tend to infinity.
- Theorem 3: if no sequence in the hull of K is linearly recurrent (open), the differences are unbounded.
- Theorem 4: if the limits of K have at least N pairs of minimal subsystems that the exchange of 1 and 2 maps to each other, the differences are at least 4096·N for all large k (computer-assisted). A second bound, by hand, is exponential if there are only finitely many minimal subsystems.

Not claimed: anything on whether K is morphic, on the number of factors of K, or on frequencies.

`check.sh` (about 10 seconds, Python 3, standard library) checks the bound 64, the word of 565 letters at places of K, the arithmetic of Appendix B, and the elementary formulas. `check-width.sh` (about 7 minutes, about 1 GiB of memory, g++) checks the bound 2873 with two programs. `check-ones.sh` (under a minute, up to 1.5 GiB of memory, g++) checks the computation behind Theorem A(a). The bound 4096 has two programs without common code: `check-all.sh 1` (about 3 hours, about 0.8 GiB, g++) and `check-all.sh 2` (about 40 minutes, a few MB, g++). `check-all.sh quick` (under a minute) repeats a small part of both. `check-length.sh` (about 5 minutes, up to 1.3 GiB of memory, g++) checks the computation behind the length 256,869,295. Theorems 2, 3 and 4(b) rest on no program.

What has been read, and by whom, is in the status paragraph of the note.

Appendix C gives arbitrarily late 13-bit matches at cut 3. Run `./check-cut3.sh --full` to reproduce the two transfers.

For cut 4 run `./check-cut4.sh`. Add `--both` for the second density calculation on an AVX-512 VBMI processor.
