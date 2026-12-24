# structure/unique-or-repeated

`NOTE.md`: expand a row over {1,2} again and again (each letter becomes a run of that length; the first letter of each new row is free). The *infinite type* of a place is its letter with the first letters of the pieces below it in all later rows. Does the infinite type of a typical place (Dekking's law, seen from far below) occur again in its row?

- **Proposition 1 (zero–one law).** Either almost every infinite type occurs once in its row (Case U), or almost every one occurs infinitely often on both sides (Case R). Which case holds is open.
- **Theorem 2 (limit law of first returns).** Take the first n letters of the row from a site on, divide their first return distance by n, and give each n the weight 1/n. For almost every single row under Dekking's law the distribution of this ratio converges, and the limit law is the same for all these rows. In Case U it is the unit mass at infinity; in Case R it has a density on (0,∞). The same holds for the k-th return. The Theorem 2 of version 1, on means over all rows, is a corollary.
- **If Case R holds (Theorems 3 and 5, Proposition 4).** First repeats occur at every large height with positive probability, without a gap; the number of repeats grows at the largest possible rate or the heights have a heavy tail; and there are repeats whose surroundings agree on at most two letters. In both cases no infinite type repeats inside a piece of height at most 6 (finite computation).
- **Theorem 6 (no case assumed).** The word between a place and its next copy is recent: the height at which the copy is met exceeds the height at which the word can first occur by more than 15 with probability below 0.04, uniformly in the depth.
- **Proposition 7.** If every column fixed by a word has infinitely many places at which the other choice is excluded, then Case U holds. Whether this is so is open.

**Not claimed:** which case holds; the limit law in Case R in numbers, or convergence without the logarithmic mean; a balanced ergodic law; ergodicity of Dekking's law; anything about the frequency of 2s in the Kolakoski sequence K.

**Reading status:** version 1 was read in full by one independent blind AI referee. Theorem 2 and Section 3 are new in version 2; they were read in full by one independent blind AI referee, whose one small correction has not been read again; see the status paragraph of `NOTE.md`.

`./check.sh` (about 5 seconds, Python 3, standard library) reruns the two finite computations and tests the other statements on small cases.
