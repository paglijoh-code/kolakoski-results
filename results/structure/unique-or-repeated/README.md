# structure/unique-or-repeated

`NOTE.md`: expand a row over {1,2} again and again (each letter becomes a run of that length; the first letter of each new row is free). The *infinite type* of a place is its letter with the first letters of the pieces below it in all later rows. Does the infinite type of a typical place (Dekking's law, seen from far below) occur again in its row?

- **Proposition 1 (zero–one law).** Either almost every infinite type occurs once in its row (Case U), or almost every one occurs infinitely often on both sides (Case R). Which case holds is open.
- **Theorem 2.** The same alternative in terms of windows, without columns: in Case R typical windows of length n return within Cn places, in a logarithmic mean over n; in Case U they do not, for any C.
- **If Case R holds (Theorems 3 and 5, Proposition 4).** First repeats occur at every large height with positive probability, without a gap; the number of repeats grows at the largest possible rate or the heights have a heavy tail; and there are repeats whose surroundings agree on at most two letters. In both cases no infinite type repeats inside a piece of height at most 6 (finite computation).
- **Theorem 6 (no case assumed).** The word between a place and its next copy is recent: the height at which the copy is met exceeds the height at which the word can first occur by more than 15 with probability below 0.04, uniformly in the depth.
- **Proposition 7.** If every column fixed by a word has infinitely many places at which the other choice is excluded, then Case U holds. Whether this is so is open.

**Not claimed:** which case holds; a balanced ergodic law; ergodicity of Dekking's law; anything about the frequency of 2s in the Kolakoski sequence K.

**Reading status:** read in full by one independent blind AI referee; see the status paragraph of `NOTE.md`.

`./check.sh` (about 5 seconds, Python 3, standard library) reruns the two finite computations and tests the other statements on small cases.
