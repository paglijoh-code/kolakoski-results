# measures/one-ray

`NOTE.md` studies balance (equally many 1s and 2s, asymptotically) along one fixed infinite tower of the Kolakoski recursion: start from a 2 and expand run lengths for ever, with the colours chosen by one infinite bit string (a ray). The Kolakoski sequence K, without its first letter, is the tower of the constant ray. The note proves:
- **every fixed ray:** if the full rows are balanced on every fixed ray, the longest and the shortest expansions of a 2 grow at the same rate 3/2; each extreme rate is realised by a single ray;
- **a generic ray (conditional):** if every 2 reaches every finite phase type among its descendants, and the ratios shortest/longest have a divergent sum, a residual set of rays realises every ergodic law of the smooth hull along rows; balance on every fixed ray is then equivalent to uniform balance of smooth words;
- **almost every ray:** under the length-weighted law on rays, the bias of every prefix that makes up at least a fixed positive proportion of a row approaches the bias of the whole row, uniformly over these prefixes; the upper and lower limits of the row bias are two constants ±a_*;
- **what is known about a_*:** it is 0 if the length-weighted law is absolutely continuous with respect to fair coin tossing; under equal growth rates, for almost every ray, the row biases tend to 0 outside a set of heights of density zero. Over the alphabet {1, 3} the prefix statement also holds and the constant is positive, so the method alone cannot give a_* = 0;
- **K's own rows:** if the two extreme rates agree, Keane's conjecture is equivalent to the prefix statement on K's rows.

Nothing here proves Keane's conjecture or Dekking's conjecture. The almost-sure results do not cover K: its ray has mass zero. "Every smooth word is a factor of K" and "the smooth hull is uniquely ergodic" are different statements; the note keeps them apart.

`check.sh` runs `code/checks.py` (exact arithmetic, standard library, a few seconds). It checks finite cases of the identities and prints the two small tables quoted in the note. No proof step depends on it.

Prior art: extremal trajectories for submultiplicative growth (Morris; Hare, Morris and Sidorov); almost-sure frequencies for random substitutions (Gohlke and Spindeler) and for K-like sequences with random colours (Boisson, Jamet and Marcovici). Yu's independent run flips give another random model, with new randomness at every run. The note says what is new and which preprints we have not read.
