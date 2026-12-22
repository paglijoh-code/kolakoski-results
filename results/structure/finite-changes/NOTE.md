# Finite changes in the two-sided smooth shift

**Author:** Johnny Paglino

**Abstract.** Let X be the set of two-sided words over {1,2} whose run-length word, and every iterated run-length word, is again a two-sided word over {1,2} (the *smooth*, or C^∞, two-sided words). We determine every pair of distinct words in X that differ at only finitely many sites. Up to a common translation and swapping the two words there are exactly **128** such pairs. Every difference set lies in an interval of 25 consecutive sites and has at most 9 elements; both bounds are attained. If the right tails are allowed to agree after an independent shift, there are exactly 272 pairs, and the shift is 0, 1, 2, 4, 5 or 7. A finite version holds for factors of the Kolakoski sequence K itself, with no hypothesis: if AuB and AvB are both factors of K, the centres u and v differ in their first and in their last letters, and both flanks A and B are long enough (an explicit length depending on max(|u|,|v|)), then (u, v) is on the same finite list. For example, K has no two factors that agree on 2047 letters on each side of an aligned difference spanning exactly 26 letters. Finally, if K is morphic, its two-sided hull contains at most three of the 128 pairs, so finding any other one in the two-sided hull of K would prove that K is not morphic. We do not show that it contains any.

**Status.** Proved, with a finite enumeration by computer (§§3–5). The argument was refereed blind, and the referee's presentation repairs are included. Two programs reproduce the finite enumeration and the finite-flank recursion. A third program, written by the referee independently of the proof, lists all pairs of central words with equal flanks by brute force over smooth words and finds exactly the predicted pairs for flank 40 and centres up to 14 (rerun by `check.sh`) and for flank 90 and centres up to 27 (referee's run).

**Prior art.**
- The smooth (C^∞) words were introduced by Dekking [D]; their counting goes back to Weakley [W].
- Mitchell, Walton and Whittaker [MWW] study the full two-sided Kolakoski shift: self-similarity, chain mixing, gluing of smooth words and balanced smooth words. We saw no statement there about pairs that differ at finitely many sites (the paper was read in full earlier for a different question; it was not searched again for this one).
- For primitive substitution shifts it is well known that there are only finitely many asymptotic orbits up to shift. X is not known to be such a shift, and K is not known to be morphic.
- Our search was web-based (arXiv, general search); no database search was done. We did not find the list of 128 pairs, or the finite-flank theorem for K, in the literature.

**Disclosure.** This result was discovered with AI research tools, directed by the author. The proof was checked by an independent blind AI referee and all computations were rerun.

---

## 1. Statements

Words in X are two-sided; derivatives (run-length words) are defined up to a choice of origin. "Pair" means an unordered pair {x, y} of distinct elements of X, taken up to translating both words together.

**Theorem A (equal alignment).** There are exactly 128 pairs {x, y} in X with x_i = y_i for all but finitely many i. For each of them the set {i : x_i ≠ y_i} lies in an interval of 25 consecutive sites and has at most 9 elements; both bounds are attained. On that interval the numbers of 2s in x and y differ by at most one. Exactly four of the 128 pairs change a single letter; in all four the central strings are 1 / 2; the four pairs differ from one another only in their common flanks.

**Theorem A′ (independent tail offsets).** Call x and y *bi-asymptotic* if, after translating y, x and y agree on a left tail, and after a possibly different translation they agree on a right tail. Up to common translation after aligning the left tails, there are exactly 272 unordered pairs of distinct bi-asymptotic shift orbits. The absolute difference ("lag") of the two right translations is distributed as

| lag | 0 | 1 | 2 | 4 | 5 | 7 |
|---|---|---|---|---|---|---|
| pairs | 128 | 128 | 4 | 4 | 4 | 4 |

The counted objects are pairs of complete infinite words, not just their central strings.

**Theorem B (finite flanks in K).** Define
- b₀ = 9, b_{j+1} = b_j + ⌊b_j/3⌋ − 2;
- f₁ = 2, f_{j+1} = 3 + 2(f_j − 1) − ⌊(f_j − 1)/3⌋.

Suppose AuB and AvB are both factors of K (or both factors of words in X; they need not come from the same word). Suppose u and v are nonempty, differ in their first letters and differ in their last letters. Put d = max(|u|, |v|), and let h be the least positive integer with b_h > d. If |A| ≥ f_{h+5} and |B| ≥ f_{h+5}, then (u, v) is the pair of trimmed central strings of one of the bi-asymptotic pairs of Theorem A′ (one of the 520 ordered records of `code/surgery.py` with both lengths positive).

In particular d ≤ 36 and ||u| − |v|| ∈ {0, 1, 2, 4, 5, 7}. If |u| = |v| then d ≤ 25, u and v differ in at most 9 places, and their numbers of 2s differ by at most one. The flank lengths f_{h+5} are far from sharp (Section 6).

**Corollary C (morphic case).** Let Y be the two-sided hull of K. Suppose K has a parity lock (equivalently, by [L], K is morphic). Then the only pairs of Theorem A that can occur in Y are those with central strings

    122 / 221,    11212 / 21211,    12112 / 21121,

and the only other bi-asymptotic pairs that can occur in Y have lag 2 and central strings 212 / 11221 or 212 / 12211. So a single pair of Theorem A′ outside these five would prove that K is not morphic. We do not show that Y contains any pair of Theorem A′.

## 2. Canonical cuts and the update rule

**No periodic tails.** No word of X has an ultimately periodic one-sided tail. A constant tail is an infinite run. Otherwise take such a tail of least period among all examples. If its period word alternates everywhere, its derivative tail is all 1s, whose derivative is an infinite run. Otherwise the number of runs in one period is a strictly smaller period of the derivative tail. Consequently the alignment of two agreeing tails is unique.

**Cuts.** Align x and y on their common left tail and put the first mismatch at site 0. A *cut* j is the place just before site j. Let a and b be the cuts where the maximal right agreement begins: x[a:] = y[b:] and x_{a−1} ≠ y_{b−1}. The cuts a, b may be ≤ 0 when the two agreements overlap. When a, b > 0 put u = x[0:a], v = y[0:b]. Then u and v differ in their first letters and in their last letters.

**Derivatives.** A bi-asymptotic pair differentiates to a bi-asymptotic pair: far along each common tail the complete runs agree after aligning them. The two derivatives are distinct: with the inherited left alignment, equal derivatives and a common left tail would give x = y.

**Expansion.** Let E_c be the run expansion that gives the run at the left mismatch the letter 1 + c, c ∈ {0, 1}. The same c serves both rows because of the common left tail: the first unequal lengths are lengths of runs that start together with the same letter. At the right agreement the colours must also match, so a ≡ b (mod 2). Conversely, if a ≡ b (mod 2), either common c preserves both agreements, and expansion gives smooth rows, since their derivatives are the input rows.

**Update.** At the left end the first differing output site is one past the common run start, since run lengths 1 and 2 differ by one. At the right end the agreement extends back by exactly one site into the last unequal runs: the two runs just before the common tail have the same colour and lengths 1 and 2. Write P_x(a) = x₀ + … + x_{a−1} for a > 0 and P_x(a) = −(x_a + … + x_{−1}) for a ≤ 0. Then the new signed lengths are

    a′ = P_x(a) − 2,    b′ = P_y(b) − 2,                                   (1)

and when both new lengths are positive (then a, b > 0 as well) the new central strings are

    (trim E_c(u), trim E_c(v)),                                            (2)

where trim deletes one letter at each end. Neither end of the argument uses the sign of a. For a ≤ 0, (1) gives a′ ≤ a − 2.

## 3. The finite graph

Index the pair at time 0 and its successive derivatives at times −1, −2, …; going forward in time is expansion.

**Remote ancestors are short.** If n ≥ 9 then the trimmed expansion has length ≥ n + ⌊n/3⌋ − 2 ≥ n + 1, because a word with no triple has at least ⌊n/3⌋ letters equal to 2. So a length ≥ 9 at a remote time would grow at least by one per step all the way to time 0. A length ≤ 0 decreases by at least 2 per step, by (1). Hence at all sufficiently remote times both lengths lie in [1, 8].

**The graph.** Take as vertices all ordered pairs (u, v) of nonempty words of length ≤ 8 with no 111 or 222, different first letters, different last letters and |u| ≡ |v| (mod 2). There are 4006. Draw the edges (2), for either c, that stay on the list. Repeatedly delete vertices with no predecessor or no successor. Ten vertices remain (the *core*); each has exactly one core successor, and they form disjoint cycles. The arrow label is c:

    11212 / 21211   0   21121 / 12112
    11221 / 212     1   12211 / 212
    12112 / 21121   1   11212 / 21211
    122   / 221     0   221   / 122
    12211 / 212     1   11221 / 212
    21121 / 12112   1   21211 / 11212
    212   / 11221   1   212   / 12211
    212   / 12211   1   212   / 11221
    21211 / 11212   0   12112 / 21121
    221   / 122     0   122   / 221

**The walk is eventually in the core.** The ancestral walk of a pair, read toward the remote past, visits some vertex infinitely often. Every vertex visited infinitely often lies on a closed walk and so survives the pruning; the vertices visited finitely often occur only at finitely many times. So there is a last time t₀ such that every state at time ≤ t₀ is in the core. If t₀ = 0, the pair is itself a core state and the exit path is empty. Otherwise the step after t₀ uses the colour that leaves the cycle, and each later step uses either colour.

**Exits.** `code/surgery.py` enumerates exactly this tree, with exact string expansion and no size cutoff, stopping when the parities of the two lengths differ. It checks that no exit re-enters the core and that every state with equal parity has both lengths positive. The tree is finite: every path stops within 10 steps of t₀, counting the exit. This is the mixed-parity obstruction. (The negative branch of (1) is never reached on these paths: all 24 records with a nonpositive length have odd lag and are terminal. It is needed only for the length argument above.)

## 4. Existence and counting

**Existence and uniqueness.** Each core state has a unique infinite ancestral history inside the core. Take its central strings at time −T and expand them T times with the recorded colours, keeping both cuts. One step from the time −T−1 seed gives the time −T seed with one more common letter on each side, and every common flank of length m becomes one of length ≥ m + 1. So the words are nested, cover arbitrarily long intervals on both sides, and converge to two bi-infinite words. Each limit is the exact expansion of the limit one level up, at every depth, so both are in X. The differing first and last letters certify that the common flanks are maximal. The history determines the pair. Every finite exit path is realised by expanding these words; the result is smooth whether or not equal parity allows a further simultaneous expansion.

**Counting.** Ordered, left-normalised pairs correspond one-to-one to records (last core state, exit path). The derivative recovers the parent pair, and the letter of the run starting one site before the first mismatch recovers c. There are 544 ordered records, 256 of lag 0. Swapping the two words acts freely: x ≠ y, and a pair of distinct orbits has a unique left alignment. This gives 272 and 128 unordered pairs. The lags, the 25-site span, the 9-site bound, the change of at most one in the number of 2s, the four single-letter pairs, and the range −1 to 36 of the signed lengths are read off the output of `code/surgery.py`. Witnesses (core seed, then exit colours):
- span 25: seed 12112 / 21121, colours 010101100, central strings 2212112212211211212212112 / 1221211212211211212212211 (7 differences);
- 9 differences: seed 12112 / 21121, colours 01011000, central strings 221121121221221121 / 122122121122122112.

## 5. Proof of Theorem B and Corollary C

**One decoding step.** Place the first differing sites at 0 and the right flanks at a = |u|, b = |v|. With at least two common letters on each side, the run through site −1 starts at −1 in both words: exactly one word continues the letter at −1 into site 0, and an earlier start would give a triple in that word. Similarly the runs through a and through b end there. Decoding the complete runs on [−1, a] and on [−1, b] gives two strings with different first letters, different last letters and lengths of equal parity, which expand and trim back to u and v. This is the update (1)–(2).

**Flank bookkeeping.** Of a common flank of length m, one site is used by the central decoding, and at the far end at most one site lies in a run cut by the boundary. So at least m − 2 sites lie in common complete runs. A string of j consecutive run lengths with no triple sums to at most 2j − ⌊j/3⌋, which increases with j. Hence a flank of length f_{i+1} leaves at least f_i decoded common letters, and a flank of length f_n pays for n decodings (f₁ = 2 is what the last one needs). If both words are factors of K, the decoded words are again factors of K; this holds at the beginning of the one-sided K as well.

**Depth.** With flanks f_{h+5} we obtain states at heights 0, 1, …, h+5. A length ≥ 9 at height ≥ h would give a length ≥ b_h > d at height 0. So the six states at heights h, …, h+5 lie on the 4006-vertex list and form a walk of five edges. Outside the core there is no walk of five edges: `code/collars.py` finds the core again by four-step returns and prints the sets of endpoints of k-edge walks avoiding it, of sizes 3996, 786, 194, 68, 16, 0 for k = 0, …, 5. So one of the six states is in the core. Applying the colours that actually occur to its infinite pair gives a record of Theorem A′ whose central strings are u and v. The numerical consequences are read off the records. For d = 26 one gets h = 8 and f₁₃ = 2047.

**Corollary C.** Suppose every factor of K of length H occurs at cuts of only one parity. Then every two-sided word in Y has an expansion in Y whose colour at each cut is fixed by the next H letters. For a bi-asymptotic pair in Y the windows agree far to the left and far to the right, so the two expansions keep both agreements and pass the parity test at every depth. Every exit from the core fails it within 10 steps. So the pair is itself a core state. The six ordered lag-0 core states give the three listed pairs, and the four ordered lag-2 core states give the two listed lag-2 pairs. The same argument applies to two factors of K whose flanks are at least max(H, f_{h+5}): each expansion lengthens both flanks, so the lock keeps applying.

## 6. Remarks and limits

- **Sharpness of the flanks.** f_{h+5} is not a threshold. The brute force in `code/brute.py` shows that flank 90 already suffices for all d ≤ 27 (Theorem B asks for 2047), while flank 30 does not suffice: there are 912 extra pairs, with d from 19 to 37 (for example 1121221 / 2121122122112112122, lag 12, occurs with common flanks of 30).
- **Nearly linear flanks for K.** Using a uniform interval bound for sums of factors of K (each length-r factor has letter sum between 1.499925r − C₀ and 1.500075r + C₀; this computer-assisted, refereed bound is in the project's working notes and is not part of this release), flanks of length C·d^θ with θ = log 1.500075 / log 1.499925 < 1.000247 suffice. The constant C is not effective. The explicit recursion of Theorem B has exponent log(5/3)/log(4/3) ≈ 1.7757.
- **Control.** On the alphabet {1, 3} the analogous statement fails: the pair 113 / 311 has bi-infinite smooth completions whose central strings grow without bound (lengths 3, 3, 5, 9, 15, 25, 41, 67, …). There a word of length ≥ 9 contains at least two 3s, so the gain after trimming is at least two, and the parity of the length never changes, so no exit ever loses compatibility.
- **Scope.** The theorems control two tails of exact agreement. They say nothing about infinitely many dispersed changes, nothing about density, and they do not place any specific pair in the hull of K.

## 7. Computation

All programs are Python 3 with the standard library only.
- `code/surgery.py` builds the 4006-vertex graph, prunes it to the core, enumerates every exit, and prints the counts of Theorems A and A′ and the two witnesses. It also runs the {1,3} control. About 1 second.
- `code/collars.py` recomputes the core by four-step returns, prints the transient set sizes, and tabulates h, h+5 and f_{h+5} for several d, and the two exponents of Section 6. About 1 second.
- `code/brute.py N L` (written by the referee, independent of the proof) enumerates all smooth words of length up to 2N + L, groups the central strings by their pair of flanks of length N, and compares the pairs found with the records of `surgery.py`. `check.sh` runs N = 40, L = 14 (192 pairs found, 192 predicted, none missing, none extra; about 7 seconds). The referee also ran N = 90, L = 27 (448 = 448, about 6.5 minutes), which covers every equal-length pair.

`check.sh` compares all three outputs with the files in `expected/`.

## References
- [D] F. M. Dekking, On the structure of self-generating sequences, Séminaire de Théorie des Nombres de Bordeaux, 1980–81, exposé 31.
- [L] J. Paglino, Parity lock is equivalent to morphicity for the Kolakoski word, this repository, [results/structure/parity-lock-morphicity](../parity-lock-morphicity/NOTE.md).
- [MWW] A. C. Mitchell, J. J. Walton, M. F. Whittaker, Self-similarity and chain mixing of the full Kolakoski shift, arXiv:2611.06878.
- [W] W. D. Weakley, On the number of C^∞-words of each length, J. Combin. Theory Ser. A 51 (1989), 55–62.
