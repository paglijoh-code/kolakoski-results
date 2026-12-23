# Finite changes in the two-sided smooth shift

**Author:** Johnny Paglino

**Version 2** (2026-12-22). Sections 6, 7 and 8 are new; see `CHANGELOG.md`. Version 2.1 (2026-12-23): one reference is updated.

**Abstract.** Let X be the set of two-sided words over {1,2} whose run-length word, and every iterated run-length word, is again a two-sided word over {1,2} (the *smooth*, or C^∞, two-sided words). We determine every pair of distinct words in X that differ at only finitely many sites. Up to a common translation and swapping the two words there are exactly **128** such pairs. Every difference set lies in an interval of 25 consecutive sites and has at most 9 elements; both bounds are attained. If the right tails are allowed to agree after an independent shift, there are exactly 272 pairs, and the shift is 0, 1, 2, 4, 5 or 7. A finite version holds for factors of the Kolakoski sequence K itself, with no hypothesis: if AuB and AvB are both factors of K, the centres u and v differ in their first and in their last letters, and both flanks A and B are long enough (an explicit length depending on max(|u|,|v|)), then (u, v) is on the same finite list. For example, K has no two factors that agree on 2047 letters on each side of an aligned difference spanning exactly 26 letters. Finally, if K is morphic, its two-sided hull contains at most three of the 128 pairs, so finding any other one in the two-sided hull of K would prove that K is not morphic. We do not show that it contains any.

Version 2 adds two results. *First*, the 128 pairs are as easy to tell apart as possible: for every n ≥ 46, all windows of length n that meet the interval of differences are pairwise different words, in both sequences together, and 46 is best possible. *Second*, we ask whether in the finite version flanks of length C·max(|u|,|v|) are enough, with one constant C. We prove this when u and v differ in a bounded number of places (for long centres, with C = 10, whatever the bound), or when the differences are isolated. In general we prove it only under the hypothesis that the longest and the shortest n-fold run-length expansions of the letter 2 have a bounded length ratio. **That hypothesis is an open problem, and so is the general statement.**

**Status.** Proved, with finite computations by computer.
- *Theorems A, A′, B and Corollary C* (version 1) rest on a finite enumeration (§§3–5). The argument was refereed blind, and the referee's presentation repairs are included. Two programs reproduce the finite enumeration and the finite-flank recursion. A third program, written by the referee independently of the proof, lists all pairs of central words with equal flanks by brute force over smooth words and finds exactly the predicted pairs for flank 40 and centres up to 14 (rerun by `check.sh`) and for flank 90 and centres up to 27 (referee's run).
- *Theorems D, E, F and Corollary G* are **added in version 2**. Two independent readers, one for §6 and one for §§7–8, checked the proofs and recomputed the finite facts with their own programs. Another referee then read the whole text of version 2 blind, checked every proof, and recomputed the example of Theorem D(b) and the length ratios used in Theorem E(c). All repairs are applied.
- *Theorem E is conditional where it speaks of a linear bound*: the linear bound in E(a) assumes a bounded length ratio, which is open.

**Prior art.**
- The smooth (C^∞) words were introduced by Dekking [D]; their counting goes back to Weakley [W].
- Mitchell, Walton and Whittaker [MWW] study the full two-sided Kolakoski shift: self-similarity, chain mixing, gluing of smooth words and balanced smooth words. We saw no statement there about pairs that differ at finitely many sites.
- For primitive substitution shifts it is well known that there are only finitely many asymptotic orbits up to shift. X is not known to be such a shift, and K is not known to be morphic.
- *Repeats (used in §6).* Carpi [C] proved that for every k only finitely many smooth words uzu have 1 ≤ |z| ≤ k, and that smooth words contain finitely many squares and no cubes. We could not open [C] and quote the report in [FF, §1]. So the content of Lemma 2, without the constant 28, is his. The decoding step of Lemma 1 is the usual one for squares and repeats of smooth words; see also [MR, §5.1]. Carpi and D'Alonzo [CD] have a linear lower bound for the least gap of a repeat, again reported in [FF, §6]; we could not open it. It concerns two occurrences of one word, not two words between equal flanks, and it is not used here.
- *Asymptotic pairs.* Barbieri, Labbé and Starosta [BLS] characterise the asymptotic pairs for which every word occurs equally often in both sequences, that is, d_n = 0 for all n in the notation of §1.2. It follows from their theorem that no pair in X is of this kind; see the end of §6.3.
- Our searches were web-based (arXiv, general search); no database search was done. We did not find the list of 128 pairs, the finite-flank theorem for K, an exact count of the windows that tell an asymptotic pair apart, or a linear bound for the flanks of a replacement in smooth words.

**Disclosure.** This result was discovered with AI research tools, directed by the author. The proofs were checked by independent AI referees and all computations were rerun.

---

## 1. Statements

### 1.1 Results of version 1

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

In particular d ≤ 36 and ||u| − |v|| ∈ {0, 1, 2, 4, 5, 7}. If |u| = |v| then d ≤ 25, u and v differ in at most 9 places, and their numbers of 2s differ by at most one. The flank lengths f_{h+5} are far from sharp (Section 9).

**Corollary C (morphic case).** Let Y be the two-sided hull of K. Suppose K has a parity lock (equivalently, by [L], K is morphic). Then the only pairs of Theorem A that can occur in Y are those with central strings

    122 / 221,    11212 / 21211,    12112 / 21121,

and the only other bi-asymptotic pairs that can occur in Y have lag 2 and central strings 212 / 11221 or 212 / 12211. So a single pair of Theorem A′ outside these five would prove that K is not morphic. We do not show that Y contains any pair of Theorem A′.

### 1.2 Results added in version 2

A finite word is *smooth* if it is a factor of a word of X. Equivalently, it can be differentiated again and again without leaving {1,2}, where in each step an end run of length 1 is dropped. (One direction is clear. For the other use induction on the length: the derivative of w is empty or a factor of some y ∈ X, and the expansion of y with the right colour contains w, because a dropped end letter is covered by the neighbouring run. See also [CH, Theorem 1.30].) All factors of K are smooth.

**The windows around a finite change.** Let x ≠ y in X agree off a finite set, let the first and the last site of difference be 0 and e, and let s = e + 1 ≤ 25 be the *span*. For a word w of length n put

    d_n(w) = Σ_{i∈ℤ} ( 1{x[i,i+n) = w} − 1{y[i,i+n) = w} ).

Only the n+s−1 starts i ∈ I_n = [−n+1, e] can contribute; at every other start the two windows are the same word.

**Theorem D.** *Let x ≠ y in X agree off a finite set, with span s.*
- *(a) For every n ≥ 46 the 2(n+s−1) windows x[i,i+n), y[i,i+n), i ∈ I_n, are pairwise different words. So exactly n+s−1 words have d_n = 1, exactly n+s−1 have d_n = −1, and all others have d_n = 0.*
- *(b) 46 is best possible. At n = 45 the statement fails for exactly 4 of the 128 pairs. They form one orbit under the exchange 1 ↔ 2 and reversal and have span 18; one of them has central strings 112212112122112112 / 212211212212211211. For each of the four, exactly one window of x equals one window of y (for the pair shown, the window of x with start 1 and the window of y with start −26), so there are 61 words of each sign instead of 62.*
- *(c) For n ≥ 14 every pair has at least n−2 words with d_n = 1 and at least n−2 with d_n = −1; for n ≥ 31 at least n of each. For each n ≤ 10 some pair has no word with d_n = 1 or none with d_n = −1.*

The number n+s−1 is the largest conceivable, since only that many windows of each sequence can contribute.

**How long must the flanks be?** A *replacement* is a pair of smooth words AuB, AvB with u, v nonempty, different first letters and different last letters. Put d = max(|u|,|v|). It is *listed* if (u, v) is the pair of trimmed central strings of one of the bi-asymptotic pairs of Theorem A′ (if |u| = |v|: of one of the 128 pairs of Theorem A), and otherwise *unlisted*. Listed replacements have d ≤ 36, and d ≤ 25 if |u| = |v|. Theorem B says that min(|A|,|B|) < f_{h+5} for unlisted ones, a bound of order d^{1.7757}.

> **Question (linear buffer).** Is there a constant C such that min(|A|,|B|) < C·s for every unlisted replacement with |u| = |v| = s?

This is open. For n ≥ 0 let ℓ₊(n) and ℓ₋(n) be the largest and the least length of an n-fold run-length expansion of the one-letter word 2, over all choices of the n colours, and let ρ(n) = ℓ₊(n)/ℓ₋(n). The statement

> **(BR)** sup_n ρ(n) < ∞

is called *bounded length ratio*. **It is an open problem** [ZO, §10; Theorem 13 there gives equivalent forms]. It would follow from Weakley's conjecture on the lengths of bispecial smooth words ([CH, Conjecture 1.24], [ZO, §10]), which is also open.

**Theorem E (the flanks against the length ratio).** *Let AuB, AvB be an unlisted replacement. Then there is an n, either n = 0 or with b_n ≤ d and ℓ₋(n) ≤ d, such that*

    min(|A|,|B|) ≤ 98·ρ(n)·d.

*Consequently:*
- *(a)* **(conditional)** *If (BR) holds, the answer to the Question is yes, with C = 99·sup_n ρ(n). Then also min(|A|,|B|) < C·d for all unlisted replacements, with |u| = |v| or not.*
- *(b) If |u| = |v| = s and min(|A|,|B|) ≥ C·s with C > 98 for an unlisted replacement, then ρ(n) ≥ C/98 for some n ≥ 1 with b_n ≤ s. So a negative answer to the Question would refute (BR).*
- *(c) If d < 2.7·10⁵ then min(|A|,|B|) ≤ 403·d. This uses the computed values of ρ(n) for n ≤ 33 from [ZO, §10].*
- *(d) There is a C′ with min(|A|,|B|) ≤ C′·d^θ, for θ = log 1.50008/log 1.49992 < 1.00027 with the computer-assisted bound (9.0) of [ZO], which rests on the preprint [CH, Proposition 5.1]; and for θ = 1.26 with the letter-frequency bound proved by hand in [ZO, Lemma 9.2]. We give no value of C′.*
- *(e) Weaker bounds on ρ transfer: ρ(n) = O(n) would give min(|A|,|B|) = O(d·log d).*

We do not know whether a positive answer to the Question implies (BR).

**Theorems without a length ratio.** Put

    φ(k) = 2 + 2k − ⌊k/3⌋,   H(d) = max(h(d)+5, 10),   T(d) = φ^{H(d)}(44) + 1,

where h(d) is the least h ≥ 1 with b_h > d and φ^H is the H-fold iterate. For example T(9) = 7872 and T(36) = 101268.

**Theorem F (isolated differences).** *Let AuB, AvB be a replacement with*

    u = a₁M₁a₂M₂…M_{k−1}a_k,   v = b₁M₁b₂M₂…M_{k−1}b_k,   k ≥ 2,

*where for every i the words a_i, b_i are nonempty, of length ≤ δ, with different first letters and different last letters, and |M_i| ≥ T(δ). Then*

    |A| ≤ 10·|M₁|   or   |B| ≤ 10·|M_{k−1}|.

*The lengths |a_i| and |b_i| may differ. If all a_i, b_i are single letters, T(δ) may be replaced by 1018 and the factor 10 by 2.*

The constants do not depend on the number k of clusters.

**Corollary G (boundedly many differences).** *Let r ≥ 1, τ₀ = 1, τ_{i+1} = T((r−1)τ_i+1) + 1 and s_r = (r−1)τ_{r−1}+1. Let AuB, AvB be an unlisted replacement with |u| = |v| = s, where u and v differ in at most r places.*
- *If s > s_r, then min(|A|,|B|) < 10·s.*
- *If s ≤ s_r, then min(|A|,|B|) < T(s_r).*

So for each fixed number of differences the answer to the Question is yes for long centres, with a constant that does not depend on r. The threshold s_r grows very fast with r and is not optimised.

### 1.3 What is conditional, and what this says about K

| statement | conditional? | computer input |
|---|---|---|
| A, A′, B | no | the finite graph and its exits (§3) |
| C | on K being morphic | the same |
| D | no | Theorem A; Lemma 2(b); one evaluation at n = 46 (and at n ≤ 45 for (b), (c)) |
| E, main inequality, (b), (e) | no | Theorems A′ and B |
| **E(a): a linear bound for all unlisted replacements** | **on (BR), an open problem** | the same |
| E(c), E(d) | no | in addition the inputs named there |
| F, G | no | Theorems A′ and B; Lemmas 7 and 8 |

*What holds for K.* Factors of K are smooth words. So Theorems B, E, F and Corollary G hold for any two factors AuB and AvB of K, which may occur anywhere in K. Nothing better is proved for K than for all smooth words.

*What is not known for K.* Theorems A, A′ and D are about pairs of two-sided words in X. We do not know whether any of these pairs lies in the two-sided hull of K. None of the results says that a given word or replacement occurs in K, and none says anything about the density of 2s in K, about its recurrence, or about whether every smooth word occurs in K. A negative answer to the Question would refute (BR), but it would decide none of these.

*Laws.* Nothing here is probabilistic. No site, cut or ancestor of K or of a smooth word is sampled, and all bounds are worst-case statements about every pair, or every replacement, of the kind named. Counts are plain counts. An average appears once, in the proof of E(c): the average of the length of an expansion over all 2ⁿ choices of colours, each choice counted once. It is used only to locate the maximum over colours and is not transferred to any other law. The letter-frequency bounds used in E(d) hold for every smooth word, up to an additive constant.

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

## 6. The windows around a finite change (added in version 2)

### 6.1 Repeats and their decoding

S(w) denotes the sum of the letters of w. A word of length k without 111 has at least ⌊k/3⌋ letters 2, and one without 222 has at least ⌊k/3⌋ letters 1. So

    k + ⌊k/3⌋ ≤ S(w) ≤ 2k − ⌊k/3⌋   for smooth w of length k.                                    (6.1)

Let x ∈ X. A *repeat* of length m ≥ 1 and distance p ≥ 1 in x is an interval [a, a+m) with x_t = x_{t+p} for a ≤ t < a+m. Its *gap* is g = p − m. The gap can have any sign; g ≤ 0 means that the two occurrences touch or overlap. The repeat is *maximal* if x_{a−1} ≠ x_{a−1+p} and x_{a+m} ≠ x_{a+m+p}. Since x has no ultimately periodic tail (§2), every repeat extends to a maximal repeat with the same distance. The length does not decrease and the gap does not increase.

**Lemma 1 (decoding a repeat).** *Let (a, p, m) be a maximal repeat of x ∈ X with m ≥ 3, and let y be the run-length word of x. Then y has a maximal repeat (a′, p′, m′) with m′ ≥ 1 and p′ even, and*

    m = S(w′) + 2 with w′ = y[a′, a′+m′),    p = S(y[a′, a′+p′)).

*Put g = p − m and g′ = p′ − m′. If g′ ≥ 1, then g = S(z′) − 2 with z′ = y[a′+m′, a′+p′), a word of length g′. If g′ = 0, then g = −2. If g′ < 0, then g ≤ −3.*

*Proof.* Put b = a + p and w = x[a, a+m). The letters x_{a−1} and x_{b−1} differ, so one of them equals the first letter of w. If w began with two equal letters, x would contain a triple. So x_{a+1} ≠ x_a and x_{b+1} ≠ x_b. In the same way the last letter of w differs from the one before it. As m ≥ 3, the interval [a+1, a+m−1) is nonempty. It is a union of complete runs of x, and so is its translate by p, with the same run lengths w′. Let these be the runs with indices [a′, a′+m′) and [b′, b′+m′), and p′ = b′ − a′ > 0. The runs a′ and b′ have the same letter, so p′ is even. Adding run lengths gives the two formulas; the runs a′ and b′ start at a+1 and b+1.

The run a′−1 ends at a and the run b′−1 ends at b. One of them continues to the left and has length 2, the other has length 1. So y_{a′−1} ≠ y_{b′−1}. In the same way the runs a′+m′ and b′+m′, which start at a+m−1 and b+m−1, have lengths 1 and 2 in some order. So the repeat of y is maximal.

Finally g = S(y[a′, b′)) − S(y[a′, a′+m′)) − 2. This is S(z′) − 2 if g′ ≥ 1, it is −2 if g′ = 0, and it is −S(y[b′, a′+m′)) − 2 ≤ −3 if g′ < 0. ∎

**Lemma 2 (no long repeat of small gap).** *(a) Every maximal repeat of gap ≤ 24 in a word of X is obtained from a maximal repeat of length 1 or 2 and gap ≤ 24 by finitely many run-length expansions, in which all distances except the last are even and all gaps are ≤ 24. (b) No word of X contains a repeat of length ≥ 29 and gap ≤ 24. The number 28 is attained, with distance 27.*

*Proof.* (a) Decode by Lemma 1 as long as the length is at least 3. The length drops by at least 2 in each step, since S(w′) ≥ m′, so this stops at length 1 or 2. All distances after the first decoding are even. If a gap g′ is > 24, then by (6.1) the gap one expansion later is at least g′ + ⌊g′/3⌋ − 2 ≥ g′ > 24. So an ancestor of a repeat of gap ≤ 24 has gap ≤ 24.

(b) A repeat of gap ≤ 24 extends to a maximal one. By (a) all of these are found as follows. List the maximal repeats of length m ∈ {1, 2} and gap ≤ 24 together with one letter on each outer side. They lie in smooth words of length m + p + 2 ≤ 30, and there are 890 such words with a marked repeat. Expand them with both colours, as long as the distance is even and the gap is ≤ 24. `code/repeats.py` does this. Nothing is left after 4 expansions. One finds 159 pairs (m, p), and the largest m is 28, with p = 27. It is attained in X because a finite smooth word is a factor of a word of X. ∎

*Second computation.* `code/repeats_direct.py` lists all smooth words of length 84 and finds the maximal repeats of gap ≤ 24 inside them directly, without decoding. The 159 types are the same. The squares found have periods 1, 2, 3, 9 and 27, in agreement with the list credited to Lepistö and Carpi [S].

### 6.2 Proof of Theorem D

**Lemma 3 (one step).** *Let x, y be as in Theorem D and n ≥ 29. If the 2(n+s−1) windows of length n with starts in I_n are pairwise different, then so are the 2(n+s) windows of length n+1 with starts in I_{n+1}.*

*Proof.* I_{n+1} = [−n, e] with e ≤ 24. Two windows of x and of y with the same start contain the site 0 or the site e, since n + 1 > e. The words x and y differ at both sites, so the windows differ.

Suppose two windows of length n+1 with starts i < j in I_{n+1} are equal; they may lie in the same sequence or in different ones.
- If i ≥ −n+1, their prefixes of length n are equal windows with starts i, j ∈ I_n. This contradicts the hypothesis.
- If i = −n and j < e, their suffixes of length n are equal windows with starts i+1, j+1 ∈ I_n, again a contradiction.
- There remains i = −n, j = e. If both windows lie in the same sequence, it has a repeat of length n+1 ≥ 30, distance n+e and gap e−1. This contradicts Lemma 2(b). Otherwise let x[−n, 0] = y[e, e+n]; the other case is the same with x and y exchanged. Since x = y on [−n, 0), the word y has a repeat of length n ≥ 29, distance n+e and gap e ≤ 24. This contradicts Lemma 2(b) as well. ∎

*Proof of (a).* `code/windows.py` rebuilds the 128 pairs with their actual common flanks and compares all windows of length 46 with starts in I_46. For each pair they are pairwise different. By Lemma 3 the same holds for every n ≥ 46. At all other starts the two windows are the same word and cancel in d_n. So d_n is 1 exactly on the windows of x, −1 exactly on the windows of y, and 0 elsewhere. ∎

*Proof of (b) and (c).* These are the values of d_n for n ≤ 45 and the 128 pairs, computed by the same program; for n ≥ 46 use (a) and s ≥ 1. Extract:

| n | 10 | 12 | 14 | 20 | 28 | 29 | 30 | 31 | 40 | 44 | 45 | 46 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| least number of words of one sign, over all pairs and both signs | 0 | 6 | 14 | 20 | 27 | 27 | 29 | 31 | 40 | 44 | 45 | 46 |
| pairs that miss the maximum n+s−1 | 128 | 122 | 110 | 108 | 88 | 80 | 80 | 80 | 32 | 12 | 4 | 0 |

The program also confirms the two inequalities of (c) for every n from 14 to 140. ∎

### 6.3 What is special to the alphabet {1,2}

The following statement holds over every finite alphabet. It gives a second proof of Theorem D(a) for n ≥ 82 that needs no evaluation of the pairs: take M = 28 and s ≤ 25.

**Proposition 4.** *Let x ≠ y be two-sided words over a finite alphabet that agree off a finite set of span s. Suppose that neither contains a repeat of length > M and gap ≤ s−1. Then for every n ≥ 2M+s+1 the 2(n+s−1) windows of length n with starts in I_n are pairwise different.*

*Proof.* Put e = s−1 and let the first and the last site of difference be 0 and e.

*Same start.* A window with start in I_n contains 0 or e, because n > e. So the two windows differ.

*Same sequence, starts i < j.* If the windows were equal there would be a repeat of length n > M at distance j−i ≤ n+e−1, so of gap ≤ e−1.

*Different sequences.* Let x[i, i+n) = y[j, j+n) with j = i+p, p > 0. Then y_{t+p} = x_t for i ≤ t < i+n, and p ≤ e−i.
- If i ≤ −(M+1): for i ≤ t < 0 we have x_t = y_t, so y_{t+p} = y_t. This is a repeat in y of length −i ≥ M+1 and gap p+i ≤ e. Contradiction.
- If i ≥ −M: then p ≤ e+M. For e+1 ≤ t < i+n we have y_{t+p} = x_t = y_t. This is a repeat in y of length i+n−e−1 ≥ n−M−e−1 ≥ M+1. Shortened to length M+1 it has gap at most e+M−(M+1) = e−1. Contradiction.

The case p < 0 is the case p > 0 with x and y exchanged. ∎

So the property of {1,2} that matters is Lemma 2. Two controls show that it cannot be dropped (`code/controls.py`).
- *Sturmian words.* The two characteristic Sturmian sequences of an irrational slope differ at two adjacent sites, and d_n = 0 for all n [BLS]. (Checked for the Fibonacci pair, n ≤ 200.) They contain squares of unbounded length.
- *The alphabet {1,3}.* The pairs grown from 113 / 311 (Section 9) have unbounded span. For the one of span 177 we computed d_n = 0 for all n ≤ 283. We have not proved that d_n vanishes for all n. Over {1,3} the parity of a length never changes under expansion, so the even distances of Lemma 1 stay even for ever, and arbitrarily long squares exist [MR, Remark 3.1].

*Indistinguishable pairs.* In [BLS] an asymptotic pair is called indistinguishable if its discrepancy vanishes for every word; their discrepancy is −d_n. Their Theorem C says that every such pair of distinct sequences is, up to a shift, a substitution image of a pair of characteristic Sturmian sequences, or has periodic tails. In the first case there are infinitely many squares, in contradiction to Lemma 2(b), since a square uu is a repeat of length |u| and gap 0. In the second case §2 gives a contradiction. So it already follows from [BLS] that no pair in X is indistinguishable, that is, d_n(w) ≠ 0 for *some* n and w. Theorem D says how strongly: from n = 46 on nothing cancels.

## 7. Flanks and the length ratio (added in version 2)

For c ∈ {1,2} let c̄ = 3−c, and let ε_c(w) be the run-length expansion of w whose first run has the letter c. (On central strings ε_c is the map E_{c−1} of §2.) Recall trim from (2). From (6.1) and ⌊k/3⌋ ≥ (k−2)/3,

    (4k−2)/3 ≤ S(w) ≤ (5k+2)/3   for smooth w of length k.                                       (7.1)

### 7.1 Decoding with maximal flanks

Let AuB, AvB be a replacement. Choose x, y ∈ X containing AuB and AvB. Let A₀ be the longest common word directly to the left of the two centres and B₀ the longest common word directly to the right of them. So A is a suffix of A₀ and B a prefix of B₀. Either of A₀, B₀ may be infinite. It is enough to bound |A₀| or |B₀|.

**Lemma 5 (decoding).** *Let x, y ∈ X have centres u, v and maximal common flanks A₀, B₀ of length ≥ 2. Then the run-length words x′, y′ have centres u′, v′, again nonempty with different first and different last letters, |u′| ≡ |v′| (mod 2), and maximal common flanks A₀′, B₀′, such that, with c the last letter of A₀,*
- *u = trim ε_c(u′) and v = trim ε_c(v′);*
- *A₀ = e·F·c, where F is the expansion of A₀′ and e is one letter, the alternating continuation of F to the left. So |A₀| = S(A₀′)+2 if A₀ is finite. The mirror statement holds for B₀.*

*Suppose moreover that u = …aMa′… and v = …bMb′…, where |M| ≥ 2, the words a, b end in different letters, and a′, b′ begin with different letters. Then M = λ·F′·λ′ with letters λ, λ′ and F′ the expansion of a common word M′ of x′ and y′ (possibly empty), and |M| = S(M′)+2.*

*Proof.* Exactly one of u, v begins with c. If the letter of A₀ before the last one were c as well, that word would contain a triple. So it is c̄. Hence in both words a run starts at the last letter of A₀, and it has length 2 in one word and 1 in the other. The right ends of the centres are treated in the same way. The runs from there to the first letter of B₀ form the centres u′ and v′. The run through the last letter of A₀ and the one through the first letter of B₀ are different runs, since otherwise that run would have length ≥ 3. The first runs of u′ and v′ have the same colour, and so have the last ones; hence the parity.

At the far left end of a finite A₀ let a₀ be its first letter. The letters of x and y before A₀ differ, so one of them is a₀. Since there is no triple, the second letter of A₀ is ā₀. So the first letter of A₀ belongs to a run that has length 2 in one word and 1 in the other. This letter is e, and A₀′ is maximal. For M apply the argument at its two ends. ∎

Index the decoded objects by *height*: height 0 is the given pair and height j+1 is the decoding of height j. A subscript j refers to height j. By Lemma 5 and (6.1)

    |P_j| ≤ φ(|P_{j+1}|)   for every finite flank or matched region P,                             (7.2)

and φ is nondecreasing with φ(k) > k. A finite flank or matched region loses at least 2 letters in each decoding. If a centre has length ≥ 9 at height j+1, then as in §3 it has length ≥ b_1 at height j, and in general length ≥ b_i at height j+1−i.

### 7.2 Proof of Theorem E

If A₀ and B₀ are both infinite, x and y are bi-asymptotic and the replacement is listed. So one of them is finite, and there is a first height N at which one of the flanks has length ≤ 1. All decodings up to height N exist. Let |A_N| ≤ 1; the other case is its mirror image, since X is closed under reversal.

*N ≤ 5.* By (7.2), |A₀| ≤ φ⁵(1) = 54 (the iterates of φ from 1 are 1, 4, 9, 17, 31, 54, 92). Take n = 0; ρ(0) = 1.

*N ≥ 6.* Put n = N−6. We claim that one of the centres has length ≥ 9 at height n. Suppose not. Then both centres have length ≤ 8 at height n, and so at all heights n, …, N. The six states at heights n+1, …, n+6 have equal parities by Lemma 5 and lie on the 4006-vertex list of §3. They form a walk of five edges, so one of them is a core state (§5). Applying the colours that actually occur to its infinite pair shows that (u, v) is listed, a contradiction.

So d ≥ b_n. By (7.2), |A_n| ≤ φ⁶(1) = 92. Let u_n be a centre of length ≥ 9 at height n; the case of v_n is the same. Let x_n be the n-th derivative of x, let p < q be the cuts at the two ends of u_n, and let α = p−|A_n| be the cut at the left end of A_n. Let f map a cut of a word to the cut of the next lower height at which the corresponding run starts, and let f^i be its i-fold iterate. By Lemma 5 these three cuts move by

    p_{j−1} = f(p_j)+1,   q_{j−1} = f(q_j)−1,   α_{j−1} = f(α_j)−1.

*Claim.* For 0 ≤ i ≤ n: α_{n−i} ≥ f^i(α−3)+3, p_{n−i} ≤ f^i(p+3)−3 and q_{n−i} ≥ f^i(q−3)+3.

For i = 0 there is equality. If two cuts of a word of X are at least 3 apart, their images are at least 4 apart, because three consecutive letters contain a 2. The shift by one leaves at least 3. This is the induction step for each of the three.

At height 0 this gives |A₀| = p₀−α₀ ≤ f^n(p+3)−f^n(α−3). This is the length of the n-fold expansion of |A_n|+6 ≤ 98 consecutive letters of x_n. The n-fold expansion of a letter 1 is a prefix of that of a letter 2 with the same colours. So each of the 98 letters contributes at most ℓ₊(n), and |A₀| ≤ 98ℓ₊(n). On the other side |u| = q₀−p₀ ≥ f^n(q−3)−f^n(p+3). This is the length of the n-fold expansion of at least 9−6 = 3 consecutive letters, one of which is a 2. So ℓ₋(n) ≤ |u| ≤ d. Together |A₀| ≤ 98ℓ₊(n) = 98ρ(n)ℓ₋(n) ≤ 98ρ(n)·d. ∎

*Consequences.* (a) is immediate. (b): some n has 98ρ(n) ≥ C, and n ≠ 0 because ρ(0) = 1 < C/98.

(c) By [ZO, §10], ρ(n) is nondecreasing for n ≥ 1 and is about 4.109 at n = 33. A second exact computation, made by a referee of this version and not included here, gives ℓ₋(33) = 322888 and ℓ₊(33) = 1326821, so ρ(33) = 4.1092… . So ρ(n) ≤ 4.112 for n ≤ 33. The average of the length of the n-fold expansion of 2, over all 2ⁿ choices of colours counted equally, is 2(3/2)^{n−1} for n ≥ 1. So ℓ₊(33) ≥ 2(3/2)³² and ℓ₋(33) ≥ 2(3/2)³²/4.112 > 2.09·10⁵. By (7.1), ℓ₋(34) > 2.7·10⁵, and ℓ₋ is nondecreasing. If d < 2.7·10⁵ then ℓ₋(n) ≤ d gives n ≤ 33, and 98·4.112 < 403.

(d) Suppose ℓ₋(n) ≥ c·κⁿ and ℓ₊(n) ≤ C·βⁿ for all n, with constants c, C > 0 and β > κ > 1. Then κⁿ ≤ d/c, and |A₀| ≤ 98ℓ₊(n) ≤ 98C·(d/c)^{log β/log κ}. Input (9.0) of [ZO] is this hypothesis with κ = 1.49992, β = 1.50008. By [ZO, Lemma 9.2] each letter has at most r|w|+O(1) places in a smooth word w, for some r < 0.5697. So an expansion of w has length between 1.4303|w|−O(1) and 1.5697|w|+O(1). As ℓ₋(n) → ∞, iteration gives the hypothesis with κ = 1.4303, β = 1.5697, and log β/log κ < 1.26; compare [TP, Corollary 2(a′)].

(e) From b_{j+1} ≥ (4/3)b_j − 8/3 we get b_n − 8 ≥ (4/3)ⁿ. So b_n ≤ d implies n = O(log d). ∎

### 7.3 What is missing for an unconditional linear bound

The proof compares only letters near the left end of the centre with letters of the centre, in one word of X. So less than (BR) is enough. We state it because it is the first statement that we cannot prove.

> **(L)** There is an R such that the following holds for all n ≥ 0 and all x, y ∈ X with centres u, v, |u| ≥ max(9,|v|), and maximal common left flank A, |A| ≤ 92. Suppose the pair can be expanded n times, with some colours and with equal parities of the two centre lengths at each step. In the resulting n-fold expansion of x, the letters of A, the three letters before A and the first three letters of u together have expansions of total length at most R times that of the other letters of u, its last three excepted.

(BR) implies (L), with R = 98·sup_n ρ(n). The proof above shows that (L) together with its mirror image gives a linear bound for all unlisted replacements. (L) may be weaker than (BR): it concerns only words that carry an unlisted replacement for n further levels.

## 8. Isolated differences (added in version 2)

The idea is a mirror. Next to an isolated difference the common flank to the left, read outwards, is letter for letter a prefix of the matched region to the right (Lemma 9). So the two sides are expanded by the same amounts, and no length ratio has to be estimated.

### 8.1 Three finite facts about the core

The core of §3 has ten states, each with one core successor under expansion. Its *core predecessor* is the state one height up.

**Lemma 6 (forced letters).** *Let x, y ∈ X have a core state as centres.*
- *If the maximal common left flank has length ≥ 2, its last letter λ is determined by the state. If the maximal common right flank has length ≥ 2, its first letter is the same λ.*
- *If both have length ≥ 2, the decoded state is the core predecessor.*

| state (or swapped) | 122 / 221 | 11212 / 21211 | 12112 / 21121 | 212 / 11221 | 212 / 12211 |
|---|---|---|---|---|---|
| λ | 1 | 2 | 1 | 2 | 2 |

*Proof.* By Lemma 5 the letter before λ is λ̄. On the left side the other value of λ is impossible:
- 122 / 221: λ = 2 gives 12·221 with the triple 222.
- 11212 / 21211 and 212 / 11221: λ = 1 gives 21·11212 or 21·11221 with the triple 111.
- 12112 / 21121: λ = 2 gives 12·12112. There 2, 1, 2 are three consecutive runs of length 1, so the derivative has a triple.
- 212 / 12211: λ = 1 gives 21·212, where 1, 2, 1 are three consecutive runs of length 1.

Reversal maps each of the first three pairs to its swap and exchanges the last two, and λ respects this. So the right side has the same letters. With λ known on both sides the decoding is read off; for example 1·122·1 has the runs 11, 22, 1 and decodes to 221, and 1·221·1 has the runs 1, 22, 11 and decodes to 122. `code/core_checks.py` (1) confirms the letters and the predecessors for all ten states. ∎

So a state that is in the core at one height stays in the core at all greater heights, as long as both its flanks have length ≥ 2. Nothing is assumed about parity locks.

**Lemma 7 (a matched region between two core states).** *Let M_j be a matched region between two clusters at the heights H ≤ j ≤ N. Suppose that both clusters are core states at all these heights, that the flanks and matched regions next to them have length ≥ 2 at heights below N, and that 1 ≤ |M_N| ≤ 7. Then |M_H| ≤ 44.*

*Proof (finite computation).* By Lemmas 5 and 6, M_j = λ·ε_{λ̄}(M_{j+1})·λ′, where λ and λ′ are the forced letters at height j of the left and of the right cluster. So the last run of ε_{λ̄}(M_{j+1}) must have the letter opposite to λ′. `code/core_checks.py` (2) starts with every word M_N of length 1 to 7 that fits between two core states: both rows must be smooth, and for |M_N| ≥ 2 the end letters must be the forced ones. There are 68 cases. It expands while the condition on the last run holds. The condition always fails after at most 4 expansions, and the longest region met has 44 letters. ∎

Without the requirement that the two starting rows are smooth the process still stops, after at most 6 expansions and with regions of at most 118 letters (`code/independent.py`). This is where the alphabet {1,2} enters: the parity of |M_j| changes from level to level.

**Lemma 8 (a last common letter is not wrong).** *Let x, y ∈ X have a core state as centres. Let the maximal common left flank be a single letter z, and let the common right flank have length ≥ 8. Then z = λ, the letter of Lemma 6. The mirror statement holds as well.*

*Proof (finite computation).* The letters before z differ in x and y. Let the core state be (a, b) and suppose z = λ̄. `code/core_checks.py` (3) tests, for all smooth words M and ω ∈ {1,2}, whether ωzaM and ω̄zbM can both be smooth. This happens only for |M| ≤ 7. (The program tests |M| ≤ 10. A longer M would have a prefix of length 8 with the same property.) The mirror statement follows because the core is closed under reversal. ∎

The bound 8 cannot be dropped in the use made of it below: `code/independent.py` lists cases with a wrong letter z in which the mirror of Lemma 9 fails.

### 8.2 The mirror

**Lemma 9 (mirror).** *Let a cluster of x, y be a core state at all heights e ≤ j ≤ N, with maximal common left flank A_j and matched region, or common flank, M_j to its right. Let |A_j| ≥ 2 and |M_j| ≥ 2 for e ≤ j < N, let |A_N| ≤ 1 and |M_N| ≥ 8. Then for all e ≤ j ≤ N the reversal of A_j is a prefix of M_j, and |A_j| ≤ |M_j|−3. The statement with left and right exchanged holds as well.*

*Proof.* Let Q_j be the reversal of A_j. At height N the word Q_N is empty or, by Lemma 8, the letter λ_N, and M_N begins with λ_N by Lemma 6. So Q_N is a prefix of M_N, and |M_N|−|Q_N| ≥ 7.

Suppose that M_{j+1} = Q_{j+1}R with |R| ≥ 3. By Lemmas 5 and 6

    Q_j = λ_j·ε_{λ̄_j}(Q_{j+1})·e₀,    M_j = λ_j·ε_{λ̄_j}(Q_{j+1}R)·λ′,

where e₀ is the letter that continues the alternation after ε_{λ̄_j}(Q_{j+1}). The part of the second expansion that belongs to R starts with the same letter e₀. So Q_j is a prefix of M_j, and |M_j|−|Q_j| = (S(R)+1)−1 = S(R) ≥ 3. The last statement holds because the core is closed under reversal. ∎

### 8.3 Proof of Theorem F

Use the maximal flanks A₀, B₀ of §7.1. Write H = H(δ) and T = T(δ) = φ^H(44)+1.

*Short flanks.* If |A₀| < T then |A| ≤ |A₀| < |M₁|. If |B₀| < T then |B| < |M_{k−1}|. So let |A₀|, |B₀| ≥ T. By (7.2) all flanks and matched regions have length ≥ 45 at the heights 0, …, H, and all decodings up to there exist.

*All clusters become core states.* Fix a cluster (a_i, b_i). Between its neighbouring flanks or matched regions it is a replacement whose two maximal flanks have length ≥ T. This is at least the length f_{h(δ)+5} required in Theorem B, because f₁ = 2 ≤ 44 and f_{j+1} = φ(f_j−1)+1 ≤ φ(f_j). By the proof of Theorem B (§5) one of the states of the cluster at the heights h(δ), …, h(δ)+5 is in the core. By Lemma 6 it is in the core at all greater heights that are reached. Going down from there, the state stays in the core until it leaves it. Exits never re-enter the core and last at most 10 steps (§3). So there is an e_i ≤ 10 such that the cluster is in the core at all heights from e_i on. Put e = max e_i ≤ 10 ≤ H.

*Which piece dies first.* Let N be the first height at which some flank has length ≤ 1 or some matched region has length ≤ 7. It exists because M₁ is finite and shrinks. We have N > H, and all clusters are core states at the heights e, …, N. Suppose |M_{i,N}| ≤ 7 for some i. Then |M_{i,N}| ≥ 1, because S(M_{i,N}) = |M_{i,N−1}|−2 ≥ 6. Lemma 7 gives |M_{i,H}| ≤ 44, a contradiction. So all matched regions have length ≥ 8 at height N, and |A_N| ≤ 1 or |B_N| ≤ 1. Let |A_N| ≤ 1. In the other case use the mirror forms of Lemmas 8 and 9 for the last cluster and M_{k−1}.

*Comparison.* Lemma 9 for the first cluster gives |A_e| ≤ |M_{1,e}|. Below height e use Lemma 5 and (7.1): |A_{j−1}|+4 ≤ (5/3)(|A_j|+4) and |M_{1,j−1}|+4 ≥ (4/3)(|M_{1,j}|+4). Hence

    |A₀|+4 ≤ (5/4)^e·(|M₁|+4).

With e ≤ 10 the factor is < 9.32, and |M₁| ≥ 49 gives |A₀| ≤ 10|M₁|.

*Single letters.* The records with central strings 1 / 2 leave the core exactly 3 steps before height 0 (`code/core_checks.py` (4)), so e = 3. Here h(1)+5 = 6. So H = 6 is enough, T = φ⁶(44)+1 = 1018, and (5/4)³ < 1.954 gives |A₀| ≤ 2|M₁|. ∎

### 8.4 Proof of Corollary G

There are at most r−1 distances between consecutive places of difference, and there are r disjoint intervals (τ_i, τ_{i+1}], 0 ≤ i < r. So for some i no distance lies in (τ_i, τ_{i+1}]. Join consecutive places at distance ≤ τ_i into clusters. Each cluster has length at most δ := (r−1)τ_i+1 ≤ s_r. Different clusters are separated by at least τ_{i+1} > T(δ) matched letters. The two words differ at both ends of each cluster, and the first and the last cluster stand at the ends of u and v.

Let s > s_r. One cluster alone would have length s ≤ δ ≤ s_r. So there are at least two clusters, and Theorem F gives min(|A|,|B|) ≤ 10·max_i|M_i| < 10s.

Let s ≤ s_r. By Theorem B an unlisted replacement has min(|A|,|B|) < f_{h(s)+5} ≤ T(s) ≤ T(s_r), since T is nondecreasing. ∎

## 9. Remarks and limits

- **Sharpness of the flanks.** f_{h+5} is not a threshold. The brute force in `code/brute.py` shows that flank 90 already suffices for all d ≤ 27 (Theorem B asks for 2047), while flank 30 does not suffice: there are 912 extra pairs, with d from 19 to 37 (for example 1121221 / 2121122122112112122, lag 12, occurs with common flanks of 30).
- **Nearly linear flanks for K.** Using a uniform interval bound for sums of factors of K (each length-r factor has letter sum between 1.499925r − C₀ and 1.500075r + C₀; this computer-assisted bound is Lemma 3 of [block-discrepancy](../../density/block-discrepancy/NOTE.md)), flanks of length C·d^θ with θ = log 1.500075 / log 1.499925 < 1.000247 suffice. The constant C is not effective. (Version 2: Theorem E(d) gives such a bound for all smooth words, with a slightly larger exponent and from the preprint [CH].) The explicit recursion of Theorem B has exponent log(5/3)/log(4/3) ≈ 1.7757.
- **Control.** On the alphabet {1, 3} the analogous statement fails: the pair 113 / 311 has bi-infinite smooth completions whose central strings grow without bound (lengths 3, 3, 5, 9, 15, 25, 41, 67, …). There a word of length ≥ 9 contains at least two 3s, so the gain after trimming is at least two, and the parity of the length never changes, so no exit ever loses compatibility.
- **Scope.** The theorems control two tails of exact agreement. They say nothing about infinitely many dispersed changes, nothing about density, and they do not place any specific pair in the hull of K.
- **Remarks added in version 2.**
  - *Small cases of the Question.* `code/buffer.py` lists, for each s ≤ 31, the largest F such that an unlisted replacement with |u| = |v| = s has common flanks of length F on both sides. The largest value of F/s is 2.5, at s = 4; for s ≥ 5 it is at most 1.92, at s = 23. These are exact values for s ≤ 31 and prove nothing for larger s.
  - *Theorem F is far from sharp in small cases.* `code/two_core.py` takes two core states with a matched region of length m between them and finds the largest F with common flanks of length F on both sides. For 3 ≤ m ≤ 40 it is at most 9, except for m = 4, where it is 13. For m = 1 it is 8. For m = 2 there is no bound, because 1221221211 / 2211211212 is one of the 128 pairs; the 66 in the output is the limit of the search.
  - *Why the proofs fail over {1,3}.* There the pair 113 / 311 gives unlisted differences of unbounded length with infinite flanks. In the proof of Theorem E the step that fails is that a state of length ≤ 8 that lives five more levels leads to a finite list: over odd letters an exit never loses its parity. In the proof of Theorem F the bound on the exits and Lemma 7 fail for the same reason.
  - *What stays open.* The Question for differences whose number grows with s; the hypothesis (BR); whether a positive answer to the Question implies (BR). A counterexample to the Question would need a number of differences tending to infinity (Corollary G) and an unbounded length ratio (Theorem E).

## 10. Computation

All programs are Python 3 with the standard library only. `check.sh` runs the first eight programs listed below, all except those marked `check-long.sh`, and compares them with the files in `expected/`; this takes about half a minute. `check-long.sh` runs `two_core.py`, `buffer.py` and `independent.py`, a little over a minute in all. The expected outputs of both are included.

*Version 1.*
- `code/surgery.py` builds the 4006-vertex graph, prunes it to the core, enumerates every exit, and prints the counts of Theorems A and A′ and the two witnesses. It also runs the {1,3} control. About 1 second.
- `code/collars.py` recomputes the core by four-step returns, prints the transient set sizes, and tabulates h, h+5 and f_{h+5} for several d, and the two exponents of Section 9. About 1 second.
- `code/brute.py N L` (written by the referee, independent of the proof) enumerates all smooth words of length up to 2N + L, groups the central strings by their pair of flanks of length N, and compares the pairs found with the records of `surgery.py`. `check.sh` runs N = 40, L = 14 (192 pairs found, 192 predicted, none missing, none extra; about 7 seconds). The referee also ran N = 90, L = 27 (448 = 448, about 6.5 minutes), which covers every equal-length pair.

*Version 2, steps of proofs.*
- `code/repeats.py`: the enumeration of Lemma 2(b). `code/repeats_direct.py`: the same types from all smooth words of length 84, without decoding; a control, about 8 seconds.
- `code/windows.py`: the evaluation at n = 46 for Theorem D(a), and the values for (b) and (c). It also evaluates all n up to 140, as a control.
- `code/core_checks.py`: the finite facts of Lemmas 6, 7 and 8, the constants T(d), the longest exit, and the depth 3 of the single-letter records.

*Version 2, controls.*
- `code/controls.py`: the {1,3} pairs and the Fibonacci pair of §6.3.
- `code/two_core.py`, `code/buffer.py` (`check-long.sh`): the tables described in Section 9.
- `code/independent.py` (`check-long.sh`): written by a reader without use of the other programs. It recomputes the core, the exits, Lemmas 6, 7, 8 and the constants, and tests Lemma 9 directly on smooth words. The two violations it prints lie outside the hypothesis |M_N| ≥ 8 of that lemma.

## References
- [BLS] S. Barbieri, S. Labbé, Š. Starosta, A characterization of Sturmian sequences by indistinguishable asymptotic pairs, European J. Combin. 95 (2021), 103318; arXiv:2011.08112. Theorem C.
- [C] A. Carpi, On repeated factors in C^∞-words, Inform. Process. Lett. 52 (1994), 289–294. (Not opened; quoted from [FF].)
- [CD] A. Carpi, V. D'Alonzo, On the repetitivity index of infinite words, Internat. J. Algebra Comput. 19 (2009), 145–158. (Not opened; quoted from [FF].)
- [CH] J. Cassaigne, R. Henry, The complexity of smooth words over binary alphabets, arXiv:2603.10733 (preprint, v6). Conjecture 1.24, Theorem 1.30, Proposition 5.1.
- [D] F. M. Dekking, On the structure of self-generating sequences, Séminaire de Théorie des Nombres de Bordeaux, 1980–81, exposé 31.
- [FF] J.-M. Fédou, G. Fici, Automata and differentiable words, Theoret. Comput. Sci. 443 (2012), 46–62; arXiv:1102.0913. §§1, 6.
- [L] J. Paglino, Parity lock is equivalent to morphicity for the Kolakoski word, this repository, [results/structure/parity-lock-morphicity](../parity-lock-morphicity/NOTE.md).
- [MR] J. Paglino, Marked repetitions in smooth two-letter words, this repository, [results/structure/marked-repetitions](../marked-repetitions/NOTE.md). Remark 3.1, §5.1.
- [MWW] A. C. Mitchell, J. J. Walton, M. F. Whittaker, Self-similarity and chain mixing of the full Kolakoski shift, arXiv:2611.06878.
- [S] B. Sing, More Kolakoski sequences, arXiv:1009.4061. p. 10 and Table 1.
- [TP] J. Paglino, A long smooth word has at most three predecessors of each length, this repository, [results/structure/three-predecessors](../three-predecessors/NOTE.md). Corollary 2.
- [W] W. D. Weakley, On the number of C^∞-words of each length, J. Combin. Theory Ser. A 51 (1989), 55–62.
- [ZO] J. Paglino, A zero-one law for opposite-parity repeats, and Dekking's conjecture, this repository, [results/structure/dekking-zero-one](../dekking-zero-one/NOTE.md). Input (9.0), Lemma 9.2, §10 with Theorem 13.

The notes of this repository are refereed within the project, not by a journal.
