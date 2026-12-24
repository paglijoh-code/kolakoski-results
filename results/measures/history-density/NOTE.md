# Does a complete history come back with positive frequency? A dichotomy for the random smooth sequence

**Author:** Johnny Paglino

*Version 1 (24 December 2026).*

**Abstract.** *In plain words.* Write a row of 1s and 2s. Replace each letter by a run of that length, with 1s and 2s alternating, and do this again and again; the first letter of each new row is free. Below every place of the first row there is then an infinite list of letters, the first letters of the pieces that grow out of it. The letter of a place together with this list is its *history*. Take a random row and a random place. Does its complete history, all infinitely many letters of it, occur again in the same row, and how often?

**We prove that there are only two cases. Either almost every history comes back with a positive frequency, or almost every one has frequency zero.** The law is the natural one of Dekking, seen at a typical place. We do not know which case holds. **One sequence of finite averages decides it.** Expand one letter h times. In the result take the pairs of equal letters on the two sides of the middle cut, with the weight 1/distance, and average the chance that the word between them has even length in each of the first h rows. These averages converge, and the limit is a fixed positive number times the mean frequency of a history, where the row is now drawn from Dekking's law itself. Both ways of choosing the place have the same events of probability zero. So frequency zero means that they tend to 0, and one sequence of heights is enough. The numbers that we could compute look as if all parities were fair coins, which would mean frequency zero. This is evidence and no proof.

A positive frequency would have strong consequences. For example there would be, at every large height, exponentially many new words that leave almost all columns unchanged, while we do not know a single word that leaves one infinite column unchanged. A positive frequency would follow if two copies of a long word had an odd distance only with a very small probability. Nothing follows for the Kolakoski sequence.

**Status.** Theorems 1, 2, 5, 6 and Theorem 4(a), (b) are proved by hand from results of our earlier notes, which are named where they are used. Theorem 3 and Theorem 4(c) are computer-assisted through one inequality between two numbers, [XB, (1)]. *Reading.* An independent blind AI referee read version 1 in full, rebuilt every proof, compared the statements cited from our earlier notes with their public versions, and recomputed the averages of Theorem 2 for n = 6 and heights up to 8 with a separate program. No gap was found. The referee repeated neither the computation behind [XB, (1)] nor the random samples (`check.sh --long`). The referee's corrections have had no second reader: the hypothesis taken from [CO], the wording on the two laws, small additions to the proofs of Theorems 1 and 2, the remark after Theorem 4 that d = 0 if ν is ergodic, and a credit in Appendix A. After the reading some parts were moved to the appendices and shortened; the referee has also read the text in this final form. The source texts of Theorems 1 to 5 and 6(b) had been checked before by AI readers who were not blind. The tables in Appendix F are computations (`check.sh`); no proof depends on them.

**Disclosure.** This result was discovered with AI research tools, directed by the author.

---

## 1. The question in plain words

**Histories.** Start with a row, for example … 2 1 1 2 …, and expand it. The letters become run lengths, and the runs are filled with 1s and 2s in turn. The first letter can be chosen. So the row 2 1 1 2 becomes 11 2 1 22 or 22 1 2 11. Expand the new row, and so on. Each place of the first row grows into a longer and longer piece. The first letters of these pieces, row after row, form the *column* of the place. If the column is known at one place, it is known at all places of the row. The *history* of a place is its letter with its column.

**When do two places have the same history?** Let V be the word between them. Two places with the same letter have the same history if and only if V has even length, and the piece that grows out of V has even length in every later row. We then say that V *fixes* the column. This is an infinite list of conditions. If each were a fair coin, no history would ever return. But the lengths are not coins: they are tied to each other.

**What could happen.** For a typical place there are three possibilities.

| Case | other places with the same history | frequency d |
|---|---|---|
| unique | none | 0 |
| rare | infinitely many on both sides | 0 |
| frequent | infinitely many on both sides | d > 0 |

It was known that the first case holds either for almost every history or for almost none [UR, Proposition 1]. Here we show the same for the third case: d > 0 holds almost surely or almost never.

## 2. Statements

**Words, columns, tiles.** Letters are 1 and 2, q = 3/2, and log is the logarithm to the base 2. |V| is the length and χ(V) the letter sum of a word V. For a word V and a column s = s₁s₂… put W₀ = V, and let W_m be the word with the run lengths W_{m−1}, first letter s_m and alternating runs. Then V *fixes* s if and only if |W₀|, |W₁|, |W₂|, … are all even [UR, (1)]. V fixes s *to the depth n* if |W₀|, …, |W_{n−1}| are even. Let ℓ_m(a; s) be the length of W_m for V = a, a single letter. It depends on a, s₁, …, s_{m−1} only, and

ℓ_{m+1}(a; s₁…s_{m−1}1) + ℓ_{m+1}(a; s₁…s_{m−1}2) = 3ℓ_m(a; s₁…s_{m−1}), m ≥ 1.  (1)

An h-fold expansion of one letter is a *tile* of height h. There are 2^{h+1} tile types (letter and h first letters), and their lengths add up to 2·3^h. A word is *born* at height h if it lies in a tile of height h and in none of smaller height.

**Rows.** X is the space of two-sided sequences x over {1,2} whose sequence Δx of run lengths, that of Δx, and so on, are all over {1,2}. No x ∈ X contains 111 or 222. The *h-cell* of a site is the set of sites below the same letter of Δ^h x; it is a tile of type T_h and length L_h. In a row with columns the *n-type* of a site is its letter with the first n letters of its column, and the *infinite type* is the letter with the whole column, that is, the history. Two sites with the same infinite type are called *copies*.

**Two laws; they must be kept apart.** *Dekking's law* ν [De] is the shift-invariant probability on X for which the type of the h-cell of site 0 and the place of site 0 in it are uniform on all 2·3^h pairs, for every h. The law **Q** describes a typical place seen from far below [UR, §1]. Under Q the row has the density x₀/q with respect to ν. Given the row, the column at site 0 has the *length law* μ_a, which depends on the letter a = x₀ only:

μ_a(s₁…s_n) = ℓ_{n+1}(a; s₁…s_n)/(a·3^n).

So each letter of the column has, given the letters before it, a conditional probability between 1/3 and 2/3. Under Q moving *up* one row is an ergodic shift of independent digits. Moving along the row does not preserve Q. The *fair law* on columns has independent fair letters. It is not known whether the length law and the fair law have the same null sets; this would follow if the number of smooth words of length n had the exact order n^ρ with ρ = log 3/log(3/2) [CO, Theorem 2]. (That theorem is about columns below a letter 2. Below a letter 1 the first letters are 1 until the first 2, which comes almost surely, and from there the column is one below a 2.) **Theorems 1 to 5 are about Q and the length law, except where fair columns are named. Theorem 6, in Appendix E, is about fair columns.** Theorems 1 and 2 are proved in Sections 3 and 4, the others in the appendices.

> **Theorem 1 (dichotomy).** (a) Q-almost surely the copies of site 0 have a natural density d on the right, and the same density d on the left. If d_r is the density of the sites with the r-type of site 0, then d = lim_r d_r. The same holds if the row has the law ν and the column at site 0 is fair and independent of the row.
> (b) Under Q either d > 0 almost surely, or d = 0 almost surely.
> (c) If M_h is the number of sites of the h-cell of site 0 that have the infinite type of site 0, then M_h/L_h → d almost surely. If d > 0 almost surely and τ is the distance to the next copy on the right, then E_Q[d·τ] = 1.

The value of d may depend on the row and the history. In the case d > 0 we do not know that τ has a finite mean.

**One sequence of averages.** Let κ stand for the length law or for the fair law on columns. For a word V that begins with the letter a, and 1 ≤ n ≤ ∞, let f_n(V) be the κ-share of the columns that V fixes to the depth n (for the length law: the share under μ_a), and f(V) = f_∞(V). For n < ∞ this is a finite sum, and f_n(V) decreases to f(V). A tile with the root 2 has two halves, the expansions of the two letters one row below the root. Put

S_h(n) = (1/(2·3^h)) Σ_T Σ_{i<j} f_n(V_ij)/|V_ij|,

where T runs over the 2^{h+1} tile types of height h, and i < j over the pairs of places with equal letters such that i lies in the first half of T and j in the second. V_ij is the word from i to the letter before j, so |V_ij| = j − i. For the root 1 there are no pairs. Let γ = lim (1/h) ln L_h, with the natural logarithm; the limit exists under ν in probability and in mean, and γ ≥ ln(3/2) [DL, Theorem 6.1].

> **Theorem 2 (the averages converge to the density).** Let the row have the law ν and the column at site 0 the law κ, for one of the two laws κ. Then for every sequence of depths n_h → ∞, for example n_h = h,
>
> S_h(n_h) → γ·E[d] as h → ∞.
>
> So d = 0 almost surely under this law if and only if S_{h_i}(n_i) → 0 for *some* heights h_i → ∞ and some depths n_i.

For the length law the row and column here have the same null sets as under Q, but not the same means: Q has the density x₀/q with respect to this law. So E[d] in Theorem 2 need not be equal to E_Q[d]. By Theorem 1(b) the limit for the length law is 0, or almost every history comes back with a positive density. No rate is needed. If the lengths had independent fair parities, S_h(n) would be about (γ/2)·2^{−n} for large h. In words, density zero means the following: *take a pair of equal letters across the cut, with the weight 1/distance. The probability that the word between them has even length in the first n rows, along a random column at its left end, tends to 0 as first h and then n grows.*

**Each word once.** One can also count each word only once, and only new words. This gives the same test, with computer-assisted constants (Theorem 3 in Appendix C).

**What a positive density would force.** Let 𝔟 be the ν-mass of the ergodic components of ν that are invariant under the exchange of 1 and 2. If ν is ergodic, 𝔟 = 1. It is open whether 𝔟 > 0. If 𝔟 > 0, there are smooth sequences in which both letters have frequency exactly 1/2 [OD, Theorem 1]. Let α = γ/ln 2 = lim (1/h) log L_h ≥ log(3/2). For a row x and j ≥ 1 let φ(x, j) be the share under μ_{x₀} of the columns that are fixed by the word x₀…x_{j−1}, and let j_k be the k-th later place at which the word x₀…x_{n−1} begins.

> **Theorem 4.** Let d > 0 almost surely under Q. Then:
> (a) 𝔟 = 0, and in the notation of [UR] h_* = γ: a cell of length L contains L^{1−o(1)} copies of the history of site 0.
> (b) (uniform agreement at returns) lim_{n→∞} sup_{k≥1} E_Q[1 − φ(x, j_k)] = 0. Moreover, for ν-almost every x the mean of φ(x, j_k) over k ≤ K has a limit as K → ∞ for each n, and these limits tend to 1 as n → ∞.
> (c) (computer-assisted) For each letter a there is a set S_a of columns with μ_a(S_a) = 1 such that for every finite E ⊂ S_a and every ε > 0 the following holds for all large h. There are at least 2^{(log 3 + α − ε)h} different words V that begin with a such that Va is born at height h, 2^{(α−ε)h} ≤ |V| ≤ 2^{(α+ε)h}, and V fixes every column in E and a share f(V) ≥ 1 − ε of all columns.

By (a), if 𝔟 > 0, and in particular if ν is ergodic, then d = 0 almost surely. So Dekking's conjecture that ν is the only invariant law would decide the question: frequency zero.

**Link with odd distances.** Let o(n) be the probability, under ν, that the distance from site 0 to a random later copy of the word x₀…x_{n−1} is odd [TC, Theorem 1]. The numbers o(n) do not increase. If ν is ergodic, all of them are 1/2. If not, they tend to 𝔟/2. If 𝔟 = 0, they tend to 0, and we do not know how fast; by [TC, Theorem 2] o(n) ≥ n^{−0.493} for infinitely many n.

> **Theorem 5.** If Σ_k o(2^k) < ∞, then d > 0 almost surely. So **either Σ_k o(2^k) = ∞, or almost every history comes back with positive density**, and then all of Theorem 4 holds.
> In particular, if d = 0 almost surely, then o(n) ≥ 1/(log n·(log log n)²) for infinitely many n.

**Fair columns.** Theorem 2 also holds for fair columns. There E[d] is the infimum of the pair counts F(n, h) of [ES], and a stronger condition on o(n) gives d > 0 (Appendix E, Theorem 6). For fair columns we have no zero–one law.

**A control and numbers.** Over the letters 1 and 3 the density is positive (Appendix F). So a proof of d = 0 over {1,2} must use that 2 is even. Over {1,2} the averages that we could compute (heights up to 13, samples up to height 20) look as if parities were fair coins and d = 0. This is evidence and no bound. Theorem 2 has no rate, so no finite table can decide.

**What this does not give.**

- *No decision.* Over {1,2} neither d > 0 nor d = 0 is excluded. No upper bound that tends to 0 is known for S_h(h) along any sequence of heights.
- *No converse.* From d = 0 it does not follow that 𝔟 > 0, that ν is ergodic, or that the letters have frequency 1/2.
- *Nothing about K.* The Kolakoski sequence is one row, a set of probability 0 for ν. We do not claim that the words in Theorem 4(c) occur in it.

## 3. Proof of Theorem 1

P denotes the law on (row, column at site 0) with the row from ν and an independent fair column. Moving the marked site one step along the row changes the column by a permutation of the first n letters, for each n. So it preserves P. By (1) and the definition of Q,

on (row, s₁…s_n) the law Q has the density ℓ_{n+1}(x₀; s₁…s_n)/q^{n+1} with respect to P.  (2)

This density is constant on each n-type.

**Step 1 (finite types).** By Birkhoff's theorem for the move along the row, d_r exists P-almost surely on both sides, with the same value, and d_r > 0. By (2) this holds Q-almost surely. Let τ_{r,j} be the distance from site 0 to the j-th later site with its r-type. On an ergodic component of the system (row, r letters), and given the r-type of site 0, d_r is constant and the mean of τ_{r,j} is j/d_r: this is Kac's lemma for j = 1, and the return map preserves the law given the type. As the density (2) is constant on r-types, for every e > 0

E_Q[d_r τ_{r,j}/j ; d_r ≥ e] = Q(d_r ≥ e).

**Step 2 (all letters).** The d_r decrease to a limit d′. The τ_{r,j} increase with r. If they stay bounded for a fixed j, the first j sites are constant from some r on and are copies of site 0; no copy is skipped. So τ_{r,j} increases to the distance τ_j of the j-th copy on the right (τ_j = ∞ if there are fewer copies). The events {d_r ≥ e} decrease to {d′ ≥ e}. By Fatou's lemma

E_Q[d′τ_j/j ; d′ ≥ e] ≤ Q(d′ ≥ e) for all j.  (3)

So on {d′ > 0} there are infinitely many copies on the right. If Q(d′ > 0) > 0, then almost every history has infinitely many copies, by [UR, Proposition 1], and then the gaps τ₁, τ₂ − τ₁, … form a stationary sequence under Q [UR, proof of Proposition 4]. So τ_j/j tends almost surely to a limit 1/D with 0 ≤ D ≤ 1. Then D is the density of the copies on the right, and D ≤ d_r for all r, hence D ≤ d′. By (3) and Fatou's lemma for j → ∞, E_Q[d′/D ; d′ ≥ e] ≤ Q(d′ ≥ e). As d′/D ≥ 1, we get D = d′ almost surely on {d′ ≥ e}. Let e → 0. Where d′ = 0, the upper density of the copies is at most d_r for each r, so it is 0. The left side is treated in the same way. This proves (a) under Q, with d = d′. For fair columns the proof is the same and simpler. The move along the row preserves P, so Step 1 and (3) hold with P in place of Q, on both sides. So on {d′ > 0} there are infinitely many copies on both sides, and [UR, Proposition 1] is not needed. Going to the next copy is an invertible map of this set up to a null set, d′ does not change, and P is preserved. So the gaps are stationary there.

**Step 3 (zero or one).** Let X₀ and X₁ be the infinite types of the marked site and of the letter above it in the next row up. X₀ is a function of X₁ and of the offset of the marked site in its run. Every copy of X₁ carries the same run with the same columns, hence a copy of X₀ at this offset. Distances become at most twice as long. So d(X₀) ≥ d(X₁)/2, and {d(X₁) > 0} ⊂ {d(X₀) > 0}. Moving up preserves Q, so the two events have the same probability and agree up to a null set. So {d > 0} is invariant under an ergodic shift, and its probability is 0 or 1.

**Step 4.** Almost surely the h-cells of site 0 grow to the whole row on both sides [UR, §2]. The share M_h/L_h is a weighted mean of the shares on the two sides of site 0, so it tends to d. If d > 0, then d is the same at site 0 and at its next copy, and by the ergodic theorem in Step 2 the mean of τ given the invariant sets is 1/d. So E_Q[dτ] = 1. ∎

## 4. The averages: proof of Theorem 2

**Digits.** Draw x from ν. For i ≥ 0 let the digit D_i be the letter of Δ^{i+1}x at site 0, together with the place of site 0 of Δ^i x in its run. The letter x₀ is fair, the digits are uniform on three values, and all of them are independent [XB, Lemma 1(a)]. Together they determine the row almost surely, because the h-cells grow to the whole row. Given the row, the column at site 0 depends on x₀ only.

**Reformulation.** Under ν each pair of a tile type of height h and a place in it has the probability 1/(2·3^h). Let site 0 be the first place i. Then V_ij fixes the column to the depth n if and only if the site j − i has the n-type of site 0. So

S_h(n) = E[Σ_j 1/j],  (4)

where j runs over the sites in the second half of the h-cell that have the n-type of site 0, if site 0 lies in the first half; otherwise the sum is empty. Let z_h be the number of sites of the cell to the left of site 0, divided by L_h, and let t_h be the share of the first half (t_h = 1 if the root is 1).

**Step 1 (long distances).** At most r pairs i < j with j − i = r lie on both sides of the cut, each with the weight 1/r. So the pairs with j − i < δL together contribute at most δ to S_h(n), for each 0 < δ < 1. Let n ≤ ∞ be fixed, and d_∞ = d. Under the law of Theorem 2 these densities exist by Theorem 1(a) and Step 1 of its proof; for the length law use that the null sets are those of Q. Almost surely the number of the sites 0 < j ≤ r with the n-type of site 0 is d_n·r + o(L_h), uniformly in r ≤ L_h. By partial summation, the sum in (4) over the j ≥ δL_h is

d_n·G_δ(t_h, z_h) + o(1), G_δ(t, z) = ∫_t^1 1[v − z ≥ δ] dv/(v − z) for z < t, and 0 for z ≥ t.

Both terms are bounded for fixed δ. So this holds in mean.

**Step 2 (the top of the tile and the density are independent in the limit).** We claim

E[d_n·G_δ(t_h, z_h)] − E[d_n]·E[G_δ(t_h, z_h)] → 0 as h → ∞.  (5)

The number d_n is a function of the row and the column. So it can be approximated in mean by a function of x₀, D₀, …, D_{r−1} and the column, for some r. It remains to approximate t_h and z_h by functions of the digits D_{h−1}, …, D_{h−k}, with an error that is small in probability, for one k and all large h. For h ≥ r + k these digits are independent of x₀, D₀, …, D_{r−1} and the column, and (5) follows. Here we use that G_δ is bounded, that it is continuous except at z = t, and that Pr(|z_h − t_h| < η) ≤ 2η + 2/L_h given the tile.

*The shares.* Read the digits from the top, E₁ = D_{h−1}, E₂ = D_{h−2}, …. The root and the first h − 1 letters of the tile are one function of E₁, …, E_h, the same for all heights [XB, Lemma 1(b)]. Let 𝒢_h be the σ-field generated by the root and these h − 1 letters; it increases with h. The letter number h does not change the lengths of the cells inside the tile. So for fixed k and a string e of k digits, the share of the (h−k)-cell at the place described by e is Pr(E₁…E_k = e | 𝒢_h). This is a bounded martingale in h. So it converges in mean, and for all large h it is close to a function of finitely many of the digits E₁, E₂, …. For k = 1 this is the claim for t_h. *The place.* z_h differs by at most L_{h−k}/L_h from the share of the cells of height h − k to the left of the one that contains site 0. This share is a sum of numbers just treated, and L_{h−k}/L_h is small in probability if first k and then h is large [UR, Lemma 2].

**Step 3 (the constant).** Given the tile, z_h is uniform on the multiples of 1/L_h in [0, 1), and L_h → ∞ in probability. For fixed δ the functions z ↦ G_δ(t, z) are bounded and of bounded variation, uniformly in t. So E[G_δ(t_h, z_h)] − E[∫₀¹ G_δ(t_h, z) dz] → 0. For δ → 0 the integral increases to

∫₀^t ∫_t^1 dv dz/(v − z) = −t ln t − (1 − t) ln(1 − t),

and the difference is at most δ. For t = t_h this is the entropy, in natural units, of the half that contains the site, given the tile type. Its mean is E ln L_h − E ln L_{h−1}, since the place is uniform in the cell and in the half. This tends to γ [XB, Lemma 5(a)]. Together: limsup_h |S_h(n) − γE[d_n]| ≤ 2δ for every δ. So S_h(n) → γE[d_n] for every fixed n ≤ ∞.

**Step 4 (growing depth).** S_h(n) does not increase in n. So for each fixed n, if h is large, S_h(∞) ≤ S_h(n_h) ≤ S_h(n). The bounds tend to γE[d] and γE[d_n], and E[d_n] → E[d] as n → ∞. This proves the limit. If S_{h_i}(n_i) → 0 for some depths n_i, then S_{h_i}(∞) → 0, and E[d] = 0. ∎

## 5. Credits and relation to earlier work

*Our notes.* The laws ν and Q, the change of law and the zero–one law for "repeated or not" are in [UR]. [XB] has exponentially many words that fix a typical column to a depth λh, for every λ, if 𝔟 = 0. The count F(n, h) is from [ES], the number o(n) from [TC].

*Who found what.* Theorem 1, Theorem 3 and Theorem 4(b), (c) were found by one AI tool, Theorem 2 and Theorem 5 by a second AI tool that worked in parallel, and Theorem 6(b) by a third one, in a slightly weaker form. Theorem 4(a), the last line of Theorem 5 and the remark that one statement covers both laws come from the AI readers who checked these texts.

*Literature.* Kac's lemma, Birkhoff's theorem and the martingale theorem are standard. No literature search was made for this note; we know of no earlier form of these statements. [De] is quoted from [SR].

## References

- [CO] J. Paglino, *The entropy of random smooth words at the critical order*, this repository, [entropy/critical-order](../../entropy/critical-order/NOTE.md), version 1. Theorem 2.
- [DB] J. Paglino, *The frequency of 2s in the Kolakoski sequence lies in [0.499975, 0.500025]*, this repository, [density/density-bound](../../density/density-bound/NOTE.md), version 2. Theorem C (computer-assisted; only in a remark in Appendix E).
- [De] F. M. Dekking, *What is the long range order in the Kolakoski sequence?*, in: The Mathematics of Long-Range Aperiodic Order, Kluwer, 1997, 115–125.
- [DL] J. Paglino, *The size of windows under Dekking's law on smooth words*, this repository, [measures/dekking-law](../dekking-law/NOTE.md), version 1.2. Theorem 6.1.
- [ES] J. Paglino, *How often does the stretch between two letters stay even? One count that would prove Dekking's law ergodic*, this repository, [measures/even-stretches](../even-stretches/NOTE.md), version 1.2. Proposition 4.
- [FC] J. Paglino, *Which columns does a word fix? Almost every word fixes none, and what one word with a positive share would imply*, this repository, [structure/fixed-columns](../../structure/fixed-columns/NOTE.md), version 1. Lemma 3 with its proof, §8.
- [FL] J. Paglino, *If Dekking's law is not ergodic, its balanced components have mass at most 27/67*, this repository, [structure/free-levels](../../structure/free-levels/NOTE.md), version 1.2. Lemma 4.
- [OD] J. Paglino, *Letter frequency exactly 1/2, or a 2-adic odometer under every ergodic law on smooth sequences*, this repository, [structure/odometer-dichotomy](../../structure/odometer-dichotomy/NOTE.md), version 1.1. Theorem 1, Proposition 6.
- [SH] J. Paglino, *The smooth Kolakoski hull: a discrepancy–irreversibility involution, an exact discrepancy transfer, and the invariant measures*, this repository, [structure/smooth-hull](../../structure/smooth-hull/NOTE.md), version 1.4. Proposition 3.2.
- [SR] J. Paglino, *Without balanced ergodic laws, short words keep returning*, this repository, [structure/short-returns](../../structure/short-returns/NOTE.md), version 1.2. Lemma A with its proof, (C1)–(C3), Corollary R(a).
- [TC] J. Paglino, *Two copies of one word: a test for the random smooth sequence*, this repository, [measures/two-copies](../two-copies/NOTE.md), version 1. Theorems 1 and 2, Section 4 (Step 1), A6.
- [UR] J. Paglino, *Unique or repeated? The full history of a typical place in iterated run-length expansions*, this repository, [structure/unique-or-repeated](../../structure/unique-or-repeated/NOTE.md), version 1. §§1, 2, Propositions 1 and 4, Lemma 2.
- [XB] J. Paglino, *If Dekking's law has no balanced components, typical columns are fixed by exponentially many new words at every large height*, this repository, [structure/exact-birth](../../structure/exact-birth/NOTE.md), version 1. (1), Lemmas 1, 3, 4 and 5 with their proofs.

---

## Appendix A. Agreement at returns: proof of Theorem 4(b)

**Labels.** An ergodic law θ on X is *locked* if there is a measurable f = ±1 with f∘S = −f θ-almost everywhere. A *lift* of θ is an ergodic law μ such that Δx has the law θ if x is drawn from μ given that a run starts at site 0; k-step lifts are defined by iteration. Let d > 0 almost surely. By Theorem 4(a) 𝔟 = 0, and by [SR, (C1)–(C3)] for almost every ergodic component θ of ν all k-step lifts of θ, k ≥ 0, are locked. Fix such a θ. Write g_V s for the column after V if s is the column before V. So V fixes s if and only if g_V s = s.

*Claim.* For θ-almost every x there is a bijection J(x) of the set of columns, measurable in x, such that the first r letters of J(x)s depend on the first r letters of s only, and

J(Sx)(g_{x₀}s) = J(x)s.  (6)

For every finite depth this is [OD, Theorem 1(ii)(a) and Proposition 6], under the weaker hypothesis of [SR, Lemma A]; we repeat the proof, because we need all depths at once.

*Proof.* A *section* of depth r is a measurable F: X → {1,2}^r with F(Sx) = g_{x₀}F(x). For r = 0 there is one. Let F be a section of depth r. Expand x along F(x) r times, so that the piece below x₀ starts at site 0. The sites of the pieces below x₀ carry an r-step lift of θ [SR, proof of Lemma A]. Take its function f and read it at the start of the piece below x₀. The value e(x) satisfies e(Sx) = (−1)^{ℓ_r(x₀;F(x))}·e(x). The letter number r + 1 of the column changes at the crossing of x₀ if and only if ℓ_r is odd. So F, followed by the letter 1 or 2 according to e(x) = 1 or −1, is a section of depth r + 1, and so is F followed by the other letter. In this way every section of depth r has exactly two extensions, and at almost every x the 2^r sections of depth r take all 2^r values. Number them compatibly by the strings of r letters, and let the first r letters of J(x)s be the number of the section that takes the value s₁…s_r at x. ∎

**The law of J(x)s.** Fix a letter a and a column s, and put Z(x) = J(x)s on {x₀ = a}. If x_j = a and V = x₀…x_{j−1}, then by (6) J(S^jx)(g_V s) = Z(x). As J(S^jx) is a bijection, V fixes s if and only if Z(S^jx) = Z(x). So the copies of site 0 with the history (a, s) are the later places with the same letter and the same value of Z. By Birkhoff's theorem for finitely many letters, and then in the limit, the density in Theorem 1 is

d(x, s) = θ{y : y₀ = a, Z(y) = Z(x)}.

Under Q the row and the column are independent given x₀ = a, with the laws ν(· | x₀ = a) and μ_a. So for almost every θ and μ_a-almost every s we have d(x, s) > 0 for θ-almost every x with x₀ = a. That is, the law of Z on {x₀ = a} is purely atomic.

**Means over the returns.** Fix such θ and s. For an n-word w that begins with a let κ_n(x) be the conditional probability of {Z = Z(x)} given that the row begins with w = x₀…x_{n−1}. By Birkhoff's theorem the share of the k ≤ K for which Z(S^{j_k}x) = Z(x) tends to κ_n(x). Every shift-invariant law on X has entropy 0 [SH, Proposition 3.2]. So the letters x₀, x₁, … determine the whole row up to a null set, and by martingale convergence κ_n(x) → 1 almost surely. The mean of φ(x, j_k) over k ≤ K is the integral over μ_a of the shares just described. By Fubini's theorem and bounded convergence it tends to ∫κ_n dμ_a, and this tends to 1 as n → ∞.

**All ranks at once.** For each n-word w that begins with a let z(w) be a most probable value of Z given w. Let e_n be the probability, given x₀ = a, that Z(x) ≠ z(x₀…x_{n−1}). Then e_n ≤ 1 − E κ_n → 0. The map x ↦ S^{j_k}x preserves θ given w, for each k. If Z(S^{j_k}x) ≠ Z(x), the guess z(w) is wrong at one of the two places. So this has probability at most 2e_n, for every k. The number e_n can be computed from the frequencies of the r-types after the n-words, so it is measurable in θ and s. Integrate over s, a and θ and use bounded convergence. ∎

**The case d = 0.** For almost every x and μ_a-almost every s the places with the history (a, s) have density 0, and the word x₀…x_{n−1} has a positive frequency. So the share of the k with g_V s = s, V = x₀…x_{j_k−1}, tends to 0. Integrate over s: if d = 0 almost surely, all the limits over K in Theorem 4(b) are 0.

*Remark.* Only J(x)s has atoms, for almost every s. J(x) itself has none: a value of J of positive probability would come back, and then a nonempty word would fix all columns, which is impossible [FC, Lemma 3]. So d = 0 cannot be proved by a statement on J alone.

## Appendix B. New words that fix almost all columns: proof of Theorem 4(c)

**Step 1 (two large pieces far apart; no hypothesis on d).** Let h > 12. Choose a tile of height h with probability L/(2·3^h), L its length, and a uniform site in it. This is the cell of site 0 under ν. Let U be the row 12 levels below the root, I the place in U above the site, and J_i the set of the sites below the place i of U. Put p_i = |J_i|/L. Let M(U) be the number in [XB, Lemma 3(b)]: *a word in the tile whose sites lie below more than M(U) places of U is not contained in any tile of height h − 1.*

> *Claim.* There is δ > 0 such that for all h > 12, with probability at least 1/1200, there are places i < j with j − i + 1 > M(U) and p_i, p_j ≥ δ.

*Proof.* Given the type T of the tile, the site is uniform on L sites, and given I it is uniform on |J_I| sites. So H(I | T) = E log L_h − E log L_{h−12} ≥ 12α ≥ 12·log(3/2), since E log L_l − E log L_{l−1} decreases to α [XB, Lemma 5(a)]. Let R = I mod M(U). The proof of [XB, Lemma 5(b)] shows that the entropy of R, given U up to the exchange of 1 and 2, is at most a number W, and [XB, (1)] is the computer-assisted inequality W < 12·log(3/2) − 1/50. Given T it is not larger. So H(I | T, R) > 1/50. Consider a tile without such a pair i, j. All places with p_i ≥ δ lie among M(U) consecutive places, on which R determines I. The other places have together the probability at most η = 2^{12}δ. So in such a tile the entropy of I given R is at most h₂(η) + 12η, where h₂ is the binary entropy. Choose δ so small that this is less than 1/100. In every tile it is at most 12. So the other tiles have probability at least (1/50 − 1/100)/12. ∎

In a tile with such a pair take the first one. Every closed word from a site of J_i to a site of J_j is born at height h. As no letter occurs three times in a row, for large L a share of at least δ/7 of the sites of the tile lies in the first half of J_i and carries the letter a. For such a site J_j lies to its right, at a distance at least δL/3, and at least δL/4 sites of J_j carry the letter a. Moreover ν(L_h < c₀q^h) ≤ c₀, since there are 2^{h+1} types of probability L/(2·3^h), and L_h = 2^{(α+o(1))h} with probability tending to 1. So there are p > 0 and c₀ > 0 such that for all large h, with probability at least p, the site has these properties and L ≥ c₀q^h and 2^{(α−ε/2)h} ≤ L ≤ 2^{(α+ε/2)h}. Call this event G_h.

**Step 2 (many partners).** Let d > 0. Let S_a be the set of the columns s for which, for ν-almost every x with x₀ = a, the share of the later copies of x₀…x_{n−1} at which s is fixed tends to 1 as n → ∞. By Appendix A μ_a(S_a) = 1. Let E ⊂ S_a be finite and ε > 0. For almost every x with x₀ = a there is an n = n(x) such that, among the later copies of x₀…x_{n−1}, those for which the word V between fails to fix some column of E, or has f(V) < 1 − ε, have an upper share less than δ/8. This follows from the choice of S_a for the finite set E, and from Theorem 4(b) with Markov's inequality for the share. Let ϱ(x) > 0 be the frequency of the word x₀…x_{n−1}. Its number of occurrences in [1, m] is ϱ(x)m + o(m). So every interval in [1, L] of length at least δL contains at least ϱ(x)δL − o(L) of them, and in all of [1, L] at most ϱ(x)δL/8 + o(L) are bad. For all L ≥ L₁(x) every such interval has at least ϱ(x)δL/2 good ones. The interval may depend on the whole row. Choose η > 0 and L₁ such that the probability of {x₀ = a, and ϱ(x)δ/2 < η or L₁(x) > L₁} is less than p/2. Then for all large h, with probability at least p/2, the event G_h holds and J_j contains at least ηL good later copies.

**Step 3 (counting).** Each pair of a tile type and a site has the probability 1/(2·3^h). So at least p·3^h such pairs have at least ηL good partners each. The word V from the site to the partner begins with a, Va is born at height h, δL/3 ≤ |V| ≤ L, and V fixes E and has f(V) ≥ 1 − ε. By [XB, Lemma 4] a word born at height h occurs at most N times in all tiles of height h together, with a constant N. So there are at least p·3^h·η·2^{(α−ε/2)h}/N different words V. For large h this is at least 2^{(log 3+α−ε)h}. ∎

The height from which on the statement holds depends on E and ε. The same proof gives at least c·(9/2)^h words, with c > 0 that depends on E and ε. For every single word V, f(V) < 1: if 2^k is the exact power of 2 in χ(V), then V misses a share of at least 3^{−k} [FC, proof of Lemma 3, with 1/3 in place of 1/2].

## Appendix C. Each word once: Theorem 3

The same word may occur in many tiles. Here we count different words, and only new ones. Let κ be the length law. For a letter a let B_h be the finite set of the nonempty words V that begin with a and for which the closed word Va is born at height h. Put

Z_h = Σ_{V∈B_h} 1/|V|, p_h(V) = 1/(Z_h|V|), E_h(n) = Σ_{V∈B_h} p_h(V)f_n(V).

> **Theorem 3 (computer-assisted).** There is c > 0 with c·3^h ≤ Z_h ≤ 2·3^h for all large h.
> (a) If d = 0 almost surely under Q, then E_h(n_h) → 0 for every sequence n_h → ∞.
> (b) If d > 0 almost surely under Q, then liminf_h p_h{V : f(V) ≥ 1 − ε} > 0 for every ε > 0. In particular liminf_h E_h(∞) > 0.

So one sequence of heights, and one of the two letters a, again decides between the cases.

*Proof.* **Upper bound for Z_h.** A word Va that is born at height h lies in some tile of height h, and not in a half of it. So the tile has the root 2, and Va has its first letter in the first half and its last letter in the second. As in Step 1 of Section 4, the pairs of such places have together at most the weight Σ_{r<L} r·(1/r) ≤ L in each tile. Summing over the tiles, Z_h ≤ ΣL = 2·3^h.

**Lower bound.** By Step 1 of Appendix B, which does not use d > 0, at least p·2·3^h pairs of a tile and a site have at least δL/4 partners with the letter a, all giving words born at height h. Each pair has a weight 1/|V| ≥ 1/L. As each word occurs at most N times, Z_h ≥ p·δ·3^h/(2N).

**(a)** Every V ∈ B_h occurs at least once as a word V_ij in S_h(n). So Z_h·E_h(n) ≤ 2·3^h·S_h(n), and with the lower bound for Z_h, E_h(n) ≤ (2/c)·S_h(n). If d = 0 almost surely under Q, then S_h(n_h) → 0 by Theorem 2.

**(b)** By Steps 2 and 3 of Appendix B at least p·3^h pairs of a tile and a site have at least ηL partners with f(V) ≥ 1 − ε. So these words have together the weight Σ1/|V| ≥ pη·3^h/N, and p_h{f ≥ 1 − ε} ≥ pη/(2N) for all large h. The words may also be required to fix a given finite set E ⊂ S_a. ∎

## Appendix D. Odd distances: proof of Theorems 5 and 4(a)

**Lemma 1 (change of law).** *Let h ≥ 1, and let g ≥ 0 be a function of the row and of the first h letters of the columns that does not change if the letter number h is exchanged in all columns at once. Then the mean of g under Q is the mean of g, under ν, at the row Δ^h x with the h rows of x below it.*

*Proof.* Under ν the pair (Δ^h x, the h first letters below its site 0) has the density ℓ_h/q^h with respect to P [UR, (3)]. By (1) this is the mean over s_h of the density in (2) with n = h. ∎

For h ≥ 1 put D_h = 1 − d_{h+1}/d_h. Among the sites with the h-type of site 0 this is the share of those whose column differs from that of site 0 in the letter number h + 1. If V is the word between the two sites, this happens if and only if |W_h| is odd. This is the distance of the two sites h rows lower. Since d_{h+1} > 0, D_h < 1.

Now draw x from ν. The *h-address* of a site is the type of its h-cell with its place in the cell. Let O_h be the share of odd numbers among the distances from site 0 to the later sites with its h-address. This is D_h for the row Δ^h x.

**Lemma 2 (one more letter).** *(a) E_Q D_h = E_ν O_h for h ≥ 1. (b) E_ν[O_h ; L_h ≥ 2m] ≤ 2·o(m) for h, m ≥ 1.*

*Proof.* (a) |W_h| does not depend on s_h. So Lemma 1 applies to D_h.

(b) Put a fair bit u on site 0, and let (x, u) ↦ (Sx, u + 1), where S is the shift. For a label with finitely many values (a function of x) let ρ be the conditional probability of u = 1, given the invariant sets of this map and the label. The share of odd distances among the later sites with the same label is, by the ergodic theorem, ρ if u = 0 and 1 − ρ if u = 1. So its mean over an event H that is determined by the label is E[2ρ(1 − ρ) ; H]. A finer label makes E[2ρ(1 − ρ)] smaller or leaves it equal, since t ↦ 2t(1 − t) is concave. For the label x₀…x_{m−1} this mean is o(m) (compare [TC, Section 4, Step 1]).

Let H be the event that L_h ≥ 2m and that at least m sites of the h-cell, site 0 included, are not to the left of site 0. It is determined by the h-address. On H the address determines x₀…x_{m−1}. So on H the address and the pair (address, x₀…x_{m−1}) have the same ρ. Since the pair refines the word, E_ν[O_h ; H] ≤ o(m). Finally O_h is the same at all sites of a cell, and given Δ^h x and the h rows below it the place of site 0 in its cell is uniform. If L_h ≥ 2m, at least half of the places belong to H. ∎

**Proof of Theorem 5.** There are 2^{h+1} types, and each has the probability L_h/(2·3^h), so ν(L_h < 2m) ≤ 2m/q^h. By Lemma 2, E_Q D_h ≤ 2·o(m) + 2m/q^h. Take m = ⌊q^{h/2}⌋. For each k at most four values of h have 2^k ≤ m < 2^{k+1}. So

Σ_{h≥1} E_Q D_h ≤ 8·Σ_k o(2^k) + 2·Σ_h q^{−h/2} < ∞.

So Σ_h D_h < ∞ almost surely, and with D_h < 1 we get d = d₁∏_{h≥1}(1 − D_h) > 0. For the last statement: if o(n) < 1/(log n·(log log n)²) for all large n, then o(2^k) < 1/(k·(log k)²) for all large k, and the sum converges. ∎

**The converse for the means.** Σ_h E_Q D_h < ∞ implies Σ_k o(2^k) < ∞, since o(2^{h+3}) ≤ E_ν O_h. Indeed the h-address is determined by the letters at distance at most 2^{h+1}: the letters of Δx at distance at most r and the place in the run can be read from the letters of x at distance at most 2r + 2. So a word of 2^{h+3} letters around the site is a finer label than the address. But d > 0 only says that Σ D_h < ∞ almost surely; we do not know whether then the means have a finite sum.

**Proof of Theorem 4(a).** Lemma 1 applies to d_h. So d_h has under Q the same law as the frequency, under ν, of the type of the h-cell of site 0 among all h-cells of the row. By [SR, Corollary R(a)] this frequency is 2^{−𝔟h+o(h)} almost surely. If d > 0, then d_h ≥ d for all h, and so 𝔟 = 0. The second statement follows from M_h/L_h → d > 0. ∎

## Appendix E. Fair columns: Theorem 6

Now let the row have the law ν and let the column at site 0 be fair and independent of the row. By Theorems 1(a) and 2 the density d exists, and S_h(n_h) → γ·E[d]. For the count F(n, h) of [ES] choose a tile of height h with probability proportional to its length, and two independent uniform places in it; F(n, h) is the probability that the two places have the same n-type, if the column at the left end is fair.

> **Theorem 6 (fair columns).** Under this law:
> (a) E[d] = inf_{n,h} F(n, h). So d = 0 almost surely if and only if F(n, h) takes arbitrarily small values.
> (b) If Σ_h (q/A)^h·o(⌊A^h/2⌋) < ∞ for one A with 1 < A < a₀ = (q² − 0.0234²)^{1/2} (sum over the h with A^h ≥ 2), then d > 0 almost surely. So if F takes arbitrarily small values, then n^σ·o(n) is unbounded for every σ > 0.000301.

For fair columns we have no zero–one law. If the length law and the fair law have the same null sets, then d > 0 has the same probability, 0 or 1, under both, and the condition of Theorem 5 is enough for both.

*Proof.* (a) Two places of a tile have the same n-type with probability F(n, h). If the first of them is site 0 and its h-cell is the tile, its column is fair too. So F(n, h) is the mean of the share of the sites of the h-cell with the n-type of site 0. For h → ∞ this share tends to d_n. F(n, h) does not increase in h [ES, Proposition 4] nor in n, and E[d_n] → E[d].

(b) *Growth.* By [FL, Lemma 4] the mean letter of every invariant law on X lies in (1.4766, 1.5234). So there is m₀ such that every smooth word with at least m₀ letters has a mean letter in [1.4766, 1.5234]; otherwise the empirical laws of longer and longer exceptions would have a limit outside. The ratio ℓ_{i+1}/ℓ_i is the mean letter of a smooth word of length ℓ_i. By (1) its two values for s_i = 1, 2 are q ± δ_i, where δ_i depends on the earlier letters only, and δ_i ≤ 0.0234 if ℓ_i ≥ m₀. Under fair letters ℓ_i → ∞ almost surely: a word that contains a 2 or has at least two letters grows at least at every second step, and the word 1 becomes 2 with probability 1/2. The conditional mean of log(ℓ_{i+1}/ℓ_i) is ½log(q² − δ_i²). By the law of large numbers for bounded martingale differences liminf (log ℓ_h)/h ≥ log a₀ almost surely.

*Conclusion.* Under ν the row Δ^h x with the h letters below site 0 has the density ℓ_h/q^h with respect to P. So Lemma 2(b) with m = ⌊A^h/2⌋ says that

E_P[(ℓ_h/q^h)·D_h ; ℓ_h ≥ 2m] ≤ 2·o(m), hence E_P[D_h ; ℓ_h ≥ A^h] ≤ 2(q/A)^h·o(⌊A^h/2⌋).

By hypothesis the sum over h is finite. As ℓ_h ≥ A^h for all large h, Σ D_h < ∞ almost surely, and d > 0 as in Appendix D. If o(n) ≤ Cn^{−σ}, the terms are at most C′(q/A^{1+σ})^h, and this has a finite sum for some A < a₀ if a₀^{1+σ} > q, that is, σ > log(q/a₀)/log a₀ = 0.0003002…. By (a), d > 0 contradicts inf F = 0. ∎

The length law pays nothing for the factor ℓ_h/q^h, since this factor is its own density. So Theorem 5 needs less than Theorem 6(b). With the computer-assisted letter bound [DB, Theorem C] in place of 0.0234 the number 0.000301 becomes smaller than 10^{−8}; we do not use this.

## Appendix F. Two other alphabets, and numbers

**Letters 1 and 3: the density is positive.** Here χ(V) and |V| have the same parity. So every word of even length keeps even length in all rows and fixes every column, and a word of odd length fixes none. There are at most four infinite types in a row (letter and parity of the place), and each that occurs has a positive density. The probability of an odd distance is o(n) = 0 for n ≥ 4 [TC, A6]. The averages do not tend to 0: E_6(n) = 0.615 for all n ≥ 1 (E_h as in Appendix C; this is the weight of the words of even length), and S_h(2)/g_h, with pairs in different thirds of the tile and g_h as below, is 0.321 and 0.326 for h = 6 and 7. So a proof of d = 0 over {1,2} must use that 2 is even.

**Letters 1 and 8.** The words 1⁸ and 8⁸ fix one infinite column [FC, §8]. So the statement that no word fixes a column, which is open over {1,2}, is false there. We do not know whether d > 0 there.

**Letters 1 and 2.** If all n-types were equally frequent in a row, then S_h(n) would tend to (γ/2)·2^{−n}, and E_h(n) would be near 2^{−n}. The tables show the ratios to these values. In the first one γ is replaced by g_h = E ln L_h − E ln L_{h−1}, which decreases to γ and is 0.40549 for h = 13.

| 2^{n+1}·S_h(n)/g_h, fair / length law | h = 8 | h = 9 | h = 10 | h = 11 | h = 12 | h = 13 |
|---|---|---|---|---|---|---|
| n = 6 | 0.465 / 0.465 | 0.616 / 0.615 | 0.739 / 0.736 | 0.830 / 0.828 | 0.892 / 0.890 | 0.932 / 0.930 |
| n = 10 | 0.595 / 0.569 | 0.762 / 0.744 | 0.878 / 0.864 | 0.944 / 0.935 | – | – |

| 2^n·E_h(n), length law, a = 1 / a = 2 | words for each a | n = 4 | n = 8 | n = 10 | n = 12 |
|---|---|---|---|---|---|
| h = 9 | 13433 | 0.998 / 1.020 | 1.067 / 1.109 | 1.106 / 1.114 | 1.062 / 1.069 |
| h = 10 | 57656 | 0.994 / 1.021 | 1.005 / 1.051 | 1.034 / 1.076 | 0.976 / 1.028 |
| h = 11 | 251165 | 1.009 / 1.006 | 1.035 / 1.026 | 1.035 / 1.022 | 1.014 / 1.012 |

The values in both tables come from all tiles of the given heights, without sampling. The values in the first table are still rising: short words cannot stay even through many rows. For larger heights we have random samples. They give for 2^n·E_h(n), both letters together, with statistical errors: 1.02 ± 0.02 (h = 12, n = 8), 1.00 ± 0.02 (h = 12, n = 12), 1.06 ± 0.03 (h = 16, n = 8), 0.99 ± 0.06 (h = 16, n = 10), 1.00 ± 0.03 (h = 20, n = 4) and 1.13 ± 0.09 (h = 20, n = 8). The errors are one standard deviation, estimated from the sample.

So everything looks as if parities were fair coins and d = 0. **This is evidence and no bound.** For each fixed n it only says that the n-types look equally frequent. We know no monotonicity of E_h in h, and a positive density that is visible only at much larger n or h is not excluded.
