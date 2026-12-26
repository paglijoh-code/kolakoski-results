# Lopsided long words force two extreme neighbours over {1,2}

**Author:** Johnny Paglino

*Version 1.*

**The hypothesis of this note is open.** The note gives a condition under which all long smooth words over {1,2} are balanced. The condition is not proved. It implies uniform balance, and it is not known to follow from it. Nothing unconditional about the density of the Kolakoski sequence is proved here.

**Abstract.** Expand the letter 2 over {1,2} h times: each letter becomes a run of that length, the runs alternate, and the first letter of each new row is free. Let f_h be the largest value of |#2−#1|/length among the words that arise, the h-tiles. Whenever a row contains 22, two h-tiles stand side by side below it. Fix 0 < θ < 1 and call the height h *paired* if two such neighbours can both have a bias of the same sign and of size at least θf_h. We prove: if long smooth words are not uniformly balanced, then for every 0 < θ < 1 the paired heights have lower density greater than .263, and greater than .301 with a computer-assisted bound of an earlier note. So if, for one θ, paired heights are rarer than this, all long smooth words are balanced and the letter 2 has density 1/2 in the Kolakoski sequence. A second form needs only blocks of heights without a pair, [H, 1.288H + C] at arbitrarily high H. A third bounds the imbalance at a single unpaired height by the largest difference between two tiles with opposite columns. A further estimate shows that if the ratio of longest to shortest tiles stays bounded, all sufficiently large heights must be paired whenever uniform balance fails.

**Status.** Theorems 1 and 2, Proposition 3 and Corollary 4 are proved by hand, given the results quoted from [OH] and [FL], which are also proved by hand. The constants marked [C] are computer-assisted, through Theorem C of [DB], which was not rerun for this note. The data in §7 are exploratory. Theorem 5 uses the by-hand length bounds and the reverse martingale of §4. The remark at the end of §5 is proved in outline only.
- *Where the results come from.* From several unpublished write-ups made with AI research tools. The proofs of Theorem 1, Theorem 2 and Proposition 3 were each rebuilt by a further AI reader who had seen the write-up. No step was found wrong; in Theorem 2 the constant C was made explicit.
- *What is different in this text.* The proof of Theorem 2 in §4 is a shortened version, and the value of C₊ in the second row of the table in §1 was derived by the writer of this note.
- *Reading of this text.* An independent blind AI reader checked the proofs, including the weighted estimate and its orthogonal-increment argument. The clarifications on conditioning, tile counts and parameter ranges below follow that review.

**Disclosure.** These results were discovered with AI research tools, directed by the author.

---

## 1. Setting and results

**Words.** Words are over {1,2}, |w| is the length of w, and disc(w) = #2−#1. The bias of w is disc(w)/|w|. A word is *smooth* if all its iterated words of run lengths, with an end run of length 1 deleted each time, are again over {1,2}. All factors of the Kolakoski sequence K are smooth. *Uniform balance* means that |disc(w)|/|w| → 0 as |w| → ∞, uniformly over smooth words. It is open [CH, Remark 1.37], and it implies density 1/2 of the letter 2 in K.

**Tiles.** To expand a word w, write runs whose lengths are the letters of w and whose letters alternate; the first letter of the new word is free. An *h-tile* of a letter a is the result of h expansions of a. The h first letters form its *column* c. Write ψ_h(c) for the bias of the h-tile of the letter 2 with column c, and

  f_h = max_c |ψ_h(c)|.

Changing the last letter of c exchanges 1 and 2 in the tile. So ψ_h changes its sign, and f_h is attained with both signs (h ≥ 1). Let d = limsup f_h. By [OH, Corollary 3], d is the largest asymptotic bias of long smooth words. So uniform balance holds if and only if d = 0. By [OH, Theorem 2],

  d ≤ (7/3)f_h for every h ≥ 3. (1)

**Neighbours.** If a row contains 22, then below the two letters stand two neighbouring h-tiles. If the first has the column c, we write g₂c for the column of the second. It is determined by c. The map g₂ is bijective because each output digit equals the corresponding input digit or its flip according to the parity of the number of runs crossed, determined by the preceding digits.

**Definition.** Let 0 < θ < 1. The height h is *paired* (for θ) if for some column c the numbers ψ_h(c) and ψ_h(g₂c) have the same strict sign and both have modulus at least θf_h. Otherwise h is *unpaired*. Let B(n) be the number of paired heights among 0, …, n−1.

**Constants.** All numerical constants of the theorems are in this table. Let ρ = 1.324717957… be the real root of ρ³ = ρ+1. Let λ ≤ Λ be such that the mean letter of every smooth word of length ℓ is between λ − o(1) and Λ + o(1) as ℓ → ∞. Let C₊ be such that every h-tile has length at most C₊Λ^h, for all h. Put

  β = log(λ/ρ)/log(2/ρ), κ = log(Λ/λ)/log(λ/ρ), C = 1 + log(4ρC₊)/log(λ/ρ).

| Source | λ | Λ | β | κ | C₊ |
|---|---|---|---|---|---|
| by hand, [FL, Lemma 4] | 1.4766 | 1.5234 | > .2634 | < .288 | exists, not computed |
| [C], [DB, Theorem C] | 1.49995 | 1.50005 | > .3015 | < 5.4·10⁻⁴ | 2771 (then C < 79) |

> **Theorem 1.** Suppose that uniform balance fails. Then for every 0 < θ < 1
>
>   liminf B(n)/n ≥ β.

So the following would suffice for uniform balance: *for one 0 < θ < 1, liminf B(n)/n < β*. This is **Hypothesis (P)**. It is open.

> **Theorem 2 (blocks).** Suppose that uniform balance fails, and let 0 < θ < 1. Then there is an H₀ such that for all H ≥ H₀ and n ≥ 1 the number b of paired heights h with H ≤ h < H+n satisfies
>
>   b·log(2/ρ) ≥ n·log(λ/ρ) − H·log(Λ/λ) − log(4ρC₊).
>
> In particular the block contains a paired height as soon as n ≥ κH + C.

The constant C does not depend on θ. The height H₀ does, and we have no bound for it. For the consequence it is not needed: **if for one 0 < θ < 1 there are arbitrarily high H without a paired height in [H, (1+κ)H + C], then uniform balance holds.**

> **Proposition 3 (one unpaired height).** Let e_{h−1} be the largest value of |ψ_h(c) − ψ_h(Cc)| over all columns c, where Cc is c with every letter changed. If h ≥ 3 is unpaired for θ, then
>
>   d ≤ (7/3)·e_{h−1}/(1−θ).
>
> So uniform balance holds if liminf e_{h−1} = 0 along the unpaired heights of one 0 < θ < 1.

In other words: if uniform balance fails but e_m → 0, then for every 0 < θ < 1 all large heights are paired. The condition e_m → 0 is open too.

> **Corollary 4 (two numbers per height).** For h ≥ 1 let f_h¹¹ and f_h²² be the maxima of |ψ_h(c)| over the columns that start with 1 and with 2. These are the tiles whose first step is 2 → 11 and 2 → 22. If
>
>   min(f_h¹¹, f_h²²) < θ·max(f_h¹¹, f_h²²), (2)
>
> then h is unpaired for θ. So uniform balance holds if, for one 0 < θ < 1, the heights with (2) have upper density greater than 1−β (.7366 by hand, .699 [C]), or fill the blocks of Theorem 2 for arbitrarily high H.

## 2. Two lemmas

**Lemma 1 (growth).** Let M smooth letters be expanded n times to a smooth row of length L. For fixed n, liminf L/M ≥ λ^n and limsup L/M ≤ Λ^n as M → ∞. Also, the row obtained from a 2 by k expansions has length tending to infinity with k, uniformly in the column.

*Proof.* The next row is as long as the sum of the letters. This gives the first claim. For the last claim: a smooth word of at least 3 letters contains a 2, so each expansion makes it longer; and a 2 has at least 3 letters below it after three steps. ∎

*The two rows of the table.* [FL, Lemma 4] says that under every shift-invariant law on sequences with smooth factors the mean letter lies in (1.4766, 1.5234); its proof bounds it away from the ends. By compactness the same bounds hold for all long smooth words, and the sum of a smooth word of ℓ letters is at most 1.5234ℓ + K for some K. So C₊ = 1 + K/.5234 will do; we did not compute K. By [DB, Theorem C], |disc(w)| ≤ 10⁻⁴|w| + 2769 for every finite smooth word w. So the sum of ℓ letters is between 1.49995ℓ − 1385 and 1.50005ℓ + 1385, and C₊ = 1 + 1385/.50005 < 2771.

**Lemma 2 (counting).** Start with one letter a and expand it n times. Let E be a set of steps. At each step outside E, and at each letter 2 that is expanded to 22, delete at least one of the two new letters together with everything below it. All other letters are kept. Then at most

  2·w(a)·ρ^n·(2/ρ)^{|E|}, w(1) = 1, w(2) = ρ,

letters of the last row are left.

*Proof.* Induction on n. For n = 0, 1 there are at most 1 and 2 letters, and the factor 2 suffices. Let n ≥ 2. A letter 1 has one child, of weight at most ρ = ρ·w(1). A letter 2 expanded to 22 has at most one child outside E, of weight ρ ≤ ρ·w(2); in E it has two, of total weight 2ρ = (2/ρ)·ρ·w(2). Let a letter 2 be expanded to 11. The two 1s are neighbours, so in the next step they give two consecutive runs of length 1, that is, one letter 1 and one letter 2. After two steps the weight is 1+ρ = ρ³ = ρ²·w(2). If one of these two steps is in E, a factor 2/ρ > 1 is only wasted. ∎

## 3. Proof of Theorem 1

Suppose d > 0 and fix 0 < θ < 1.

**A long tile near the extreme.** Let ε > 0. There are arbitrarily high T with a T-tile of a 2 whose bias is positive and at least d−ε. Fix n < T, and let L be the length of the tile. For h ≤ T it is a chain of h-tiles, one for each letter of the row at height h. Let N_h be their number and M = N_n. By Lemma 1, as T → ∞ with n fixed, M → ∞ and liminf L/N_h ≥ λ^h for every h ≤ n.

**An upper bound for every tile.** There is a constant C_ε, not depending on h, such that every h-tile t of a letter 1 or 2 has disc(t) ≤ (d+ε)|t| + C_ε. For the letter 2 this holds since f_h ≤ d+ε for all large h. The expansions of a letter 1 are single letters up to the first 2, and from there on we have a tile of a 2 of smaller height. Single tiles can be short; we use no lower bound for the length of a single tile.

**Poor tiles.** Let H ≥ 3 be such that f_h ≤ d+ε for h ≥ H. By (1), f_h > 0 for these h. Call an h-tile of a 2 *poor* if its bias is less than θf_h. Tiles of negative bias are poor. A poor tile has disc(t) ≤ θ(d+ε)|t|, so it falls short of (d+ε)|t| by at least (1−θ)d|t|. Let P_h be the number of letters of the long tile that lie in poor h-tiles. Summing over the chain,

  (d−ε)L ≤ (d+ε)L + C_εN_h − (1−θ)d·P_h,

so for H ≤ h < n

  P_h/L ≤ [2ε + C_ε·(λ^{−h} + o(1))] / ((1−θ)d) as T → ∞.

Given η > 0, choose ε, and then H, so that the right side is below η for all h ≥ H and large T. Then choose n with H ≤ ηn. A letter of the long tile, taken uniformly, lies on average in poor tiles at no more than H + ηn ≤ 2ηn of the heights h < n. So at least half of the letters lie in poor tiles at no more than 4ηn heights.

**Counting.** For such a letter let J be its set of poor heights. Consider the n steps from height n down to height 0. Let h be an unpaired height outside J. If a 2 is expanded to a 22 at height h, at most one of the two tiles below is not poor, since h is unpaired. The path to our letter passes only through tiles that are not poor at the heights outside J. So for given J the path is among those left in Lemma 2, where E consists of the paired heights and J. Summing over the M letters at height n and over all J,

  L/2 ≤ 2ρ·M·ρ^n·(2/ρ)^{B(n)+4ηn}·Σ_{j ≤ 4ηn} binom(n, j).

Let T → ∞ and use L/M ≥ λ^n − o(1). Take logarithms and divide by n, then let n → ∞ and after that η → 0. The binomial sum contributes a term that tends to 0 with η. We get log λ ≤ log ρ + liminf(B(n)/n)·log(2/ρ). ∎

## 4. Proof of Theorem 2

In §3 the first H heights were thrown away and a small set J was allowed at the others. For blocks we need letters that are good at *all* heights from H₀ on. An invariant law gives them.

**A law of maximal bias.** Suppose d > 0. Count a letter 2 as +1 and a letter 1 as −1. By compactness there is a shift-invariant law on two-sided sequences, all of whose factors are smooth, for which the mean of the letter at 0 is d. We take an ergodic one. For j ≥ 0 let F_j(x) be the bias of the j-tile of x that contains the place 0. The tiles are determined by x, since the row above is the sequence of run lengths. Condition on the row shifted to the left end of this tile, forgetting the offset of 0. That offset is uniform by [OR, proof of Theorem 2, Step 1], which also gives the nesting and almost sure length growth used below. So F_j is a conditional expectation of the letter at 0. These σ-algebras decrease with j, because the next height forgets more. Hence F_j is a bounded reverse martingale and converges almost surely. The lengths of the tiles tend to infinity almost surely, so lim F_j ≤ d. The mean of the limit is d. **So F_j → d almost surely.**

**Good places.** Let θ < θ′ < 1. As limsup f_j = d, there is an H₀ ≥ 3 with θf_j ≤ θ′d for j ≥ H₀, and such that with probability at least 3/4 we have F_j ≥ θ′d for all j ≥ H₀. Call a place good if this holds there. A good place lies in no poor tile of a height j ≥ H₀.

**Counting.** Let H ≥ H₀ and n ≥ 1. By the ergodic theorem, almost every x has a piece that consists of M consecutive (H+n)-tiles, M as large as we like, in which at least half of the L places are good. Consider the n steps from height H+n to height H. As in §3, now with J empty, Lemma 2 shows that the good places lie in at most 2ρ·M·ρ^n·(2/ρ)^b tiles of height H. Each has at most C₊Λ^H places. Hence

  L/2 ≤ 2C₊·M·ρ^{n+1}·(2/ρ)^b·Λ^H.

As M → ∞ with H and n fixed, L/M ≥ λ^{H+n} − o(1). So ½λ^{H+n} ≤ 2C₊ρ^{n+1}(2/ρ)^bΛ^H. Logarithms give the inequality, and b > 0 follows if n ≥ κH + C. ∎

## 5. Proof of Proposition 3 and Corollary 4

**Reading backwards.** Consider the two neighbouring h-tiles below a 22, with columns c and g₂c. The two letters 2 are expanded to two consecutive runs, so in the next row the letters on the two sides of the cut differ. They are expanded to two consecutive runs again, and so on. So in every row below the 22 the letters on the two sides of the cut differ. On the right they form the column g₂c. Hence on the left they form C(g₂c), and the first tile, read backwards, is the h-tile of a 2 with this column. Reading backwards keeps length and bias:

  ψ_h(C(g₂c)) = ψ_h(c). (3)

With w = g₂c the two neighbours have the biases ψ_h(Cw) and ψ_h(w). So h is paired if and only if there is a column w for which ψ_h(w) and ψ_h(Cw) have the same strict sign and both have modulus at least θf_h.

*Proof of Proposition 3.* Let h ≥ 3 be unpaired. If f_h = 0, then d = 0 by (1). Let f_h > 0. Take c with ψ_h(c) = f_h and put w = g₂c. Then ψ_h(Cw) = f_h by (3). Since h is unpaired, ψ_h(w) < θf_h; this includes the case that it is negative or 0. So e_{h−1} ≥ ψ_h(Cw) − ψ_h(w) > (1−θ)f_h, and (1) gives d ≤ (7/3)f_h ≤ (7/3)e_{h−1}/(1−θ). ∎

The index h−1 agrees with [OH], where e_m is defined with tiles of height m+1.

*Proof of Corollary 4.* One of w, Cw starts with 1 and the other with 2. So in each pair one tile starts with the step 2 → 11 and the other with 2 → 22. If h is paired, both maxima are at least θf_h, and f_h is the larger of the two. This contradicts (2). If the heights with (2) have upper density greater than 1−β, the paired heights have lower density less than β. Now use Theorem 1, or Theorem 2 for the blocks. ∎

**Remark (comparable lengths; proof in outline).** Consider the condition

(CR) there is an R such that at every height the lengths of the tiles with columns w and Cw differ at most by the factor R, for all w.

It is open. *If (CR) holds and there are infinitely many unpaired heights for one 0 < θ < 1, then uniform balance holds.* For in the law of §4 the share of places in poor tiles of height h tends to 0. At an unpaired height every 22 has a poor half, and by (CR) it takes up at least the share 1/(R+1) of its pair. By [LC, Theorems 1 and 5(b)], (CR) also bounds the ratio of the lengths of neighbouring tiles below a row, as far as is needed here. As the distance between two consecutive 22s in a row is bounded, the pairs, and so the poor tiles, hold a share of the places that is bounded below. This is a contradiction.

## 6. What is not claimed

- *No unconditional statement on balance or on the density of K.* Hypothesis (P) and its variants are open.
- *No equivalence.* If uniform balance holds, then f_h → 0, but pairs are measured relative to f_h. So (P) may fail even then.
- *The hypothesis goes against a natural picture.* If the two tiles below every 22 had nearly equal bias, more exactly if e_{h−1} = o(f_h), then all large heights would be paired. (P) asks for a gap at the most extreme tiles.
- *No effective H₀ in Theorem 2.* So no finite list of unpaired heights proves anything.

## 7. Pair ratios for heights 1 through 30

This finite calculation is exploratory. The proofs do not depend on the values. Run [check.sh](check.sh) for heights through 20 or use `./check.sh --full` for the [complete table](expected/ratios30.txt). The [program](code/neighbour_ratios.cpp) stores the end column, length and signed discrepancy for each initial letter and column, fixing the final colour by exchange symmetry. Each step applies the previous table once or twice, carrying the end column. The reversal identity (3) lets us use complementary columns for the pair comparison. At the final height only tiles of 2 are evaluated, in pairs.

**The best pair.** Let R_h be the largest value of min(|ψ_h(c)|, |ψ_h(g₂c)|)/f_h over all c for which the two have the same strict sign, and 0 if there is none. For f_h > 0 the height h is paired for θ if and only if R_h ≥ θ.

| h | 9 | 13 | 16 | 18 | 20 | 22 | 24 | 25 | 26 | 27 | 28 | 29 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| R_h | .544 | .288 | .395 | .450 | .475 | .465 | .467 | .499 | .467 | .512 | .517 | .573 |

For 1 ≤ h ≤ 30 the largest ratio is R₂₉ ≈ .57338. At height 1 the two biases have opposite signs. At height 2 the maximum bias is zero. For θ=.6 no height in this range is paired, and for θ=.5 the paired heights are 9, 27, 28, 29 and 30. The finite table does not bound the ratios at larger heights.

## 8. Comparison

- *Our earlier notes.* The number f_h is the δ_h of [OH]. That uniform balance is equivalent to f_h → 0, and the bound (1), are from there. [LC, Theorem 9] is about the same pairs: if the two halves of *every* expanded 22 agree well enough, more exactly if m·2^{√m}·e_m → 0, then uniform balance holds. The present note goes the other way. It looks only at the pairs near the extreme, needs no rate, and shows that halves which agree there must exist if balance fails. [DB] and [TT] bound d by computation and give small explicit constants; the theorems here give no numerical bound for d.
- *Literature.* The conjecture of uniform balance is recorded in [CH, Remark 1.37]. Chvátal and Nilsson bound the frequency of the letters in K by computations in finite graphs; see [TT, §3]. Criteria for a single frequency by contraction between levels are known for S-adic systems and Bratteli diagrams [ADE, Theorem 11; BKK, Theorem 3.1]. In a short search we did not find a statement on two neighbouring expansions that are both close to the largest imbalance, nor this use of a path count for smooth words. The count itself is elementary, and we make no claim for the method.
- *The word "extremal"* has another meaning in part of the literature on smooth words, where it refers to the lexicographic order. Here "extreme" always refers to the bias.

## 9. A bound for the total contribution of unpaired heights

Let ℓ₋(t) and ℓ₊(t) be the shortest and longest lengths of a height-t tile of a 2, and let M(t) = ℓ₊(t)/ℓ₋(t). Suppose d > 0 and use the maximal-bias law and tile biases F_t from §4. Write ε_H = E[(F_H−d)₊]. Then ε_H → 0.

> **Theorem 5.** Fix 0 < θ < 1 and let U be the set of unpaired heights. For all sufficiently large H, there is a constant A, independent of H, for which
>
> Σ_{t∈U, t≥H} 1/[M(t)(1+log M(t))] ≤ A ε_H.
>
> In particular, bounded M gives finitely many unpaired heights. If M(T)(1+log M(T)) = O(T), the unpaired heights have density zero. Both length hypotheses are open for {1,2}.

*Proof.* Set a = (θ+(1−θ)/3)d and b = (θ+2(1−θ)/3)d. For large t we have θf_t < a. Every sufficiently long smooth word of length N contains at least N/13 complete runs 22. Indeed it has at least N/2 runs up to end effects, half of them runs of 2s. Among every three consecutive such runs at least one has length 2: three lengths 1 at consecutive positions of the same parity would force 12121 in the derivative and hence three consecutive 1s in its interior derivative. The loss O(1) at the ends is absorbed by taking N ≥ N₀ for an absolute N₀.

Consider the (t+j)-tile containing the origin. Let V be its word of N letters at height t. If N ≥ N₀, every complete 22 in V supplies a t-tile with bias below a when t is unpaired. Those tiles are disjoint and each has length at least ℓ₋(t). A t-tile of a 1 is one letter or a shorter-height tile of a 2, so each piece of V contributes at most ℓ₊(t) sites. Conditionally on the (t+j)-tile, the fraction of sites in these low-bias pieces is at least 1/(13M(t)).

For fixed t and j, a chain of m successive (t+j)-tiles contains at least (λ^j−o(1))m letters at height t by Lemma 1 as m grows. At least one third of these up to rounding are 2s, each contributing at least ℓ₋(t) sites. Thus the bottom density of (t+j)-tile starts is at most 3λ^(−j)/ℓ₋(t). A short V covers at most N₀ℓ₊(t) sites. Thus the probability that V is short is at most 3N₀M(t)λ^(−j). Choose j_t = ⌈C₁ log M(t)+C₂⌉, with C₁ > 1/log λ and C₂ large enough to make this probability at most 1/4. For large t the probability that F_{t+j_t} < b is at most 1/4, uniformly in j_t, since F_s → d. With probability at least 1/2 the containing tile therefore has N ≥ N₀ and bias at least b. Uniformity of the site within that tile yields

  Pr(F_t < a, F_{t+j_t} ≥ b) ≥ 1/(26M(t))  (t∈U).

Put v_i = E[(F_i−F_{i+1})²]. Orthogonality of reverse martingale increments gives E[(F_t−F_{t+j_t})²] = Σ_{i=t}^{t+j_t−1} v_i. Also Σ_{i≥H} v_i = E[(F_H−d)²] ≤ 2(1+d)ε_H. It follows that

  (b−a)²/(26M(t)j_t) ≤ (1/j_t) Σ_{i=t}^{t+j_t−1} v_i.

The length inequalities in [OR, (4)] give nondecreasing M. At large t its logarithm increases by at most .032 in one step (apply the mean bound of [FL, Lemma 4] to the shortest and longest tiles). Thus for t ≤ i < t+j_t, one has j_t ≤ j_i ≤ A₀ j_t for a constant A₀. There are at most j_i possible t for a fixed i, and each gives weight 1/j_t ≤ A₀/j_i. Summing the last displayed inequality over t∈U, t≥H proves the claimed estimate, since j_t is comparable to 1+log M(t).

If M is bounded, each summand is bounded below. If M(T)(1+log M(T)) = O(T), monotonicity gives |U∩[H,T]| ≤ A ε_H M(T)(1+log M(T)). For fixed H the initial interval contributes o(T). Let T tend to infinity and then let H tend to infinity. ∎

## References

- [ADE] F. Arbulú, F. Durand and B. Espinoza, *The Jacobs–Keane theorem from the S-adic viewpoint*, arXiv:2307.10663.
- [BKK] S. Bezuglyi, O. Karpel and J. Kwiatkowski, *Exact number of ergodic invariant measures for Bratteli diagrams*, arXiv:1709.00055.
- [CH] J. Cassaigne and R. Henry, *The complexity of smooth words over binary alphabets*, preprint, arXiv:2603.10733.
- [DB] J. Paglino, *The frequency of 2s in the Kolakoski sequence lies in [0.499975, 0.500025]*, this repository, [density/density-bound](../../density/density-bound/NOTE.md).
- [FL] J. Paglino, *If Dekking's law is not ergodic, its balanced components have mass at most 27/67*, this repository, [structure/free-levels](../free-levels/NOTE.md).
- [LC] J. Paglino, *Comparing the two sides of a cut in iterated run-length expansions*, this repository, [structure/local-comparison](../local-comparison/NOTE.md).
- [OH] J. Paglino, *One height controls the balance of all long smooth words*, this repository, [structure/one-height](../one-height/NOTE.md).
- [TT] J. Paglino, *A growth criterion for smooth tiles that implies Keane's conjecture*, this repository, [density/tile-theorem](../../density/tile-theorem/NOTE.md).

- [OR] J. Paglino, *Balance along one tower of the Kolakoski recursion*, this repository, [measures/one-ray](../../measures/one-ray/NOTE.md).
