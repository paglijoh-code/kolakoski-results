# One mean letter in every limit law of the Kolakoski sequence, under a condition on cancellation

**Author:** Johnny Paglino

**Abstract.** Let K = 1221121221… be the Kolakoski sequence. Take uniform sites in longer and longer prefixes of K, or in single rows of its self-generation, and pass to a limit law. We do not know that such a limit is ergodic. Let e_m be the largest difference between the biases (#2−#1)/length of the two halves when a pair 22 is expanded m+1 times. We prove: if Σe_m² < ∞, then almost all ergodic components of each limit law have the same mean letter. The mean may depend on the limit law. Under the same condition, the letter 2 has density 1/2 in K *if and only if* almost all components of all these laws have mean letter 3/2, and if and only if the biases of the rows tend to 0. If e_m = O(1/m), the bias of the tile of height k around a uniform site of a much larger tile is within t of the bias of the large tile, except on a share of sites that is exponentially small in k. **The condition Σe_m² < ∞ is not proved.** It is not even known that e_m → 0. So no density follows. We get an equivalent form of the density question, and only under this condition. Nothing follows for Dekking's conjecture. A model shows that three of the four facts behind the proof do not suffice under a weaker condition.

**Status.** All results are proved here by hand; the inputs are the ergodic theorem and the ergodic decomposition. Remark 8.1 alone is computer-assisted, through [DB]; no proof uses it. The hypotheses on e_m are open.
- *Version 1* had Theorems 1 to 3 under a stronger condition (H), see §1.6. Theorem 2(a) under a still stronger condition, with the argument by orthogonal increments, is in an earlier unpublished write-up made with AI research tools. A second one found the charging in §3.3 and the model of §7. The statement of Theorem 2 was proposed by a reader of these write-ups. An independent blind AI referee read the whole of version 1 line by line, rebuilt every proof in it and found no wrong step in the proofs of the theorems. The repairs asked for were applied and not read again.
- *New in version 2.* The step with the opposite column (Lemma 3), Theorem 1 with the plain sum of e_m², and a first form of the tail theorem are from a third unpublished write-up. An independent AI referee rebuilt these proofs, tested the inequalities with separate programs and found no gap. The same referee gave the constants 7 and 19, and Proposition 7 with the parts (b) and (c) of Theorem 5; the writer of this note is the first reader of these additions. The writer of this note rebuilt all proofs. The explicit constant in Theorem 5(a), and Corollary 6 in the printed form, are the writer's.
- *Reading of this text.* An independent blind AI referee read the whole of version 2 once, line by line, and rebuilt every proof in it, with most care Lemma 3 and its second use, the constants 7 and 19, Theorem 5 with its explicit constant, Proposition 7, Corollary 6 and the places where (S) replaces (H). The referee compared the statements quoted from our notes with their sources, but did not open [De] and [Ke], ran `check.sh`, and tested the new inequalities with a separate program. No wrong step was found. The repairs from that reading concern labels in the program and wording. They were not read again.

**Disclosure.** These results were discovered with AI research tools, directed by the author. For the checking of the proofs see the status.

---

## 1. Setting and results

### 1.1 Expansions, tiles, bias

One *expansion* of a word over {1,2} replaces each letter by a run of that length. Runs alternate between 1s and 2s, and the first letter of the new word is free. A *tile of height h* is the word that comes from one letter by h expansions. It is a *2-tile* if this letter is a 2. The free first letters y = y₁…y_h, from top to bottom, form its *column*. Each word on the way is a *row*; the letter itself has height h, and the last row has height 0. A letter of a tile at height i < h has its own column: the first letters of its own expansions. All letters below it form its tile, and the number of its sites at height 0 is its *mass*.

For |y| = h let L_h(y) ≤ 2^h be the length of the 2-tile with column y. The *bias* of a word is (#2−#1)/length, so its mean letter is (3+bias)/2. Let ψ_h(y) be the bias of the 2-tile with column y, and ψ_0 = 1. C exchanges 1 and 2, also in columns.

K is its own expansion with first letter 1. Let P(x) = K₁+…+K_x and N_H = P^H(2), so N_0 = 2, N_1 = 3, N_2 = 5. The *row* I_H is K on the sites in (N_H, N_{H+1}]. As I_0 is the letter K_3 = 2, the row **I_H is a 2-tile of height H**. Let m_H be its bias.

### 1.2 The constants e_m and the condition

For m ≥ 0 put

  e_m = max_{|y|=m+1} |ψ_{m+1}(y)−ψ_{m+1}(Cy)|.

A pair 22 with a cut in its middle has columns y and, read to the left, Cy (§2). So e_m is the largest difference between the biases of its two halves after m+1 expansions. It is the e_m of [LC, §9]. The condition is

> **(S)** Σ_{m≥0} e_m² < ∞.

> **Proposition 1 (when (S) holds).** (S) holds if e_m = O(m^{−α}) for some α > 1/2. It also holds if condition (H) of version 1 holds (§1.6).

**(S) is not proved.** It is not even known whether e_m → 0. The computed values e_6 = .2968, e_10 = .1176, e_14 = .0394, e_18 = .0167 [LC, §9.5] say nothing about large m.

### 1.3 Results

For k ≥ 8 put

  Δ_k = 121·(0.892)^k + 19·Σ_{m≥⌈k/4⌉−1} e_m².

Under (S), Δ_k → 0 as k → ∞.

> **Theorem 1 (tiles; no hypothesis).** Let T be a 2-tile of height H, with any column. Draw a site of T uniformly. Let M_j be the bias of the tile of height j that contains it. Then E|M_H−M_k|² ≤ Δ_k for 8 ≤ k ≤ H.

The bound is uniform in H and in the column. It is of use only if (S) holds.

A *prefix limit* is a weak limit, along some M → ∞, of the law of K_sK_{s+1}K_{s+2}… with s uniform in {1, …, M}. A *row limit* is the same with s uniform in I_H, along some H → ∞. These are shift-invariant laws on {1,2}^ℕ. They exist by compactness. In this note *limit law* means one of these two kinds. Averages over many rows, which are also called limit laws in [LL, §1.2], mix rows with possibly different biases; Theorem 2(a) is not claimed for them. For such a law μ let b(μ) = ∫x₁dμ be its mean letter.

> **Theorem 2.** Suppose that (S) holds.
> - (a) *One mean.* Let μ be a prefix limit or a row limit. Then almost all ergodic components of μ have the mean letter b(μ). The number b(μ) may depend on μ.
> - (b) *Rows decide.* m_H−m_{H−1} → 0. For N_H < M ≤ N_{H+1} the mean of K₁, …, K_M is (3+m_H)/2+o(1) as H → ∞. So the letter 2 has a density in K if and only if m_H converges.
> - (c) *Density 1/2.* The following are equivalent.
>   - (1) The letter 2 has density 1/2 in K.
>   - (2) m_H → 0.
>   - (3) For every prefix limit, almost all ergodic components have mean letter 3/2.
>   - (4) For every row limit, almost all ergodic components have mean letter 3/2.
>
>   (3) ⇒ (1) and (4) ⇒ (2) need no hypothesis.

Whether (1) holds is Keane's question [Ke]. Without (S) we do not know that (1) implies (3): density 1/2 could come from components with means above and below 3/2. Under (S) this cannot happen.

Let X be the set of two-sided sequences over {1,2} whose iterated run-length sequences all exist and are over {1,2}. It is closed and shift-invariant.

> **Theorem 3 (laws not tied to K).** Suppose that (S) holds. Let μ be a weak limit of ergodic shift-invariant laws on X. Then almost all ergodic components of μ have the mean letter b(μ).

> **Proposition 4 (barrier model).** Let s_i ∈ (0,1), i ≥ 2, with s_i → 0 and Σs_i² = ∞. Put ε_j = 2^{−j}+Σ_{i: 2^i>j} s_i·2^{j−2^i}. Then the block sums Σ_{2^i≤j<2^{i+1}}ε_j tend to 0. There are H_n > k_n → ∞ and signs x^{(n)} ∈ {±1}^{2^{H_n}} as follows. Let f_j(p) be the mean of x^{(n)} over the dyadic block of the sites t with p2^j ≤ t < (p+1)2^j.
> - *Neighbours and heights:* |f_j(p+1)−f_j(p)| ≤ 14ε_j and |f_{j+1}(⌊p/2⌋)−f_j(p)| ≤ 7ε_j, for all n, j and p.
> - *The energy escapes:* for a uniform site t and M_j = f_j(⌊t/2^j⌋), E|M_{H_n}−M_{k_n}|² > 0.07 for all large n.

If e_m = O(1/m), more is true than Theorem 1: large deviations are exponentially rare. Let N_k = P^k(2) as in §1.1, and c = 5·10⁻⁷. Let T, the uniform site of T, and M_j be as in Theorem 1, and write Pr_T for the probability.

> **Theorem 5 (tails).**
> - (a) Let A ≥ 0 and m·e_m ≤ A for all large m. There is a k₀, which depends only on the sequence (e_m) and on A, such that for all 2-tiles T, H ≥ k ≥ k₀ and 0 < t ≤ 2
>
>     Pr_T(|M_H−M_k| ≥ t) ≤ 3·exp(−c·t²k/(1+A²)).
> - (b) Let e_m = o(1/m), and fix t with 0 < t < 2/3. Then the supremum of Pr_T(|M_H−M_k| ≥ t), over all 2-tiles T of all heights H ≥ k, is N_k^{−1+o(1)} as k → ∞.
> - (c) Let e_m = o(1/m), t > 0 and C < ∞. For all k ≥ k₀(C, t), all H ≥ k and all T, the probability that |M_H−M_k| ≥ t *and* the tile of height k is a 2-tile is at most e^{−Ck}.

As N_k lies between (4/3)^{k−1} and 2^{k+1}, the rate in (b) is exponential and no better. The tiles that cap it have a single letter 1 as tile of height k. By (c) there is no such cap for 2-tiles.

For j ≤ H and a word v let p(v) be the probability that a uniform site of the row I_H lies in a tile of height j that is the word v. Put ω_j(H) = Σ_v min(p(v), p(Cv)), the share of sites in tiles of height j that can be matched with complementary tiles. Let ω′_j(H) be the same sum over the words v that are 2-tiles.

> **Corollary 6 (complementary tiles in K).**
> - (a) Under the hypothesis of Theorem 5(a), ω_j(H) ≤ 6·exp(−c·m_H²j/(1+A²)) for H ≥ j ≥ k₀. So K has density 1/2 of the 2s if there are j(H) ≤ H with j(H) → ∞ and log(1/ω_{j(H)}(H)) = o(j(H)) as H → ∞.
> - (b) Let e_m = o(1/m). Then K has density 1/2 of the 2s if there are C < ∞ and j(H) ≤ H with j(H) → ∞ and ω′_{j(H)}(H) ≥ e^{−C·j(H)} for all large H.

**These inputs on ω are not known**, and we do not know whether density 1/2 implies them.

### 1.4 What this does not say

- *No density.* (S) and the rates in Theorem 5 are open worst-case statements on all columns. Theorem 2 turns the density question into (2), (3) or (4), but only under (S), and it proves none of them. Corollary 6 needs a second open input.
- *No argument from (S) that also works over the alphabet {1,3} can give the value 1/2.* There the analogue of e_m decays exponentially, so the analogue of (S) is true. But the bias of the tiles of the letter 3 with all first letters 3 tends to 0.2055… and not to 0 [LC, Proposition 11].
- *Different limits may have different means* in Theorem 2(a), as far as we know, even under (S).
- *Rows of K.* The supremum in Theorem 5(b) is over all tiles. We do not claim that a row of K comes near it.
- *Nothing* follows for Dekking's conjecture [De], that K contains every smooth word (every finite word that occurs in a sequence of X).

### 1.5 Laws

| Statement | Sampling law |
|---|---|
| e_m, (S), Proposition 1, Lemmas 1 to 3 | worst case over all columns; no law |
| Theorem 1 and §3 | uniform site at height 0 of one fixed 2-tile. A letter at height j is then met with probability proportional to its mass |
| Theorem 2, rows | uniform site of I_H, H → ∞; then the ergodic decomposition of the limit law |
| Theorem 2, prefixes and densities | uniform site of a prefix (letter counting). **Two changes of law**, both in §5.3: the uniform law on K₁…K_M is at most 2 times the uniform law on K₁…K_{N_{H+1}}; the latter is a mixture of uniform laws on rows |
| Theorem 3 | place 0 under an ergodic law on X, that is, a uniform site; in §6 it is replaced by a uniform site of a long window of a typical point (ergodic theorem), and this by a uniform site of each tile in it, tiles weighted by mass; at the end the component law of μ |
| Proposition 4 | uniform site of a dyadic interval; the model gives no law on K |
| Theorem 5, Proposition 7 | uniform site of one fixed 2-tile, any column. Given the tile of height j+1 that contains it, and all larger ones, the site is uniform in this tile |
| Corollary 6, (9.1) | uniform site of I_H; a tile of height j is met with probability proportional to its mass. The density statements then use Theorem 2(c) with its changes of law |

The letter at height j above the site is a random ancestor, chosen by mass. No random cut, no ancestor chosen uniformly in its row, and no fair choice of first letters is used.

### 1.6 What is known, and credit

- If Σe_m < ∞, then every sequence of X and K have a frequency of 2s [LC, Corollary 10]. (S) asks for much less and gives less. (S) has another consequence, for length-weighted laws of first letters [CA, §8]. We found no implication between that result and Theorem 2.
- *Condition (H) of version 1.* Let R_m ≥ 1 be the largest quotient L_n(x)/L_n(Cx) for n ≤ m and |x| = n. Version 1 supposed

  (H) Σ_{i≥0} min{ (Σ_{2^i≤m<2^{i+1}}e_m)², Σ_{2^i≤m<2^{i+1}}(1+log R_m)·e_m² } < ∞.

 So (H) implies (S), and Theorems 1 to 3 below contain those of version 1. Under a bound e_m = O(m^{−α}) alone, version 1 needed α > 2/3, and now α > 1/2 is enough.
- For weak limits of ergodic laws on X, the conclusion of Theorem 3 is proved in [EN, Proposition 8] under each of three conditions (E1), (E2), (E3). Each of them implies (S). New in Theorem 3 are the weaker condition and the way through Theorem 1. The last step of §6 is [EN, Lemma 9.1]. Theorem 3 shows that condition (M) of [EN, Theorem 7] follows from (S).
- That nested means have orthogonal increments is standard, and so is the weighted Cauchy–Schwarz inequality. The exponential Markov inequality for sums with small conditional moments, used in §8, is standard too. Lemma 1 collects facts from [LC, §2.1, Lemma 1, (7.1) and §9.1]. Lemma 2 sharpens [LC, Lemma 7(a)] for the first letters that occur here.
- Apart from [EN], we did not find Theorems 1 to 3, Theorem 5 or Proposition 4 in the literature or in our earlier notes. The search was short: three web searches for version 1 and one for version 2 (frequencies in S-adic and hierarchical systems, invariant measures and density for K, square-summable increments of nested means, exponential tails for such increments) and our own list of papers on K.

## 2. Tools

**Crossing a letter.** Let y be the column at a cut: y_i is the letter right of this cut, i rows below. Let the next letter be c, and let g_c(y) be the column at the cut after c. For a letter i, with i′ = 3−i,

  g_c(iu) = i′·g_i^c(u).                  (2.1)

Indeed c becomes a run of c letters i. The next run has the letter i′, and in the lower row its cut is reached from the column u by crossing the letter i exactly c times. In particular g_c changes the first letter. A letter 2 with column iu therefore has two children i, with columns u and g_iu. A letter 1 with column iu has one child i, with column u.

**Lemma 1.** Let |y| = h.
- (a) A letter c with column y, read backwards, is a letter c with column Cg_c(y). So L_h(Cg₂y) = L_h(y) and ψ_h(Cg₂y) = ψ_h(y). Also g₂Cg₂ = C.
- (b) L_h(y) ≥ 2+(4/3)^{h−3} for h ≥ 3.

*Proof.* (a) A tile read backwards is a tile. Its column consists of the last letters of the rows of the given tile. The last letter i rows below is the opposite of the letter right of the cut behind it, and that letter is the i-th letter of g_c(y). Reading backwards twice gives Cg₂Cg₂y = y, that is, g₂Cg₂y = Cy.

(b) A 2 becomes 11 or 22. Then 11 becomes 12 or 21, with letter sum 3, and 22 becomes a word of length 4. So L_3 ≥ 3. A row with run lengths 1 and 2 contains no 111. The length of a row is the letter sum of the row above it. So a row of length l is followed by one of length at least l+⌊l/3⌋ ≥ (4l−2)/3. Hence L_{h+1}−2 ≥ (4/3)(min L_h−2). ∎

**Lemma 2 (a new first letter).** For n ≥ 2 and |v| = n−1,

  |ψ_n(1g₂v)−ψ_{n−1}(v)| ≤ e_{n−1}+e_{n−2}.

*Proof.* By definition ψ_n(1g₂v) and ψ_n(2Cg₂v) differ by at most e_{n−1}. A 2 with column 2Cg₂v has two children 2, with columns Cg₂v and g₂Cg₂v = Cv. Their biases are ψ_{n−1}(Cg₂v) = ψ_{n−1}(v) and ψ_{n−1}(Cv). So ψ_n(2Cg₂v), a weighted mean of the two, differs from ψ_{n−1}(v) by at most e_{n−2}. ∎

**Waiting letters.** Let |u| = a ≥ 0. For i ≥ 0 let T_i(u) be the 2-tile of height a+1+i with column 2^i1g₂u, N_i(u) its mass, and

  D_i(u) = |bias of T_i(u) − ψ_a(u)|.

T_i(u) is the first child of T_{i+1}(u), so N_i(u) increases with i.

**Lemma 3 (the opposite column).** Let |u| = a, w = L_a(u) and v = Cg₂u. Then L_a(v) = w, ψ_a(v) = ψ_a(u) and Cg₂v = u. For i ≥ 2

  D_i(u) ≤ e_{a+i}+[N_{i−2}(v)/(w+N_{i−2}(v))]·D_{i−2}(v).           (2.2)

If i ≥ 4 and N_{i−4}(u) ≤ w, then

  D_i(u) ≤ e_{a+i}+e_{a+i−2}+½D_{i−4}(u).                   (2.3)

*Proof.* The first claims are Lemma 1(a); Cg₂v = Cg₂Cg₂u = u. The column opposite to 2^i1g₂u is 1^i2v, as Cg₂u = v. By definition the biases of the two 2-tiles with these columns, of height a+1+i, differ by at most e_{a+i}. The 2 with column 1^i2v has two children 1. By (2.1) their columns are 1^{i−1}2v and g₁(1^{i−1}2v) = 2^{i−1}1g₂v. The first child becomes a 2 with column v, at height a. Its mass is w and its bias is ψ_a(v) = ψ_a(u). The second child becomes, one step below, a 2 with column 2^{i−2}1g₂v, so its tile is T_{i−2}(v). Hence the bias of the opposite tile differs from ψ_a(u) = ψ_a(v) by exactly N_{i−2}(v)/(w+N_{i−2}(v)) times D_{i−2}(v). This proves (2.2).

For i ≥ 4 apply (2.2) with v in place of u and i−2 in place of i. As Cg₂v = u, this gives D_{i−2}(v) ≤ e_{a+i−2}+[N_{i−4}(u)/(w+N_{i−4}(u))]·D_{i−4}(u). The bracket is at most ½ if N_{i−4}(u) ≤ w. The bracket in (2.2) is at most 1. ∎

Only the second use of (2.2) needs the factor ½. Nothing is assumed on the size of N_{i−2}(v). "Opposite" refers to the column; the word at height 0 need not be the complement.

## 3. Proof of Theorem 1

T is a fixed 2-tile of height H, and |·| is mass. Write η_h = e_{h−1} for h ≥ 1, the constant that belongs to height h.

### 3.1 Energy of one split

T is divided into its tiles of height j+1, and these into tiles of height j. M_j is the conditional mean of the sign +1 (for a 2) or −1 (for a 1) at the site, given its tile of height j. So the increments M_{j+1}−M_j are orthogonal, and

  E|M_H−M_k|² = |T|^{−1} Σ_{j=k}^{H−1} Σ_P 𝓔(P),  𝓔(P) = (m₁m₂/(m₁+m₂))·(β₁−β₂)²,    (3.1)

where P runs over the letters 2 at height j+1, and m₁, m₂ and β₁, β₂ are the masses and biases of its two children. A letter 1 has one child and contributes nothing.

**Children 22.** Their columns are u and g₂u, |u| = j. As ψ_j(u) = ψ_j(Cg₂u), the biases differ by at most η_j. So 𝓔(P) ≤ ¼|P|η_j². For each j these P are disjoint. They contribute at most ¼Σ_{j=k}^{H−1}η_j² to (3.1).

**Children 11.** Their columns are x and g₁x, |x| = j, and the first letters of these are different. Reading P backwards exchanges the children and changes no mass and no bias. So we may assume x₁ = 1. Then x = 1^l2u with l ≥ 1 and |u| = a = j−l−1 ≥ 0, or x = 1^j.

*The waiting child.* Let x = 1^l2u. The first child is a single letter 1 at the heights j, …, a+1 and a single letter 2 with column u at height a. Its mass is w = L_a(u), and its bias is ψ_a(u).

*Its sibling.* By (2.1) the sibling has column g₁(1^l2u) = 2^l1g₂u. One step below, it is the 2-tile T_{l−1} = T_{l−1}(u) of §2. For 0 ≤ i ≤ l−1 the tile T_i = T_i(u) starts at the cut between the two children. It is a letter at height a+1+i, and it stands next to the waiting child. Write N_i = N_i(u) and D_i = D_i(u). Let n_i = N_{i+1}−N_i be the mass of the second child of T_{i+1}, and p_i = n_i/N_{i+1}. So |β₁−β₂| = D_{l−1}. The children of T_{i+1} are 22, so their biases differ by at most η_{a+1+i}, and the biases of T_{i+1} and T_i differ by at most p_iη_{a+1+i}. With Lemma 2 for n = a+1 we get, if a ≥ 1,

  D_0 ≤ η_a+η_{a+1},  D_{i+1} ≤ D_i+p_iη_{a+1+i}.             (3.2)

### 3.2 Waiting children that are small

Suppose that a < j/4, or x = 1^j (then w = 1). As |β₁−β₂| ≤ 2, 𝓔(P) ≤ 4w ≤ 4·2^{j/4}. The sibling is a 2-tile of height j−1 ≥ 3, so |P| ≥ (4/3)^{j−4} by Lemma 1(b). As 2^{1/4}·¾ < 0.892 and 4(4/3)⁴ < 13, we get 𝓔(P) ≤ 13·(0.892)^j|P|. In total these P contribute at most Σ_{j≥k}13·(0.892)^j ≤ 121·(0.892)^k to (3.1).

**From now on a ≥ j/4.** As j ≥ k ≥ 8, a ≥ 2. Call such a P, with its waiting child, an *episode*.

### 3.3 Charging

> **(Ch1)** *Fix h. The waiting children of the episodes with a ≤ h ≤ j−1, taken as letters at height h, are different letters. So their masses w add up to at most |T|.*

*Proof.* Let q be such a letter. Going up from q, each ancestor below P has only one child, and P has two. So P is the lowest ancestor of q with two children. Thus q determines P. ∎

> **(Ch2)** *Fix h. A letter q at height h is the second child of T_{i+1}, h = a+1+i, for at most one episode.*

*Proof.* The parent of q is T_{i+1}. It stands next to the waiting child of the episode, and q is its child on the side away from it. So q determines the waiting child as a letter at height h+1. As i ≤ l−2, h+1 ≤ j−1, and (Ch1) at height h+1 determines the episode. ∎

### 3.4 One episode

> **Claim.** *Let a ≥ 1, and let i ≤ l−1 be 0 or such that N_i ≤ w. Then*
>
>   D_i² ≤ 7·Σ_{h=a}^{a+1+i} η_h².                    (3.3)

*Proof.* Let i ≤ 3. By (3.2) D_i is at most η_a+(1+p_0)η_{a+1}+p_1η_{a+2}+p_2η_{a+3}, without the terms p_{i′} with i′ ≥ i. The squares of the coefficients add up to at most 1+4+1+1 = 7. Use Cauchy–Schwarz.

Let i ≥ 4 and N_i ≤ w. Then N_{i−4} ≤ N_i ≤ w, so (3.3) holds for i−4 by induction, and (2.3) applies: D_i ≤ η_{a+1+i}+η_{a−1+i}+½D_{i−4}. As (x+y+z/2)² ≤ 4(x²+y²)+z²/2, D_i² ≤ 4(η²_{a+1+i}+η²_{a−1+i})+(7/2)Σ_{h=a}^{a+i−3}η_h². The two new heights are above a+i−3. ∎

Now take an episode. Let q be the last i ≤ l−1 with N_i ≤ w, and q = 0 if there is none. By (3.2) D_{l−1} ≤ D_q+Σ_{i=q}^{l−2}p_iη_{a+1+i}. By Cauchy–Schwarz with the weights w/N_{i+1},

  w(Σ_{i=q}^{l−2}p_iη_{a+1+i})² ≤ (Σ_{i=q}^{l−2}n_iw/N_{i+1}²)·Σ_{i=q}^{l−2}n_iη²_{a+1+i}.

The first factor is at most 2. Indeed N_{i+1} > w for all i ≥ q that occur. The term i = q is n_qw/N_{q+1}² < 1. For i > q also N_i > w, the term is at most w∫_{N_i}^{N_{i+1}}dz/z², and these terms add up to at most 1. With (3.3) for i = q and (x+y)² ≤ 2x²+2y²,

  w(β₁−β₂)² ≤ 14w·Σ_{h=a}^{j−1}η_h²+4Σ_{i=q}^{l−2}n_iη²_{a+1+i}.         (3.4)

Here a+1+q ≤ a+l = j−1.

### 3.5 Sum over all episodes

As m₁m₂/(m₁+m₂) ≤ w, 𝓔(P) ≤ w(β₁−β₂)². Sum (3.4) over all episodes with k ≤ j < H. For each h the coefficient of η_h² is at most 14|T| from the first sum, by (Ch1), and at most 4|T| from the second, by (Ch2). Children 22 add at most ¼|T|. The total is at most 19|T|. All heights that occur satisfy h ≥ a ≥ k/4, or h = j ≥ k for children 22. So m = h−1 ≥ ⌈k/4⌉−1. With (3.1) and §3.2 this proves Theorem 1. ∎

## 4. Proof of Proposition 1

The first case is clear. In the second, both numbers in the minimum of block i are at least Σ_{2^i≤m<2^{i+1}}e_m², because e_m ≥ 0 and log R_m ≥ 0. Sum over i. ∎

## 5. Proof of Theorem 2

Assume (S). Then Δ_k → 0 and e_m → 0. The proof uses nothing else on the e_m.

### 5.1 Neighbouring rows

For i ≥ 1 let κ_i be the letter of K right of the cut P^i(2), and let κ = κ₁κ₂…. As K is its own expansion, the cut p goes to the cut P(p) one row below. So κ is the column of K_3 at the cut 2, and m_H = ψ_H(κ₁…κ_H). The next cut is 3 = P(2). Its column is κ₂κ₃…, and it is also g₂κ, as it is reached by crossing K_3 = 2. Finally κ₁ = K_4 = 1. So κ₁…κ_H = 1g₂(κ₁…κ_{H−1}), and Lemma 2 gives

  |m_H−m_{H−1}| ≤ e_{H−1}+e_{H−2} → 0 (H ≥ 2).             (5.1)

### 5.2 Rows

For a sequence x let A_N(x) = N^{−1}Σ_{t=1}^N(2x_t−3), the bias of its first N letters. For a site s of K write A_N(s) for the bias of K_s…K_{s+N−1}. Let 8 ≤ k ≤ l, and let s be a uniform site of the row I_l. All sites from I_l on lie in tiles of height k of the rows I_l, I_{l+1}, …. Let M_k(t) be the bias of the tile of t.

Replace each sign in the window by M_k. The sum over a tile inside the window does not change. At most two tiles are cut by its ends. Each has at most 2^k sites, so each costs at most 2·2^k. Hence A_N(s) differs from N^{−1}Σ_{t<N}M_k(s+t) by at most 4·2^k/N, and

  E|A_N(s)−m_l|² ≤ (2/N)Σ_{t<N}E|M_k(s+t)−m_l|²+32·4^k/N²
        ≤ 2Δ_k+8N/|I_l|+32·4^k/N².             (5.2)

The second step uses Theorem 1 for I_l: for each t, s+t runs through different sites of I_l, except for at most N values of s, where the square is at most 4.

*(a) for rows.* Let μ be a limit of the laws of rows I_l along a sequence of l. Pass to a subsequence with m_l → m. A_N is continuous and |I_l| → ∞ by Lemma 1(b). So ∫|A_N−m|²dμ ≤ 2Δ_k+32·4^k/N² for all k ≥ 8 and N. Let N → ∞. By the ergodic theorem A_N(x) tends in L²(μ) to 2b(ξ)−3, where ξ is the ergodic component of x. Then let k → ∞. We get 2b(ξ)−3 = m for almost all components ξ.

### 5.3 Prefixes

Let N_H < M ≤ N_{H+1}. Since P(x) ≤ 2x, N_{H+1} ≤ 2N_H < 2M. So the uniform law on the sites 1, …, M is at most 2 times the uniform law U_H on the sites 1, …, N_{H+1} (*first change of law*). U_H is the mixture of the uniform laws on the rows I_l, l ≤ H, and on the sites 1, 2, with weights proportional to the lengths (*second change of law*). Fix r. K contains no 111, so P(x) ≥ x+⌊x/3⌋ ≥ (4x−2)/3, that is P(x)−2 ≥ (4/3)(x−2). The rows with l ≤ H−r and the sites 1, 2 have the weight N_{H−r+1}/N_{H+1} ≤ (3/4)^r+2/N_{H+1}. For the r other rows m_l−m_H → 0 as H → ∞, by (5.1). With |A_N−m_H|² ≤ 2|A_N−m_l|²+2|m_l−m_H|² and (5.2),

  limsup_H E_{U_H}|A_N−m_H|² ≤ 4(3/4)^r+4Δ_k+64·4^k/N².

This holds for all r, so the term with r can be omitted. For uniform s in {1, …, M} and H = H(M) with N_H < M ≤ N_{H+1} we get

  limsup_M E|A_N(s)−m_{H(M)}|² ≤ 8Δ_k+128·4^k/N².            (5.3)

*(a) for prefixes.* Pass to a subsequence with m_{H(M)} → m and argue as in §5.2 with (5.3).

*(b)* The first claim is (5.1). Let β_M be the bias of K₁…K_M. The mean of A_N(s) over s = 1, …, M differs from β_M by at most 2N/M. So |β_M−m_{H(M)}| ≤ 2N/M+(E|A_N(s)−m_{H(M)}|²)^{1/2}. By (5.3) its limsup is at most (8Δ_k+128·4^k/N²)^{1/2}. Let N → ∞ and then k → ∞. The limit is 0. The mean letter of K₁…K_M is (3+β_M)/2 and the share of 2s is (1+β_M)/2, which gives the rest.

*(c)* (1) ⟺ (2) is (b). *(1) ⇒ (3):* under (1) every prefix limit μ has b(μ) = 3/2. Apply (a). *(3) ⇒ (1):* b(μ) is the average of the mean letters of the components of μ. So every prefix limit has mean 3/2. By compactness the means of the prefixes tend to 3/2. *(2) ⟺ (4)* is the same for rows, as the row limits have the means (3+lim m_H)/2. For (3) ⇒ (1) and (4) ⇒ (2) neither (a) nor (S) was used. ∎

## 6. Proof of Theorem 3

Let x ∈ X. For each j the letters of the j-th run-length sequence of x divide ℤ into tiles of height j. Such a tile has at most 2^j sites. Whether a cut is a cut between tiles of height j, and which letter such a tile comes from, is read from a bounded window, by induction on j. So the bias M_j(x) of the tile of height j that contains the site 0 is a continuous function on X.

**One ergodic law.** Let ξ be an ergodic law on X, c = 2b(ξ)−3, and k ≥ 8. We show

  ∫|M_k−c|²dξ ≤ Δ_k.                        (6.1)

By the ergodic theorem, integrals are averages over long windows of ξ-almost every x. Let H > k. Up to two end tiles, a long window consists of tiles of height H. A letter 1 at height H is a single letter until it becomes a 2, at some height a, or it stays a 1 down to height 0. So its tile is a 2-tile of height a, or a single letter. By Theorem 1 the sum of |M_k−M_H|² over a 2-tile of height H, or over the tile of a 1 with a ≥ k, is at most Δ_k times the mass. The other tiles of 1s have at most 2^k sites. There is no 111 at height H, so there are at most two such tiles for each 2-tile of height H, up to a bounded number, and a 2-tile has at least (4/3)^{H−3} sites. So the short tiles cover a share of at most 2·2^k(3/4)^{H−3}. Hence

  ∫|M_k−M_H|²dξ ≤ Δ_k+8·2^k(3/4)^{H−3}.                (6.2)

*M_H → c in L²(ξ) as H → ∞.* Let A_N(s) be the bias of the N letters of x from site s on. On a tile T of height H the mean of A_N(s) over s ∈ T differs from the bias M_H of T by at most 2N/|T|. So |M_H−c|² ≤ (2/|T|)Σ_{s∈T}|A_N(s)−c|²+8N²/|T|². Average over a long window: ∫|M_H−c|²dξ ≤ 2∫|A_N−c|²dξ+∫min(4, 8N²/|T|²)dξ, with T the tile of 0 (the left side is at most 4, so the minimum is allowed). By the count above, |T| → ∞ in probability as H → ∞. So limsup_H∫|M_H−c|²dξ ≤ 2∫|A_N−c|²dξ, and this tends to 0 as N → ∞ by the ergodic theorem.

With (6.2) this gives (6.1).

**The limit.** Let ergodic ξ_n → μ. Then b(ξ_n) → b(μ). M_k is continuous, so (6.1) gives ∫|M_k−(2b(μ)−3)|²dμ ≤ Δ_k. Almost every ergodic component ξ of μ is a law on X. By (6.1) for ξ, M_k → 2b(ξ)−3 in L²(ξ). So, integrating over the components with bounded convergence, ∫|2b(ξ)−2b(μ)|² ≤ lim_kΔ_k = 0. ∎

## 7. Where the method stops: the model

### 7.1 Proof of Proposition 4

*Block sums.* For 2^i ≤ j < 2^{i+1} only i′ > i occur in ε_j. The term i′ adds at most s_{i′}2^{2^{i+1}−2^{i′}} to the block sum. So the block sum is at most 2max_{i′>i}s_{i′}+2^{1−2^i} → 0.

*The signs.* Choose i_n → ∞ and t_n > i_n with 1 ≤ Σ_{i_n<i≤t_n}s_i² ≤ 2. Put I = {i_n+1, …, t_n}, k = k_n = 2^{i_n}, H = H_n = 2^{t_n}, and for 0 ≤ t < 2^H

  θ(t) = Σ_{i∈I}s_i·cos(2πt/2^{2^i}), g(t) = ½sin θ(t).

Let G(r) = Σ_{t<r}g(t). Let X(r) be the integer in (G(r)−1, G(r)+1] with the parity of r. Then X(r+1)−X(r) is odd and lies in (−3,3), so it is ±1. This is the sign x_r. The sums of x and g over an interval differ by less than 2. So f_j(p) differs from the mean of g over its block by at most 2^{1−j}.

*Neighbours.* Fix j and write θ = θ_lo+θ_hi, where θ_lo has the terms with 2^i ≤ j. The periods of θ_lo divide 2^j. So the mean c_j of e^{iθ_lo} over a block does not depend on the block. On one block, and between the starts of two neighbouring blocks, θ_hi changes by at most 2πΣ_{2^i>j}s_i2^{j−2^i} ≤ 2πε_j. So the mean of g over block p is ½Im(e^{iθ_hi(p2^j)}c_j) up to πε_j, and the main term changes by at most πε_j from p to p+1. Altogether |f_j(p+1)−f_j(p)| ≤ 2·2^{1−j}+3πε_j ≤ 14ε_j.

*Heights.* f_{j+1}(⌊p/2⌋) is the mean of f_j(p) and of f_j at the other half. So the difference is at most half of 14ε_j.

*Energy.* At j = k no i ∈ I has 2^i ≤ j. So θ_lo = 0, and M_k = ½sin θ(t)+o(1) uniformly. Let t be uniform. Given t modulo 2^{2^{i−1}}, the number t/2^{2^i} mod 1 is uniform on 2^{2^i−2^{i−1}} equally spaced points. The mean of e^{iλs_i cos 2πφ} over these φ is J₀(λs_i) up to 2πλs_i2^{−2^{i−1}}, where J₀ is the Bessel function. Taking the i ∈ I one after the other, from the largest down, we get for λ = 1, 2

  E e^{iλθ} = Π_{i∈I}J₀(λs_i)+o(1).

The product is real. So M_H = ½E sin θ+o(1) = o(1). For 0 ≤ z ≤ 1, 0 < J₀(z) ≤ e^{−z²/4}. For large n this applies to z = 2s_i, so E cos 2θ ≤ e^{−1}+o(1). By orthogonality

  E|M_H−M_k|² = E M_k²−M_H² = ⅛(1−E cos 2θ)+o(1) ≥ ⅛(1−e^{−1})+o(1) > 0.07. ∎

### 7.2 What the model shows

The proof in §3 uses expansions through four facts: bounds for the biases of neighbouring tiles and of consecutive heights by terms e_m, orthogonality, masses, and the comparison of a tile with the tile of the opposite column (Lemma 3). The last one removes the factor 1+log R_m of version 1. It is needed only when the two children of a split have very different masses.

In the model the bounds hold with 14ε_j, orthogonality holds, and all masses at one height are equal. So the first three facts alone give an energy bound C·Σε_j². In the model Σε_j² = ∞, because ε_j ≥ s_i/2 at j = 2^i−1, and the energy between two heights k_n and H_n that tend to infinity stays above 0.07. The block sums of ε_j tend to 0. So **no argument from the first three facts alone can replace (S) by the condition that the block sums Σ_{2^i≤m<2^{i+1}}e_m tend to 0, or by Σe_m^p < ∞ with some p > 2**. (For the second claim take s_i = i^{−1/2}, i ≥ 2: then Σε_j^p < ∞ for every p > 2.)

The model is not made of expansions. It ignores that lengths are letter sums and that one rule makes all heights. It is no counterexample to Theorem 2(a) without (S). It also says nothing about arguments that use the opposite column in splits with equal masses.

## 8. Exponential tails

### 8.1 An explicit form

> **Proposition 7.** Let 0 < ε ≤ 1/8 and k ≥ 8, and let B > 0 be such that h·η_h ≤ εB for all h ≥ εk. Put
>
>   r = 40·4^{εk}/N_k,  G(t) = 2·exp(−k·min{ t²/(6624B²), t/(8B) }).
>
> Let T be a 2-tile of height H ≥ k, and 4r ≤ t ≤ 2. Then
> - (i) Pr_T(|M_k−M_H| ≥ t) ≤ r+G(t);
> - (ii) Pr_T(the tile of height k is a 2-tile, and |M_k−M_H| ≥ t) ≤ 50·(0.892)^{k/ε}+G(t).

*Proof.* The site is uniform in T. Let k ≤ j < H, and let P be the letter at height j+1 above the site. Given P and all larger tiles, the site is uniform in the tile of P. If P is a 1, M_j = M_{j+1}. If P is a 2, let p be the share of one of its children, chosen below, and d the difference of the two biases in size. Then X_j = M_j−M_{j+1} has mean 0 given P. Its size is (1−p)d with probability p, and pd with probability 1−p. In a split 11 we use the notation of §3.1 with j as the height of the children, and p is the share of the waiting child. Call a split 11 *light* if a < εj, or if x = 1^j.

**The share in a light split.** In all splits 11 with x = 1^l2u,

  p ≤ 4·4^a/N_j, and p ≤ 2/N_j if x = 1^j.                 (8.1)

To see this, note that K_2 = 2 has the column 22…2 at the cut 1, because P(1) = 1. So the 2-tile with column 2^n is the word K_2…K_{N_n}, of mass N_n−1. Lengths do not decrease from one row to the next. So the sibling, a 2-tile with column 2^{l−1}1g₂u, has mass at least N_{l−1}−1, where l−1 = j−a−2. As P(x) ≤ 2x, N_{j−a−2} ≥ 2^{−a−2}N_j. The waiting child has mass w ≤ 2^a. So p ≤ 2^a/(2^a+2^{−a−2}N_j−1) = 4·4^a/(4·4^a+N_j−4·2^a) ≤ 4·4^a/N_j. If x = 1^j, then w = 1 and the sibling has mass N_{j−1}−1. So p = 1/N_{j−1} ≤ 2/N_j.

So p ≤ 4·4^{εj}/N_j in every light split. By P(x)−2 ≥ (4/3)(x−2) (§5.3) and N_8 = 50, N_j ≥ (4/3)^{j−k}(N_k−2) ≥ (48/50)(4/3)^{j−k}N_k. As 4^ε·¾ ≤ 2^{1/4}·¾ < 0.89191,

  Σ_{j≥k}4·4^{εj}/N_j ≤ 4·(50/48)·(1−0.89191)^{−1}·4^{εk}/N_k ≤ r.       (8.2)

**The gap in the other splits.** Let a ≥ εj and x = 1^l2u. As η_h ≤ εB/h, η_h ≤ δ := B/j for all h ≥ a. We claim

  d ≤ δ·(6+log(1/p)).                         (8.3)

Let q be as in §3.4. For i ≤ 3 the coefficients in (3.2) add up to at most 5, so D_i ≤ 5δ. If i ≥ 4 and N_i ≤ w, then by (2.3) and induction D_i ≤ 2δ+(5/2)δ ≤ 5δ. So D_q ≤ 5δ. The step from q to q+1 costs at most δ. For i > q we have N_i > w, and p_i = 1−N_i/N_{i+1} ≤ log(N_{i+1}/N_i). So the later steps cost at most δ·log(N_{l−1}/w) together. Since 1/p = 1+N_{l−1}/w, this proves (8.3). In a split 22, d ≤ η_j ≤ δ, so (8.3) holds for either choice of p.

**Exponential moments.** Let Y_j = X_j, but Y_j = 0 if P has a light split. Then E[Y_j | P] = 0. For |z| ≤ j/(2B) = 1/(2δ), (8.3) gives |z|d ≤ 3+½log(1/p). So

  E[Y_j²e^{|zY_j|} | P] ≤ (p(1−p)²+(1−p)p²)·d²·e^{|z|d} ≤ e³·δ²·p^{1/2}(6+log(1/p))² ≤ 36e³δ².

(The function p^{1/2}(6+log(1/p))² increases on (0,1].) From e^y ≤ 1+y+½y²e^{|y|} we get E[e^{zY_j} | P] ≤ exp(18e³z²B²/j²). This holds given P and all larger tiles. For |z| ≤ k/(2B) it holds for all j ≥ k. Take these conditional means one after the other, from j = k up to j = H−1. As Σ_{j≥k}j^{−2} ≤ 1/(k−1) ≤ 8/(7k), and 18e³·8/7 < 414,

  E exp(z·Σ_{j=k}^{H−1}Y_j) ≤ exp(414z²B²/k) for |z| ≤ k/(2B).

Let s > 0. Use this with z = ±sk/(828B²) if s ≤ 414B, and with z = ±k/(2B) otherwise. The exponential Markov inequality gives

  Pr_T(|ΣY_j| ≥ s) ≤ 2·exp(−k·min{ s²/(1656B²), s/(4B) }).          (8.4)

(In the second case the exponent is −sk/(2B)+414k/4, and 414/4 < s/(4B).)

**(i)** The probability that the site lies in the waiting child of a light split at some height j ≥ k is at most r, by (8.2). Otherwise it goes to the sibling in every light split. Each such step changes the mean by pd ≤ 2p, and all of them together by at most 2r ≤ t/2. So |M_k−M_H| ≥ t implies |ΣY_j| ≥ t/2. Use (8.4) with s = t/2.

**(ii)** A waiting child is a letter 1 at each height above a, down from j. Let the site lie in the waiting child of a light split at height j ≥ k, and let its tile of height k be a 2-tile. Then x ≠ 1^j and k ≤ a < εj, so j > k/ε. As N_j−2 ≥ (4/3)^{j−1}, the probability of this is at most

  Σ_{j>k/ε}4·2^{j/4}·(3/4)^{j−1} ≤ (16/3)·(1−0.89191)^{−1}·(0.892)^{k/ε} ≤ 50·(0.892)^{k/ε}.

Otherwise argue as in (i). ∎

### 8.2 Proof of Theorem 5

*(a)* Take ε = 1/8 and B = 16·max(A,1). For large k and h ≥ k/8, h·η_h = h·e_{h−1} ≤ (h/(h−1))·A ≤ 2A ≤ B/8. As max(A,1)² ≤ 1+A², t²/(6624B²) ≥ t²/(1.7·10⁶(1+A²)). As t ≤ 2, t/(8B) ≥ t²/(256·max(A,1)) ≥ t²/(256(1+A²)). So G(t) ≤ 2exp(−ct²k/(1+A²)).

Here r = 40·2^{k/4}/N_k ≤ 54·(0.892)^k, since N_k ≥ (4/3)^{k−1}. As ct² ≤ 2·10⁻⁶, r ≤ exp(−ct²k/(1+A²)) for k ≥ 40. If t ≥ 4r, Proposition 7(i) gives the claim. If t < 4r and k ≥ 40, then ct²k ≤ 16ckr² < 1, so the right side of the claim is above 1.

*(b)* Upper bound. Fix ε ≤ 1/8. As hη_h → 0, we can choose B = B_k > 0 in Proposition 7 with B_k → 0. Then G(t) ≤ e^{−Ck} for every C and large k. Also r → 0, so t ≥ 4r for large k. So the probability is at most 40·4^{εk}/N_k+e^{−Ck}. Since (4/3)^{k−1} ≤ N_k ≤ 2^{k+1} and ε is arbitrary, this is N_k^{−1+o(1)}.

Lower bound. Let T be the 2-tile of height H = k+1 with column 1^{k+1}. Its children are letters 1 with columns 1^k and g₁(1^k) = 2^k. Their masses are 1 and N_{k−1}−1, as in (8.1). So M_k = −1 on a share 1/N_{k−1} ≥ 1/N_k of the sites. T has at least N_{k−1} letters and no 111, so M_H ≥ −1/3−o(1). There |M_k−M_H| ≥ 2/3−o(1) > t for large k.

*(c)* We may take t ≤ 2. Given C, choose ε ≤ 1/8 with (0.892)^{1/ε} ≤ e^{−C−1}, and B_k as in (b). Use Proposition 7(ii). ∎

**Remark 8.1 (size of the cap; computer-assisted).** By [DB] the mean letter of long prefixes of K lies between 1.499975−o(1) and 1.500025+o(1). So N_k^{1/k} lies in [1.49997, 1.50003] for large k, and the probability in (b) is about (2/3)^k in this sense.

### 8.3 Proof of Corollary 6

The words v and Cv have opposite biases β and −β. So in each pair {v, Cv} at least one word has a bias at distance at least |m_H| from m_H. Choose this word. ω_j(H) is twice the sum of the smaller of p(v), p(Cv) over the pairs. So

  ω_j(H) ≤ 2·Pr(|M_j−m_H| ≥ |m_H|),

for a uniform site of I_H. The same holds for ω′_j(H), if the tile of height j is also required to be a 2-tile: the complement of a 2-tile is a 2-tile, with the last letter of the column changed, and a word determines the letter it comes from, by taking run lengths j times.

*(a)* I_H is a 2-tile of height H with bias m_H. If m_H ≠ 0, use Theorem 5(a) with t = |m_H|. If m_H = 0, the bound is trivial, as ω ≤ 1. Now let j(H) be as in the claim. Then m_H² ≤ (1+A²)·log(6/ω_{j(H)}(H))/(c·j(H)) → 0. Since e_m = O(1/m) implies (S), Theorem 2(c) gives density 1/2.

*(b)* Suppose that |m_H| ≥ t > 0 for infinitely many H. By Theorem 5(c) with C+1 in place of C, ω′_{j(H)}(H) ≤ 2e^{−(C+1)j(H)} < e^{−C·j(H)} for all large such H, a contradiction. So m_H → 0, and Theorem 2(c) applies. ∎

## 9. What is open

- *Is (S) true?* Does e_m tend to 0 at all?
- *Is the factor 1+log R_m of version 1 needed?* It is not needed (version 2).
- *A sufficient input for density 1/2 under (S) alone.* Let ω_j(H) be as in §1.3. If v has bias β, then (β−m_H)²+(−β−m_H)² ≥ 2m_H². So

  m_H²·ω_j(H) ≤ E|M_j−m_H|² ≤ Δ_j for 8 ≤ j ≤ H.                (9.1)

 Hence, under (S), the letter 2 has density 1/2 in K if there are c′ > 0 and j(H) → ∞ with j(H) ≤ H and ω_{j(H)}(H) ≥ c′. This is not known. Under the stronger hypotheses of Theorem 5 much smaller shares suffice (Corollary 6).

## 10. Checks

`check.sh` (a few seconds, Python 3, standard library) runs `code/check.py` and compares the output with `expected/`. Lengths and letter counts are exact. Quotients and e_m are floating point. The program tests on finite cases:
- Lemma 1 against literal words (h ≤ 8), and Lemma 2 (n ≤ 16);
- the description of the opposite tile in Lemma 3, (2.2), and (2.2) used twice with both factors, for all columns up to height 16;
- (3.2), (3.3), (3.4), the bound of §3.2, (8.1) and (8.3) for all splits 11 with j ≤ 15 (up to reading backwards; all but (8.1) and the bound of §3.2 for a ≥ 1);
- (Ch1), (Ch2), orthogonality and the sum over episodes on 733 literal tiles, one of them the row I_13 of K. At these heights 121·(0.892)^k > 1, so Theorem 1 itself says nothing there;
- the constants of §8 and the tiles with column 1^{k+1};
- the facts of §5.1 on K, and (9.1) and the first inequality of §8.3 on the rows I_H, 4 ≤ H ≤ 20;
- the bounds for neighbours in the model with three waves and 2^16 signs.

In all splits with j ≤ 15 the case N_i ≤ w occurs only for i = 0. So (2.3), and (3.3) for i ≥ 1, are tested only through the two-step form of (2.2) and not directly. The bounds of Theorem 5 are above 1 at these heights and are not tested. No proof depends on the program. It does not test (S).

## References

- [CA] J. Paglino, *The two sides of a cut on average*, this repository, [structure/cut-averages](../cut-averages/NOTE.md).
- [DB] J. Paglino, *The frequency of 2s in the Kolakoski sequence lies in [0.499975, 0.500025]*, this repository, [density/density-bound](../../density/density-bound/NOTE.md).
- [De] F. M. Dekking, *On the structure of self-generating sequences*, Séminaire de Théorie des Nombres de Bordeaux 1980–81, Exposé 31.
- [EN] J. Paglino, *The complexity exponent of the Kolakoski sequence as an entropy*, version 2, this repository, [structure/colour-entropy](../colour-entropy/NOTE.md).
- [Ke] M. S. Keane, *Ergodic theory and subshifts of finite type*, in: Ergodic Theory, Symbolic Dynamics and Hyperbolic Spaces, Oxford University Press, 1991, 35–70.
- [LC] J. Paglino, *Comparing the two sides of a cut in iterated run-length expansions*, this repository, [structure/local-comparison](../local-comparison/NOTE.md).
- [LL] J. Paglino, *Limit laws of the Kolakoski sequence and its minimal subsystems*, this repository, [structure/limit-laws](../limit-laws/NOTE.md).
