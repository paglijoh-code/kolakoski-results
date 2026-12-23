# One mean letter in every limit law of the Kolakoski sequence, under a condition on cancellation

**Author:** Johnny Paglino

**Abstract.** Let K = 1221121221… be the Kolakoski sequence. Take uniform sites in longer and longer prefixes of K, or in single rows of its self-generation, and pass to a limit law. We do not know that such a limit is ergodic. We prove: under a summability condition (H) on the cancellation constants e_m, almost all ergodic components of each limit law have the same mean letter. The mean may depend on the limit law. Under the same condition, the letter 2 has density 1/2 in K *if and only if* almost all components of all these laws have mean letter 3/2, and if and only if the biases of the rows tend to 0. Here e_m is the largest difference between the biases (#2−#1)/length of the two halves when a pair 22 is expanded m+1 times. Condition (H) holds, for example, if e_m = O(m^{−α}) for some α > 2/3. **Condition (H) is not proved.** So no density follows. We get an equivalent form of the density question, and only under (H). Nothing follows for Dekking's conjecture. A model shows why the method stops near square-summable e_m.

**Status.** All results are proved here by hand; the inputs are the ergodic theorem and the ergodic decomposition. The hypothesis (H) is open.
- *Where the results come from.* Theorem 2(a) under Σd_i² < ∞ (notation of §1.2), with the argument by orthogonal increments, is in an earlier unpublished write-up made with AI research tools. A second one found the estimate by single heights and the charging in §3, and the model of §7. Independent readers checked both. One of them proposed the merged condition (H) and the statement of Theorem 2, which no one else had read.
- *What is new in this text.* The writer of this note rebuilt all proofs. New are Lemma 2 in the present form (it replaces a longer chain and gives better constants), the constant 61 in Theorem 1, the direct proof of Theorem 2(b), and the proof of Theorem 3 through Theorem 1 (for the part that was known see §1.6).
- *Reading of this text.* An independent blind AI referee read the whole note once, line by line, and rebuilt every proof in it, with most care Lemmas 2 and 3, the constant 61, the merge over dyadic blocks that leads to (H), (5.1), the direct proof of Theorem 2(b), the charging in §3.3 and the proof of Theorem 3. The referee compared the statements quoted from our notes with their sources, but did not open [De] and [Ke]. The referee ran `check.sh`, and tested the lemmas, the charging, the two bounds for one block and the model with a separate program. No step in the proofs of the theorems was found wrong. Condition (v) of Proposition 1 could not hold as first written, because e₁ = 0; it is corrected. The credit to [EN] was missing. The other repairs from that reading concern wording and examples. The repairs were not read again.

**Disclosure.** These results were discovered with AI research tools, directed by the author. For the checking of the proofs see the status.

---

## 1. Setting and results

### 1.1 Expansions, tiles, bias

One *expansion* of a word over {1,2} replaces each letter by a run of that length. Runs alternate between 1s and 2s, and the first letter of the new word is free. A *tile of height h* is the word that comes from one letter by h expansions. It is a *2-tile* if this letter is a 2. The free first letters y = y₁…y_h, from top to bottom, form its *column*. Each word on the way is a *row*; the letter itself has height h, and the last row has height 0. A letter of a tile at height i < h has its own column: the first letters of its own expansions. All letters below it form its tile, and the number of its sites at height 0 is its *mass*.

For |y| = h let L_h(y) and S_h(y) be the lengths of the tiles with column y of a 2 and of a 1. Then S_h(y) ≤ L_h(y) ≤ 2^h, since the tile of the 1 is a prefix of the tile of the 2. The *bias* of a word is (#2−#1)/length, so its mean letter is (3+bias)/2. Let ψ_h(y) be the bias of the 2-tile with column y, and ψ_0 = 1. C exchanges 1 and 2, also in columns.

K is its own expansion with first letter 1. Let P(x) = K₁+…+K_x and N_H = P^H(2), so N_0 = 2, N_1 = 3, N_2 = 5. The *row* I_H is K on the sites in (N_H, N_{H+1}]. As I_0 is the letter K_3 = 2, the row **I_H is a 2-tile of height H**. Let m_H be its bias.

### 1.2 The constants e_m and the condition

For m ≥ 0 put

  e_m = max_{|y|=m+1} |ψ_{m+1}(y)−ψ_{m+1}(Cy)|.

A pair 22 with a cut in its middle has columns y and, read to the left, Cy (§2). So e_m is the largest difference between the biases of its two halves after m+1 expansions. It is the e_m of [LC, §9]. For i ≥ 0 let block i be the set of m with 2^i ≤ m < 2^{i+1}, and put

  d_i = Σ_{2^i≤m<2^{i+1}} e_m,  R_m = max{L_n(x)/L_n(Cx) : n ≤ m, |x| = n}.

> **(H)** Σ_{i≥0} min{ d_i², Σ_{2^i≤m<2^{i+1}} (1+log R_m)·e_m² } < ∞.

By (2.2) below, log R_m ≤ ½Σ_{j<m}e_j. So (H) follows from a condition on the e_m alone, with 1+½Σ_{j<m}e_j in place of 1+log R_m. It also follows from Σd_i² < ∞.

> **Proposition 1 (simple sufficient conditions).** (H) holds in each of these cases.
> - (i) Σd_i² < ∞. *Example:* e_m = O(1/(m log m)); this example is also covered by (ii), but (i) as a condition is not.
> - (ii) Σ_m e_m²(1+Σ_{j<m}e_j) < ∞. *Example:* e_m = O(m^{−α}) for some α > 2/3. This includes e_m = O(1/m), where (i) can fail.
> - (iii) Σe_m² < ∞ and R_m is bounded. (Bounded R_m is the open *cut comparison* of [LC].)
> - (iv) d_i is bounded, and e_m = O((log m)^{−2−ε}) for some ε > 0.
> - (v) d_i is bounded, and there are constants c and m₀ with e_m ≤ c·e_l whenever m ≥ m₀ and m/2 ≤ l ≤ m. (Small m must be left out, since e₁ = 0.)

**None of these cases is known to occur.** It is not even known whether e_m → 0. The computed values e_6 = .2968, e_10 = .1176, e_14 = .0394, e_18 = .0167 [LC, §9.5] say nothing about large m.

### 1.3 Results

Put ρ = 0.892 and

  Δ_k = 121ρ^k + 61·Σ_{i≥⌊log₂k⌋−3} min{ d_i², Σ_{2^i≤m<2^{i+1}} (1+log R_m)·e_m² }.

Under (H), Δ_k → 0 as k → ∞.

> **Theorem 1 (tiles; no hypothesis).** Let T be a 2-tile of height H, with any column. Draw a site of T uniformly. Let M_j be the bias of the tile of height j that contains it. Then E|M_H−M_k|² ≤ Δ_k for 8 ≤ k ≤ H.

The bound is uniform in H and in the column. It is of use only if (H) holds.

A *prefix limit* is a weak limit, along some M → ∞, of the law of K_sK_{s+1}K_{s+2}… with s uniform in {1, …, M}. A *row limit* is the same with s uniform in I_H, along some H → ∞. These are shift-invariant laws on {1,2}^ℕ. They exist by compactness. In this note *limit law* means one of these two kinds. Averages over many rows, which are also called limit laws in [LL, §1.2], mix rows with possibly different biases; Theorem 2(a) is not claimed for them. For such a law μ let b(μ) = ∫x₁dμ be its mean letter.

> **Theorem 2.** Suppose that (H) holds.
> - (a) *One mean.* Let μ be a prefix limit or a row limit. Then almost all ergodic components of μ have the mean letter b(μ). The number b(μ) may depend on μ.
> - (b) *Rows decide.* m_H−m_{H−1} → 0. For N_H < M ≤ N_{H+1} the mean of K₁, …, K_M is (3+m_H)/2+o(1) as H → ∞. So the letter 2 has a density in K if and only if m_H converges.
> - (c) *Density 1/2.* The following are equivalent.
>   - (1) The letter 2 has density 1/2 in K.
>   - (2) m_H → 0.
>   - (3) For every prefix limit, almost all ergodic components have mean letter 3/2.
>   - (4) For every row limit, almost all ergodic components have mean letter 3/2.
>
>   (3) ⇒ (1) and (4) ⇒ (2) need no hypothesis.

Whether (1) holds is Keane's question [Ke]. Without (H) we do not know that (1) implies (3): density 1/2 could come from components with means above and below 3/2. Under (H) this cannot happen.

Let X be the set of two-sided sequences over {1,2} whose iterated run-length sequences all exist and are over {1,2}. It is closed and shift-invariant.

> **Theorem 3 (laws not tied to K).** Suppose that (H) holds. Let μ be a weak limit of ergodic shift-invariant laws on X. Then almost all ergodic components of μ have the mean letter b(μ).

> **Proposition 4 (barrier model).** Let s_i ∈ (0,1), i ≥ 2, with s_i → 0 and Σs_i² = ∞. Put ε_j = 2^{−j}+Σ_{i: 2^i>j} s_i·2^{j−2^i}. Then the block sums Σ_{2^i≤j<2^{i+1}}ε_j tend to 0. There are H_n > k_n → ∞ and signs x^{(n)} ∈ {±1}^{2^{H_n}} as follows. Let f_j(p) be the mean of x^{(n)} over the dyadic block of the sites t with p2^j ≤ t < (p+1)2^j.
> - *Neighbours and heights:* |f_j(p+1)−f_j(p)| ≤ 14ε_j and |f_{j+1}(⌊p/2⌋)−f_j(p)| ≤ 7ε_j, for all n, j and p.
> - *The energy escapes:* for a uniform site t and M_j = f_j(⌊t/2^j⌋), E|M_{H_n}−M_{k_n}|² > 0.07 for all large n.

### 1.4 What this does not say

- *No density.* (H) is an open worst-case statement on all columns. Theorem 2 turns the density question into (2), (3) or (4), but only under (H), and it proves none of them.
- *No argument from (H) that also works over the alphabet {1,3} can give the value 1/2.* There the analogue of e_m decays exponentially, so the analogue of (H) is true. But the bias of the tiles of the letter 3 with all first letters 3 tends to 0.2055… and not to 0 [LC, Proposition 11].
- *Different limits may have different means* in Theorem 2(a), as far as we know, even under (H).
- *Nothing* follows for Dekking's conjecture [De], that K contains every smooth word (every finite word that occurs in a sequence of X).

### 1.5 Laws

| Statement | Sampling law |
|---|---|
| e_m, R_m, (H), Proposition 1 | worst case over all columns; no law |
| Theorem 1 and §3 | uniform site at height 0 of one fixed 2-tile. A letter at height j is then met with probability proportional to its mass |
| Theorem 2, rows | uniform site of I_H, H → ∞; then the ergodic decomposition of the limit law |
| Theorem 2, prefixes and densities | uniform site of a prefix (letter counting). **Two changes of law**, both in §5.3: the uniform law on K₁…K_M is at most 2 times the uniform law on K₁…K_{N_{H+1}}; the latter is a mixture of uniform laws on rows |
| Theorem 3 | place 0 under an ergodic law on X, that is, a uniform site; in §6 it is replaced by a uniform site of a long window of a typical point (ergodic theorem), and this by a uniform site of each tile in it, tiles weighted by mass; at the end the component law of μ |
| Proposition 4 | uniform site of a dyadic interval; the model gives no law on K |
| §8, ω_j(H) | uniform site of I_H; a tile of height j is met with probability proportional to its mass |

No random cut, random ancestor or fair choice of first letters is used.

### 1.6 What is known, and credit

- If Σe_m < ∞, then every sequence of X and K have a frequency of 2s [LC, Corollary 10]. (H) asks for much less and gives less. Σe_m² < ∞ has another consequence, for length-weighted laws of first letters [CA, §8]. We found no implication between that result and Theorem 2.
- For weak limits of ergodic laws on X, the conclusion of Theorem 3 is proved in [EN, Proposition 8] in case (i), in case (iii), and if e_m ≤ c/m for all large m with some c < 2. New in Theorem 3 are the merged condition (H), which covers these cases, e_m = O(1/m) with any constant and e_m = O(m^{−α}) with α > 2/3, and the way through Theorem 1. The last step of §6 is [EN, Lemma 9.1]. Theorem 3 shows that condition (M) of [EN, Theorem 7] follows from (H).
- That nested means have orthogonal increments is standard, and so is the weighted Cauchy–Schwarz inequality. Lemma 1 collects facts from [LC, §2.1, Lemma 1, (7.1), §9.1 and the proof of Corollary 10]. Lemma 2 sharpens [LC, Lemma 7(a)] for the first letters that occur here.
- Apart from [EN], we did not find Theorems 1 to 3 or Proposition 4 in the literature or in our earlier notes. The search was short: three web searches (frequencies in S-adic and hierarchical systems, invariant measures and density for K, square-summable increments of nested means) and our own list of papers on K.

## 2. Tools

**Crossing a letter.** Let y be the column at a cut: y_i is the letter right of this cut, i rows below. Let the next letter be c, and let g_c(y) be the column at the cut after c. For a letter i, with i′ = 3−i,

  g_c(iu) = i′·g_i^c(u).                  (2.1)

Indeed c becomes a run of c letters i. The next run has the letter i′, and in the lower row its cut is reached from the column u by crossing the letter i exactly c times. In particular g_c changes the first letter. A letter 2 with column iu therefore has two children i, with columns u and g_iu. A letter 1 with column iu has one child i, with column u.

**Lemma 1.** Let |y| = h.
- (a) A letter c with column y, read backwards, is a letter c with column Cg_c(y). So L_h(Cg₂y) = L_h(y), ψ_h(Cg₂y) = ψ_h(y) and S_h(Cg₁y) = S_h(y). Also g₂Cg₂ = C.
- (b) For m ≥ 1,

  log R_m ≤ ½Σ_{j=0}^{m−2} e_j.                (2.2)

- (c) L_h(y) ≥ 2+(4/3)^{h−3} for h ≥ 3.

*Proof.* (a) A tile read backwards is a tile. Its column consists of the last letters of the rows of the given tile. The last letter i rows below is the opposite of the letter right of the cut behind it, and that letter is the i-th letter of g_c(y). Reading backwards twice gives Cg₂Cg₂y = y, that is, g₂Cg₂y = Cy.

(b) The length of a row is the letter sum of the row above it. So L_{h+1}(yz) = L_h(y)(3+ψ_h(y))/2 for every last letter z. Hence L_n(x)/L_n(Cx) is the product over 0 ≤ h < n of (3+ψ_h(x₁…x_h))/(3+ψ_h(C(x₁…x_h))). The factor h = 0 is 1. For h ≥ 1 both terms lie in [2,4] and differ by at most e_{h−1}, so the logarithm of the factor is at most e_{h−1}/2 in size.

(c) A 2 becomes 11 or 22. Then 11 becomes 12 or 21, with letter sum 3, and 22 becomes a word of length 4. So L_3 ≥ 3. A row with run lengths 1 and 2 contains no 111. So a row of length l is followed by one of length at least l+⌊l/3⌋ ≥ (4l−2)/3. Hence L_{h+1}−2 ≥ (4/3)(min L_h−2). ∎

**Lemma 2 (a new first letter).** For n ≥ 2 and |v| = n−1,

  |ψ_n(1g₂v)−ψ_{n−1}(v)| ≤ e_{n−1}+e_{n−2}.

*Proof.* By definition ψ_n(1g₂v) and ψ_n(2Cg₂v) differ by at most e_{n−1}. A 2 with column 2Cg₂v has two children 2, with columns Cg₂v and g₂Cg₂v = Cv. Their biases are ψ_{n−1}(Cg₂v) = ψ_{n−1}(v) and ψ_{n−1}(Cv). So ψ_n(2Cg₂v), a weighted mean of the two, differs from ψ_{n−1}(v) by at most e_{n−2}. ∎

**Lemma 3.** Let a ≥ 1, |u| = a, w = L_a(u) and N₀ = L_{a+1}(1g₂u). Then w ≤ R_a(1+R_a)N₀. Hence log(w/N₀) ≤ log 2+2 log R_a.

*Proof.* Put y = g₂u. By Lemma 1(a) w = L_a(Cy) ≤ R_aL_a(y). The two children of a 2 with column 1y give N₀ = S_a(y)+S_a(g₁y). It remains to show L_a(y) ≤ (1+R_a)N₀. Write R = R_a; indices below are a−1.
- *y = 2t.* Then S_a(y) = L(t), and L_a(y) = L(t)+L(g₂t) ≤ L(t)+R·L(Cg₂t) = (1+R)L(t).
- *y = 1t.* Then g₁y = 2g₁t and S_a(g₁y) = L(g₁t). Also L_a(y) = S(t)+S(g₁t), where S(g₁t) ≤ L(g₁t) and S(t) = S(Cg₁t) ≤ L(Cg₁t) ≤ R·L(g₁t).

In both cases L_a(y) ≤ (1+R)N₀. The last claim uses R ≥ 1. ∎

## 3. Proof of Theorem 1

T is a fixed 2-tile of height H, and |·| is mass. Write η_h = e_{h−1} for h ≥ 1, the constant that belongs to height h.

### 3.1 Energy of one split

T is divided into its tiles of height j+1, and these into tiles of height j. M_j is the conditional mean of the sign +1 (for a 2) or −1 (for a 1) at the site, given its tile of height j. So the increments M_{j+1}−M_j are orthogonal, and

  E|M_H−M_k|² = |T|^{−1} Σ_{j=k}^{H−1} Σ_P 𝓔(P),  𝓔(P) = (m₁m₂/(m₁+m₂))·(β₁−β₂)²,    (3.1)

where P runs over the letters 2 at height j+1, and m₁, m₂ and β₁, β₂ are the masses and biases of its two children. A letter 1 has one child and contributes nothing.

**Children 22.** Their columns are u and g₂u, |u| = j. As ψ_j(u) = ψ_j(Cg₂u), the biases differ by at most η_j. So 𝓔(P) ≤ ¼|P|η_j². For each j these P are disjoint. They contribute at most ¼Σ_{j=k}^{H−1}η_j² to (3.1).

**Children 11.** Their columns are x and g₁x, |x| = j, and the first letters of these are different. Reading P backwards exchanges the children and changes no mass and no bias. So we may assume x₁ = 1. Then x = 1^l2u with l ≥ 1 and |u| = a = j−l−1 ≥ 0, or x = 1^j.

*The waiting child.* Let x = 1^l2u. The first child is a single letter 1 at the heights j, …, a+1 and a single letter 2 with column u at height a. Its mass is w = L_a(u), and its bias is ψ_a(u).

*Its sibling.* By (2.1) the sibling has column g₁(1^l2u) = 2^l1g₂u. For 0 ≤ i ≤ l−1 let T_i be the 2-tile of height a+1+i with column 2^i1g₂u that starts at the cut between the two children. T_{l−1} is the whole sibling, and T_i is the first child of T_{i+1}. So T_i is a letter at height a+1+i, and it stands next to the waiting child. Let N_i = |T_i|, let n_i = N_{i+1}−N_i be the mass of the second child of T_{i+1}, and p_i = n_i/N_{i+1}. The children of T_{i+1} are 22, so their biases differ by at most η_{a+1+i}. Hence the biases of T_{i+1} and T_i differ by at most p_iη_{a+1+i}. If a ≥ 1, the bias of T_0 differs from ψ_a(u) by at most η_{a+1}+η_a, by Lemma 2 with n = a+1. Together |β₁−β₂| ≤ G, where

  G = η_a+η_{a+1}+Σ_{i=0}^{l−2} p_iη_{a+1+i}                (3.2)
    ≤ 2Σ_{h=a}^{j−1} η_h.                      (3.3)

All heights here lie in [a, j−1], because a+l = j−1.

### 3.2 Waiting children that are small

Suppose that a < j/4, or x = 1^j (then w = 1). As |β₁−β₂| ≤ 2, 𝓔(P) ≤ 4w ≤ 4·2^{j/4}. The sibling is a 2-tile of height j−1 ≥ 3, so |P| ≥ (4/3)^{j−4} by Lemma 1(c). As 2^{1/4}·¾ < ρ and 4(4/3)⁴ < 13, we get 𝓔(P) ≤ 13ρ^j|P|. In total these P contribute at most Σ_{j≥k}13ρ^j ≤ 121ρ^k to (3.1).

**From now on a ≥ j/4.** As j ≥ k ≥ 8, a ≥ 2. Call such a P, with its waiting child, an *episode*.

### 3.3 Charging

> **(Ch1)** *Fix h. The waiting children of the episodes with a ≤ h ≤ j−1, taken as letters at height h, are different letters. So their masses w add up to at most |T|.*

*Proof.* Let q be such a letter. Going up from q, each ancestor below P has only one child, and P has two. So P is the lowest ancestor of q with two children. Thus q determines P. ∎

> **(Ch2)** *Fix h. A letter q at height h is the second child of T_{i+1}, h = a+1+i, for at most one episode.*

*Proof.* The parent of q is T_{i+1}. It stands next to the waiting child of the episode, and q is its child on the side away from it. So q determines the waiting child as a letter at height h+1. As i ≤ l−2, h+1 ≤ j−1, and (Ch1) at height h+1 determines the episode. ∎

### 3.4 Two bounds for one block

Fix a block i₀. Put η̃_h = η_h if h−1 lies in block i₀, and η̃_h = 0 otherwise. For an episode let G̃ be the sum (3.2) with η̃ in place of η.

**By the dyadic sum.** By (3.3), wG̃² ≤ 4w·d_{i₀}·Σ_{h=a}^{j−1}η̃_h. Sum over all episodes and use (Ch1) for each h:

  Σ wG̃² ≤ 4d_{i₀}²|T|.                      (3.4)

**By single heights.** Let Λ = max(0, log(w/N₀)). We claim that for every episode

  wG̃² ≤ 6w(η̃_a²+η̃_{a+1}²)+Σ_{i=0}^{l−2}(3wΛ+6n_i)·η̃_{a+1+i}².      (3.5)

*Proof.* Let Σ₁ be the sum of p_iη̃_{a+1+i} over the i with N_{i+1} ≤ w, and Σ₂ the sum over the other i. Then G̃² ≤ 3(η̃_a+η̃_{a+1})²+3Σ₁²+3Σ₂². The first term gives the first term of (3.5).
- *Σ₁.* We have p_i ≤ 1, and p_i = 1−N_i/N_{i+1} ≤ log(N_{i+1}/N_i). The N_i increase, so over the first set the p_i add up to at most Λ. By Cauchy–Schwarz Σ₁² ≤ ΛΣη̃²_{a+1+i}.
- *Σ₂.* By Cauchy–Schwarz with the weights w/N_{i+1},

  wΣ₂² ≤ (Σ n_iw/N_{i+1}²)·(Σ n_iη̃²_{a+1+i}).

 If N_i ≥ w, then n_iw/N_{i+1}² ≤ w∫_{N_i}^{N_{i+1}}dz/z², and these terms add up to at most 1. At most one i has N_i < w < N_{i+1}, and its term is below 1. So the first factor is at most 2. ∎

Now sum (3.5) over all episodes. The coefficient of η̃_h² is at most
- 6|T| from h = a, and 6|T| from h = a+1, by (Ch1);
- 3(log 2+2 log R_{h−1})|T| from the terms with Λ, by (Ch1) and Lemma 3, since a ≤ h−1 there;
- 6|T| from the terms with n_i, by (Ch2).

With m = h−1 the sum is

  Σ wG̃² ≤ |T|·Σ_{m in block i₀}(20.1+6 log R_m)e_m².              (3.6)

### 3.5 Sum over blocks

In an episode the indices m = h−1 lie in [a−1, j−2]. If 2^i ≤ a−1 < 2^{i+1}, then j−2 ≤ 4a−2 ≤ 4(2^{i+1}−1)+2 < 2^{i+3}. So at most three blocks occur, and G² ≤ 3ΣG̃², summed over the blocks. As m₁m₂/(m₁+m₂) ≤ w, 𝓔(P) ≤ wG². So, for each block, the episodes contribute to (3.1) at most 3 times (3.4)/|T|, and at most 3 times (3.6)/|T|. Children 22 add at most ¼Σe_m² ≤ ¼d_i². The two totals for block i are at most

  12.25·d_i² and Σ_m(60.6+18 log R_m)e_m²,

and so at most 61 times the minimum in Δ_k. All m that occur satisfy m ≥ k/4−1 ≥ k/8, because k ≥ 8. So only blocks i ≥ ⌊log₂k⌋−3 occur. With §3.2 this proves Theorem 1. ∎

## 4. Proof of Proposition 1

By (2.2), log R_m ≤ ½Σ_{j<m}e_j. This gives (ii) and also (iii); (i) is clear.

*Examples.* If e_m ≤ c/(m log m) for m ≥ 2, then d_i = O(1/i). If e_m = O(m^{−α}) with 2/3 < α < 1, then Σ_{j<m}e_j = O(m^{1−α}) and Σm^{1−α−2α} < ∞, because 3α−1 > 1. For α ≥ 1 use a smaller α.

*(iv)* Here log R_m = O(1+i) in block i. So the sum over block i in (H) is at most C(1+i)·max e_m·d_i = O(i^{−1−ε}).

*(v)* Let m ≥ m₀ lie in block i ≥ 1. Averaging e_m ≤ c·e_l over m/2 ≤ l ≤ m gives e_m ≤ 2c(d_{i−1}+d_i)/m = O(1/m). Apply (ii). ∎

## 5. Proof of Theorem 2

Assume (H). Then Δ_k → 0. Also e_m → 0: the minimum in (H) is at least e_m² for each m in block i.

### 5.1 Neighbouring rows

For i ≥ 1 let κ_i be the letter of K right of the cut P^i(2), and let κ = κ₁κ₂…. As K is its own expansion, the cut p goes to the cut P(p) one row below. So κ is the column of K_3 at the cut 2, and m_H = ψ_H(κ₁…κ_H). The next cut is 3 = P(2). Its column is κ₂κ₃…, and it is also g₂κ, as it is reached by crossing K_3 = 2. Finally κ₁ = K_4 = 1. So κ₁…κ_H = 1g₂(κ₁…κ_{H−1}), and Lemma 2 gives

  |m_H−m_{H−1}| ≤ e_{H−1}+e_{H−2} → 0 (H ≥ 2).             (5.1)

### 5.2 Rows

For a sequence x let A_N(x) = N^{−1}Σ_{t=1}^N(2x_t−3), the bias of its first N letters. For a site s of K write A_N(s) for the bias of K_s…K_{s+N−1}. Let 8 ≤ k ≤ l, and let s be a uniform site of the row I_l. All sites from I_l on lie in tiles of height k of the rows I_l, I_{l+1}, …. Let M_k(t) be the bias of the tile of t.

Replace each sign in the window by M_k. The sum over a tile inside the window does not change. At most two tiles are cut by its ends. Each has at most 2^k sites, so each costs at most 2·2^k. Hence A_N(s) differs from N^{−1}Σ_{t<N}M_k(s+t) by at most 4·2^k/N, and

  E|A_N(s)−m_l|² ≤ (2/N)Σ_{t<N}E|M_k(s+t)−m_l|²+32·4^k/N²
        ≤ 2Δ_k+8N/|I_l|+32·4^k/N².             (5.2)

The second step uses Theorem 1 for I_l: for each t, s+t runs through different sites of I_l, except for at most N values of s, where the square is at most 4.

*(a) for rows.* Let μ be a limit of the laws of rows I_l along a sequence of l. Pass to a subsequence with m_l → m. A_N is continuous and |I_l| → ∞ by Lemma 1(c). So ∫|A_N−m|²dμ ≤ 2Δ_k+32·4^k/N² for all k ≥ 8 and N. Let N → ∞. By the ergodic theorem A_N(x) tends in L²(μ) to 2b(ξ)−3, where ξ is the ergodic component of x. Then let k → ∞. We get 2b(ξ)−3 = m for almost all components ξ.

### 5.3 Prefixes

Let N_H < M ≤ N_{H+1}. Since P(x) ≤ 2x, N_{H+1} ≤ 2N_H < 2M. So the uniform law on the sites 1, …, M is at most 2 times the uniform law U_H on the sites 1, …, N_{H+1} (*first change of law*). U_H is the mixture of the uniform laws on the rows I_l, l ≤ H, and on the sites 1, 2, with weights proportional to the lengths (*second change of law*). Fix r. K contains no 111, so P(x) ≥ x+⌊x/3⌋ ≥ (4x−2)/3, that is P(x)−2 ≥ (4/3)(x−2). The rows with l ≤ H−r and the sites 1, 2 have the weight N_{H−r+1}/N_{H+1} ≤ (3/4)^r+2/N_{H+1}. For the r other rows m_l−m_H → 0 as H → ∞, by (5.1). With |A_N−m_H|² ≤ 2|A_N−m_l|²+2|m_l−m_H|² and (5.2),

  limsup_H E_{U_H}|A_N−m_H|² ≤ 4(3/4)^r+4Δ_k+64·4^k/N².

This holds for all r, so the term with r can be omitted. For uniform s in {1, …, M} and H = H(M) with N_H < M ≤ N_{H+1} we get

  limsup_M E|A_N(s)−m_{H(M)}|² ≤ 8Δ_k+128·4^k/N².            (5.3)

*(a) for prefixes.* Pass to a subsequence with m_{H(M)} → m and argue as in §5.2 with (5.3).

*(b)* The first claim is (5.1). Let β_M be the bias of K₁…K_M. The mean of A_N(s) over s = 1, …, M differs from β_M by at most 2N/M. So |β_M−m_{H(M)}| ≤ 2N/M+(E|A_N(s)−m_{H(M)}|²)^{1/2}. By (5.3) its limsup is at most (8Δ_k+128·4^k/N²)^{1/2}. Let N → ∞ and then k → ∞. The limit is 0. The mean letter of K₁…K_M is (3+β_M)/2 and the share of 2s is (1+β_M)/2, which gives the rest.

*(c)* (1) ⟺ (2) is (b). *(1) ⇒ (3):* under (1) every prefix limit μ has b(μ) = 3/2. Apply (a). *(3) ⇒ (1):* b(μ) is the average of the mean letters of the components of μ. So every prefix limit has mean 3/2. By compactness the means of the prefixes tend to 3/2. *(2) ⟺ (4)* is the same for rows, as the row limits have the means (3+lim m_H)/2. For (3) ⇒ (1) and (4) ⇒ (2) neither (a) nor (H) was used. ∎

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

The proof in §3 uses expansions only through three things: a bound for the bias of neighbouring tiles and of consecutive heights by terms e_m, orthogonality, and masses. In the model the bounds hold with 14ε_j, orthogonality holds, and all masses at one height are equal, so there is no factor log R_m. The block sums of ε_j tend to 0, as with d_i → 0. Still the energy between two heights k_n and H_n that tend to infinity stays above 0.07. Here Σε_j² = ∞, because ε_j ≥ s_i/2 at j = 2^i−1. So **no argument from these three things alone can replace (H) by d_i → 0, or by Σe_m^p < ∞ with some p > 2**. (For the second claim take s_i = i^{−1/2}, i ≥ 2: then Σε_j^p < ∞ for every p > 2.)

The model is not made of expansions. It ignores that lengths are letter sums and that one rule makes all heights. It is no counterexample to Theorem 2(a) without (H). It says that a proof without (H) needs one of these extra facts. It also does not say whether the factor 1+log R_m is needed.

## 8. What is open

- *Is (H) true?* Does e_m tend to 0 at all?
- *Is the factor 1+log R_m needed?* It enters only through episodes in which the waiting child is much heavier than its neighbour T_0. By Theorem 1 it can be dropped if R_m is bounded.
- *A sufficient input for density 1/2 under (H).* For j ≤ H and a word v let p(v) be the probability that a uniform site of I_H lies in a tile of height j that is the word v. Put ω_j(H) = Σ_v min(p(v), p(Cv)). If v has bias β, then Cv has bias −β, and (β−m_H)²+(−β−m_H)² ≥ 2m_H². So

  m_H²·ω_j(H) ≤ E|M_j−m_H|² ≤ Δ_j for 8 ≤ j ≤ H.

 Hence, under (H), the letter 2 has density 1/2 in K if there are c > 0 and j(H) → ∞ with j(H) ≤ H and ω_{j(H)}(H) ≥ c. In words: tiles and their complements both occur, with comparable shares. This is not known, and we do not know whether density 1/2 implies it.

## 9. Checks

`check.sh` (a few seconds, Python 3, standard library) runs `code/check.py` and compares the output with `expected/`. Lengths and letter counts are exact. Quotients, e_m and R_m are floating point. The program tests on finite cases:
- Lemma 1 against literal words (h ≤ 8), (2.2), Lemma 2 (n ≤ 15), Lemma 3 and the inequalities (3.2), (3.3) and (3.5), the last with η in place of η̃, for all columns with j ≤ 13 and a ≥ 1;
- (Ch1), (Ch2), orthogonality and the sum over blocks on 733 literal tiles, one of them the row I_13 of K. At these heights 121ρ^k > 1, so Theorem 1 itself says nothing there;
- the facts of §5.1 on K;
- the bounds for neighbours in the model with three waves and 2^16 signs.

No proof depends on the program. It does not test (H).

## References

- [CA] J. Paglino, *The two sides of a cut on average*, this repository, [structure/cut-averages](../cut-averages/NOTE.md).
- [De] F. M. Dekking, *On the structure of self-generating sequences*, Séminaire de Théorie des Nombres de Bordeaux 1980–81, Exposé 31.
- [EN] J. Paglino, *The complexity exponent of the Kolakoski sequence as an entropy*, version 2, this repository, [structure/colour-entropy](../colour-entropy/NOTE.md).
- [Ke] M. S. Keane, *Ergodic theory and subshifts of finite type*, in: Ergodic Theory, Symbolic Dynamics and Hyperbolic Spaces, Oxford University Press, 1991, 35–70.
- [LC] J. Paglino, *Comparing the two sides of a cut in iterated run-length expansions*, this repository, [structure/local-comparison](../local-comparison/NOTE.md).
- [LL] J. Paglino, *Limit laws of the Kolakoski sequence and its minimal subsystems*, this repository, [structure/limit-laws](../limit-laws/NOTE.md).
