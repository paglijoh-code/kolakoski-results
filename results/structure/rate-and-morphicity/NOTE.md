# Density 1/2 and morphicity of the Kolakoski sequence, under a rate of cancellation

*The later note [one path](../one-path/NOTE.md) reaches the main conclusion of this note, density and the test for 1/2, under a weaker condition.*

**Author:** Johnny Paglino

**Abstract.** Let K = 1221121221… be the Kolakoski sequence. Let e_m be the largest difference between the biases (#2−#1)/length of the two halves when a pair 22 is expanded m+1 times. We prove: if k·Σ_{m≥k}e_m² → 0 as k → ∞, for example if e_m = o(1/m), then the letter 2 has a density in K, and this density is 1/2 *if and only if* K is not morphic. So under this rate, Dekking's conjecture, that K contains every smooth word, would imply density 1/2. A second form of the theorem asks only for two bounds on the cuts and tiles of K itself. **The rate is not proved.** It is not even known that e_m → 0, nor whether K is morphic. So the theorem does not answer Keane's question whether 2 has density 1/2 in K, and it says nothing on whether Dekking's conjecture is true. If Σe_m < ∞, the same equivalence follows from two of our earlier notes; for general sequences e_m neither condition implies the other, and for monotone ones the new rate is weaker. If only e_m → 0, we show that long intervals of a tile have the bias of the tile, and that 2 has a density in K exactly when the biases of the rows of K converge.

**Status.** All results are proved here by hand. Inputs from other notes are only used where K is assumed to be morphic, or is to be shown not to be: [PL, Theorem A and Appendix A(iii)]. No proof uses a computation. The hypotheses on e_m, and (K1) and (K2) below, are open.
- *Earlier write-ups.* The partition of §3, Theorems 4 and 6 and the existence of the density in Theorem 1 are from an unpublished write-up made with AI research tools. An independent blind AI referee rebuilt the partition and Theorems 4 and 6, tested the inequalities with a separate program and found no false step. Another one did the same for the existence of the density and found no gap. That a K without density 1/2 is morphic, and Theorem 3, are from a second such write-up. An independent AI referee, who had read that write-up first, rebuilt its proofs from the sources and found no gap. The remark on P(2) = 3 and the {1,3} example in §8 are from this referee. Proposition 5 is from a third one, and was checked by a further referee.
- *New in this text.* The writer of this note rebuilt all proofs and changed some. Theorem 1 is now deduced from Theorem 3, so that one proof serves both. The convergence of the row biases is proved by counting and compactness, without a limit law. Lemma 11 gives the substitution with a letter-to-letter coding. The next item is the first reading of these changes by anybody else.
- *Reading of this text.* An independent blind AI referee read the whole text once, line by line, and rebuilt every proof in it, with most care the rule of §3, the convergence of the row biases in §6.4, the choice of constants in §6.5 and Lemma 11. The referee compared the statements quoted from our notes with their sources, but did not open [CH], [DC], [De], [Ke] and the unpublished write-ups, ran `check.sh`, and tested the finite statements with a separate program. No false step was found. The repairs asked for concern wording, notation and §8. They were not read again.

**Disclosure.** These results were discovered with AI research tools, directed by the author. For the checking of the proofs see the status.

---

## 1. Setting and results

### 1.1 Expansions, tiles, bias

The notation is that of [OM]. One *expansion* of a word over {1,2} replaces each letter by a run of that length. Runs alternate between 1s and 2s, and the first letter of the new word is free. A *tile of height h* is the word that comes from one letter by h expansions. It is a *2-tile* if this letter is a 2. The free first letters y = y₁…y_h, from top to bottom, form its *column*. The letter itself has height h, and the last row has height 0. The *mass* |T| of a tile T is its length.

For |y| = h let L_h(y) ≤ 2^h be the length of the 2-tile with column y. The *bias* β(w) of a word w is (#2−#1)/length, so its mean letter is (3+β(w))/2. Let ψ_h(y) be the bias of the 2-tile with column y, and ψ_0 = 1. C exchanges 1 and 2, also in columns.

K is its own expansion with first letter 1. Let P(x) = K₁+…+K_x. The *cut* x ≥ 0 is the place after the first x letters. We write K(x, x′] for K_{x+1}…K_{x′}. The expansion of K(x, x′] inside K is K(P(x), P(x′)]. Let N_H = P^H(2), so N_0 = 2, N_1 = 3, N_2 = 5. The *row* I_H = K(N_H, N_{H+1}] is a 2-tile of height H, since I_0 is the letter K_3 = 2. Let m_H be its bias. The *density* of 2 in K is the limit of the share of 2s in K₁…K_N, if it exists.

*Morphic* is meant as in [PL]: K is morphic if it is the image, under a letter-to-letter map, of an infinite word ζ^ω(b) = lim ζⁿ(b), where ζ is a substitution and ζ(b) begins with b.

K has a *parity lock* if for some h every word of h letters occurs in K only at places of one parity.

### 1.2 The hypothesis

For m ≥ 0 put

  e_m = max_{|y|=m+1} |ψ_{m+1}(y)−ψ_{m+1}(Cy)|.

A pair 22 with a cut in its middle has columns y and, read to the left, Cy. So e_m is the largest difference between the biases of its two halves after m+1 expansions, the maximum over *all* columns. It does not refer to K. The hypothesis is

> **(F)** k·Σ_{m≥k} e_m² → 0 as k → ∞.

It holds if e_m = o(1/m). For monotone e_m the two are equivalent, because n²e_{2n}² ≤ n·Σ_{m≥n}e_m².

**(F) is not proved.** It is not even known whether e_m → 0. The computed values are

| m | 10 | 14 | 18 | 21 | 24 |
|---|---|---|---|---|---|
| e_m | .1176 | .0394 | .0167 | .0084 | .0049 |

These are worst cases over all columns of height m+1, from [LC, §9.5] and, for m = 24, from the output `expected/bounds.expected` of [CA]. They say nothing about large m.

### 1.3 Results

> **Theorem 1.** Suppose that (F) holds. Then the letter 2 has a density in K. This density is 1/2 if and only if K is not morphic. If K is morphic, the letter 2 even has a uniform frequency in K, and it is irrational.

*Uniform* means: the share of 2s in the factors of K of length n converges as n → ∞, uniformly over these factors. If K is not morphic, we claim the density along prefixes only.

> **Corollary 2.** Suppose that (F) holds. If K contains every smooth word (Dekking's conjecture), then 2 has density 1/2 in K.

A smooth word is a finite word that occurs in a two-sided sequence over {1,2} whose iterated run-length sequences all exist and are over {1,2}.

The proof uses (F) only through two bounds for K itself. Let F_h(x) be the bias of the 2-tile of height h whose column consists of the letters K_{P(x)+1}, K_{P²(x)+1}, …, K_{P^h(x)+1}. If K_{x+1} = 2, this is the bias of K(P^h(x), P^h(x+1)]. For h ≥ 1 let ω_h be the supremum, over all cuts x ≥ 0 of K, of the two numbers

  |F_h(x+1)−F_h(x)| and |F_{h+1}(x)−F_h(P(x))|.

A *2-tile of K* is any word K(P^s(q), P^s(q+1)] with s ≥ 0 and K_{q+1} = 2.

> **Theorem 3 (hypotheses on K only).** Suppose that
> - (K1) Σ_{n≤h≤2n} ω_h → 0 as n → ∞;
> - (K2) there is τ > 0, and for each t > 0 a number C_t, such that every 2-tile T of K and every n with 1 ≤ n ≤ |T| satisfy: at most C_t·n^{−τ}|T| of the windows of n letters inside T have a bias that differs from β(T) by t or more.
>
> Then the letter 2 has a density in K, and it is 1/2 if and only if K is not morphic.

In (K2), C_t depends on t only, not on T or n, and one τ serves all t. (K1) and (K2) are asked only of K's own cuts and tiles, but of all of them, with one constant. A bound for the rows I_H alone would not be enough for the proof. (F) implies (K1) and (K2), and so does Σe_m < ∞ (§1.5). Neither (K1) nor (K2) is known.

If only e_m → 0 is assumed, the following remains.

> **Theorem 4 (flat tiles).** Suppose that e_m → 0.
> - (a) For every α > 0, every interval of length at least α|T| in a 2-tile T of height H has the bias β(T)+o(1) as H → ∞, uniformly in the interval, in T and in its column.
> - (b) m_H−m_{H−1} → 0. For N_H < N ≤ N_{H+1} the bias of K₁…K_N is m_H+o(1). So 2 has a density in K if and only if m_H converges, and density 1/2 if and only if m_H → 0.

> **Proposition 5 (morphic case).** Suppose that e_m → 0 and that K is morphic. Then the letter 2 has a uniform frequency in K, and it is irrational.

The main estimate has no hypothesis.

> **Theorem 6 (windows).** Let T be a 2-tile of height H, with any column. Let 8 ≤ k ≤ H, 1 ≤ n ≤ |T| and t > 0. Put
>
>   V = 484·Σ_{⌈k/4⌉−1≤m≤H−2} e_m² + 125·(0.892)^{2k}.
>
> At most 2|T|·exp(−(t−2^{k+3}/n)₊²/(2V)) of the windows of n letters inside T have a bias that differs from β(T) by t or more.

Here x₊ = max(x, 0). The constants are not optimal. The bound is of use only if the e_m are small, and only for large k: 125·(0.892)^{2k} < 1 for k ≥ 22.

### 1.4 What this does not say, and the laws used

- *No density.* (F), (K1), (K2) and "K is not morphic" are open. Theorem 1 turns Keane's question [Ke] into the question whether K is morphic, but only under (F).
- *Nothing on Dekking's conjecture* [De] itself. Corollary 2 is an implication from it.
- *No argument from (F) that also works over the alphabet {1,3} can give the value 1/2* (§8).

| Statement | Law |
|---|---|
| e_m, (F), Lemmas 1 to 4 | worst case over all columns; no law |
| ω_h, (K1), Lemmas 6 and 10 | worst case over all cuts of K; no law |
| Theorem 4 | worst interval, worst prefix |
| (5.1) | uniform site of one fixed 2-tile. A block of the partition is met with probability proportional to its mass |
| Theorem 6, (K2) | counting of the windows inside one fixed tile. **Change of law** from (5.1): for a fixed offset, different windows use different sites, so the sum over the windows is at most \|T\| times the mean over the sites |
| Lemma 8, (6.6), §6.4, (G) in §6.5 | counting of the starts of words of L letters in one fixed tile T. **Change of law** to the windows of the h-th image of T; it is paid by the quotient of the two lengths |
| Lemma 7, §6.3 | from one factor, the worst one, to the counting of the short windows inside it; then (K2) |
| Densities | counting of letters in prefixes of K |
| Proposition 5, uniform frequency | worst factor of K |

No random cut, no random ancestor chosen uniformly in its row, no fair choice of first letters and no limit law is used.

### 1.5 What is known, and credit

- **If Σe_m < ∞, the equivalence is not new.** Then 2 has a uniform frequency in K [LC, Corollary 10], and if K has a uniform frequency of 2s, it is 1/2 exactly when K is not morphic [FM, Theorem 8]. So the conclusion of Theorem 1 holds, with a uniform frequency in both cases, which is more than Theorem 1 gives. The two notes do not state this combination.
- *Comparison of the hypotheses.* For monotone e_m, Σe_m < ∞ implies e_m = o(1/m), hence (F). So for monotone e_m the hypothesis (F) is weaker, and strictly: e_m = 1/(m·log m), m ≥ 2, satisfies (F) and is not summable. In general neither implies the other: e_m = 1/i² for m = 2^i, and 0 for all other m, is summable, but k·Σ_{m≥k}e_m² is unbounded. The computed e_m are not monotone (e_8 < e_9). Whether either condition holds is not known.
- *Theorem 3 covers both.* Let Σe_m < ∞. Then (K1) holds by (6.2). By the uniform frequency there is n(t) such that no window of n ≥ n(t) letters in a 2-tile T of K has a bias that differs from β(T) by t or more. So (K2) holds with every τ.
- [OM, Theorem 2(b)] has Theorem 4(b) under the stronger condition Σe_m² < ∞. (F) implies this condition, so the results of [OM] on limit laws also hold under (F). They do not give the existence of the density.
- That K is morphic if and only if it has a parity lock, and that a lock excludes a rational density, is [PL]. The link between morphicity and finitely many columns is [PL, §3]; the substitution behind it goes back to Cassaigne and Henry [CH, proof of Theorem 1.40(ii)], see [PL]. That K has no parity lock if it contains every smooth word (used for Corollary 2) is noted in [PL, §7].
- An unpublished write-up of ours had "K is morphic or 2 has density 1/2" under Σ_{log n≤j≤n}e_j → 0. For monotone e_m this is between Σe_m < ∞ and (F).
- Standard: the exponential martingale bound with Hoeffding's lemma, the one-sided maximal inequality (Lemma 5). Lemma 1(a), (b) and (2.2), (2.5) are from [OM], Lemma 1(d) is [LC, (9.1)], (2.3), (2.4) and the way of comparing two cuts in Lemma 6 from [LC, Lemma 7 and Corollary 10].
- We did not find Theorems 1, 3, 4 and 6 in the literature or in our earlier notes. The search was short: two web searches and our own list of papers on K. Della Corte [DC] has other sufficient conditions for density 1/2. Cassaigne and Henry [CH] relate the language of K, morphicity and complexity, without a rate of cancellation.

## 2. Tools

**Crossing a letter.** Let y be the column at a cut: y_i is the letter right of this cut, i rows below. Let the next letter be c, and let g_c(y) be the column at the cut after c. For a letter i, with i′ = 3−i,

  g_c(iu) = i′·g_i^c(u).                  (2.1)

Indeed c becomes a run of c letters i. The next run has the letter i′, and in the lower row its cut is reached from the column u by crossing the letter i exactly c times. A letter 2 with column iu has two children i, with columns u and g_iu. A letter 1 with column iu has one child i, with column u. The maps g_c are bijections on the columns of each height and on infinite columns.

Write **η_h = e_{h−1}** for h ≥ 1, the constant that belongs to height h.

**Lemma 1.** Let |y| = h.
- (a) A 2-tile with column y, read backwards, is a 2-tile with column Cg₂(y). So L_h(Cg₂y) = L_h(y) and ψ_h(Cg₂y) = ψ_h(y). Also g₂Cg₂ = C. Hence |ψ_h(g₂y)−ψ_h(y)| ≤ η_h: *the biases of two children 22 of height h differ by at most η_h*.
- (b) L_h(y) ≥ 2+(4/3)^{h−3} for h ≥ 3.
- (c) P(x)−2 ≥ (4/3)(x−2). If U′ is an expansion of a word U with no 111, then |U′|−2 ≥ (4/3)(|U|−2) and |U′| = |U|·(3+β(U))/2.
- (d) If the last letter of y is changed, the 2-tile is replaced by its complement and ψ_h(y) changes its sign.

*Proof.* (a) A tile read backwards is a tile. Its column consists of the last letters of the rows of the given tile. The last letter i rows below is the opposite of the letter right of the cut behind it, and that letter is the i-th letter of g₂(y). Reading backwards twice gives Cg₂Cg₂y = y, that is, g₂Cg₂y = Cy. So |ψ_h(g₂y)−ψ_h(y)| = |ψ_h(g₂y)−ψ_h(Cg₂y)| ≤ η_h.

(c) |U′| is the letter sum of U. Three consecutive letters contain a 2, so |U′| ≥ |U|+⌊|U|/3⌋ ≥ (4|U|−2)/3. Take U = K₁…K_x for the first claim.

(b) A 2 becomes 11 or 22. Then 11 becomes 12 or 21, with letter sum 3, and 22 becomes a word of length 4. So L_3 ≥ 3. A row with run lengths 1 and 2 contains no 111. Use (c).

(d) The last expansion has the same run lengths and the opposite letters. ∎

**Lemma 2.** For |v| = n−1 ≥ 1 and j = 1, 2

  |ψ_n(1g₂v)−ψ_{n−1}(v)| ≤ η_n+η_{n−1},              (2.2)

  |ψ_n(jv)−ψ_{n−1}(v)| ≤ η_n+2η_{n−1}.                (2.3)

For |y| = n ≥ 1 and c = 1, 2

  |ψ_n(g_cy)−ψ_n(y)| ≤ A_n := 5η_n+5η_{n+1}+2η_{n+2}.          (2.4)

*Proof.* Write s ≈[t] s′ for |s−s′| ≤ t. A 2 with column 2v has two children 2 with columns v and g₂v, and ψ_n(2v) is a weighted mean of their biases. So ψ_n(2v) ≈[η_{n−1}] ψ_{n−1}(v) by Lemma 1(a).

(2.2): ψ_n(1g₂v) ≈[η_n] ψ_n(2Cg₂v) ≈[η_{n−1}] ψ_{n−1}(Cg₂v) = ψ_{n−1}(v).

(2.3): for j = 2 see above. ψ_n(1v) ≈[η_n] ψ_n(2Cv) ≈[η_{n−1}] ψ_{n−1}(Cv) ≈[η_{n−1}] ψ_{n−1}(v).

(2.4): for c = 2 the bound η_n is Lemma 1(a). By (2.1), g₂(1y) = 2g₁²y and g₁²(1y) = 1g₂g₁y. The first identity gives

  ψ_n(g₁²y) ≈[η_n] ψ_{n+1}(g₂(1y)) ≈[η_{n+1}] ψ_{n+1}(1y) ≈[η_{n+1}+2η_n] ψ_n(y).

So g₁² changes ψ_n by at most 3η_n+2η_{n+1}. With this at n+1 the second gives

  ψ_n(g₁y) ≈[η_n] ψ_n(g₂g₁y) ≈[η_{n+1}+2η_n] ψ_{n+1}(g₁²(1y)) ≈[3η_{n+1}+2η_{n+2}] ψ_{n+1}(1y) ≈[η_{n+1}+2η_n] ψ_n(y).

The sum is A_n. ∎

**Waiting letters.** Let |u| = a ≥ 0. For i ≥ 0 let R_i(u) be the 2-tile of height a+1+i with column 2^i1g₂u, M_i(u) its mass, and

  D_i(u) = |β(R_i(u))−ψ_a(u)|.

R_i(u) is the first child of R_{i+1}(u), so M_i(u) increases with i.

**Lemma 3 (the opposite column).** Let |u| = a, w = L_a(u) and v = Cg₂u. For i ≥ 2

  D_i(u) ≤ η_{a+1+i}+[M_{i−2}(v)/(w+M_{i−2}(v))]·D_{i−2}(v).           (2.5)

Put q_i = w/(w+M_i(u)). For i ≥ 4

  D_i(u) ≤ η_{a+1+i}+η_{a+i−1}+(1−q_i)·D_{i−4}(u).                (2.6)

If a ≥ 1, then for all i ≥ 0

  D_i(u) ≤ η_a+η_{a+1}+Σ_{0≤s<i}η_{a+1+s}.                  (2.7)

*Proof.* By Lemma 1(a), L_a(v) = w, ψ_a(v) = ψ_a(u) and Cg₂v = u. The column opposite to 2^i1g₂u is 1^i2v. The biases of the 2-tiles with these two columns differ by at most η_{a+1+i}. The 2 with column 1^i2v has two children 1. By (2.1) their columns are 1^{i−1}2v and 2^{i−1}1g₂v. The first child stays a single 1 until it becomes a 2 with column v, at height a. Its mass is w and its bias is ψ_a(v) = ψ_a(u). The second child becomes, one step below, a 2 with column 2^{i−2}1g₂v, so its tile is R_{i−2}(v). Hence the bias of the opposite tile differs from ψ_a(u) = ψ_a(v) by exactly the bracket in (2.5) times D_{i−2}(v). This proves (2.5).

For i ≥ 4 apply (2.5) with v in place of u and i−2 in place of i. As Cg₂v = u, D_{i−2}(v) ≤ η_{a+i−1}+[M_{i−4}(u)/(w+M_{i−4}(u))]·D_{i−4}(u). Since M_{i−4}(u) ≤ M_i(u), the bracket is at most 1−q_i. The bracket in (2.5) is at most 1.

(2.7): for i = 0 this is (2.2) with n = a+1. The bias of R_{i+1}(u) is a weighted mean of the biases of its children 22, which differ by at most η_{a+1+i}. So D_{i+1}(u) ≤ D_i(u)+η_{a+1+i}. ∎

The tile R_{i−2}(v) is only used for comparison. It need not occur in the tile that contains R_i(u). For this reason η_h cannot be replaced here by a maximum over the columns that occur in K.

## 3. The partition of a tile

Let T be a 2-tile of height H, and 8 ≤ k ≤ H. The usual partition of T into its tiles of height k splits every letter into its children. For children 11 this compares a letter 1 that may stay single for a long time with a sibling that grows. We change the order of the splits: the single letter stays with the near end of its sibling, and pieces are taken away from the far end.

**Waiting children.** Let a letter 2 at height j+1 ≥ 2 have the children 11, with columns x and g₁x, |x| = j. The first letters of these columns are different. Reading backwards exchanges the two children and keeps masses and biases. So we may assume x₁ = 1. Then x = 1^l2u with l ≥ 1 and |u| = a = j−l−1 ≥ 0, or x = 1^j. In the first case the first child W is a single letter down to height a, where it is a 2 with column u. Its mass is w = L_a(u) ≤ 2^a and its bias is ψ_a(u). By (2.1) its sibling has column 2^l1g₂u, and one step below it is the 2-tile R_{l−1} = R_{l−1}(u), of height j−1. For i ≤ l−1 the tile R_i = R_i(u) is the part of R_{l−1} next to W, and R_{i+1} = R_iZ_i, where Z_i is the second child of R_{i+1}, a 2-tile of height a+1+i. In the case x = 1^j let W be the single letter at height 0, w = 1, a = −1, and let R_i be the 2-tile of height i with column 2^i. Again the sibling is R_{j−1}, and R_{i+1} = R_iZ_i with a 2-tile Z_i of height i = a+1+i.

**The rule.** We define an ordered binary partition of T; each split has a *label*. Let S be a 2-tile of height j+1.
- If j+1 ≤ k, S is a block and is not split.
- Let j ≥ k, and let the children be 22. Split S into its two children, with label j. Go on with both.
- Let j ≥ k, and let the children be 11. In the notation above S = WR_{l−1} (or the same read backwards; for x = 1^j put l = j). For i = l−2, l−3, …, 0, as long as a+1+i ≥ k, split WR_{i+1} into WR_i and Z_i, with label a+1+i. Go on with Z_i. If all these i are used and a+1 ≥ k, split WR_0 into W and R_0, with label a+1, and go on with both. Otherwise the remaining WR_i is a block.

**Lemma 4.** (a) Every split divides an interval of T into two intervals.
(b) The labels lie in [k, H−1]. On a path from T down to a block they do not increase, and each label occurs at most twice.
(c) Each block has mass at most 2^{k+1}.
(d) Put ρ = 0.892. Let f_h = η_h for ⌈k/4⌉ ≤ h ≤ H−1 and f_h = 0 for all other integers h, and

  f*_h = sup_{s≥1} (f_h+f_{h−1}+…+f_{h−s+1})/s.

The biases of the two parts of a split with label h differ by at most

  Δ_h = 11f*_h+5ρ^h.                              (3.1)

*Proof.* (a) R_i is the end of R_{i+1} next to W.

(b) A child of S has height j, so all labels below it are at most j−1. The labels of the splits of WR_{l−1} are j−2, j−3, …, a+1, and a+1 a second time for the last split. All labels inside Z_i are less than its height a+1+i. Those inside W and R_0 are at most a.

(c) A tile of height at most k has mass at most 2^k. In a block WR_i that is not split, R_i has height at most k: either Z_i was split off, with label a+1+i, the last label ≥ k, which is k; or no split was made in this chain, and the height is j−1 ≤ k; or i = 0 and a+1 < k. Moreover W has mass at most 2^{max(a,0)}, and a is less than the height of R_i.

(d) *Children 22:* the difference is at most η_j ≤ f*_j.

*The last split W | R_0,* h = a+1 ≥ k ≥ 8: by (2.2) the difference is at most η_a+η_{a+1} ≤ 2f*_h, as a ≥ k−1 ≥ ⌈k/4⌉.

*A split of WR_{i+1},* h = a+1+i. The bias of WR_i differs from that of R_i by q_iD_i, where q_i = w/(w+M_i) and D_i = |β(R_i)−β(W)|. The biases of Z_i and R_i differ by at most η_h ≤ f*_h. So it is enough to show

  q_iD_i ≤ 10f*_h+5ρ^h.                          (3.2)

*Case a ≥ h/4.* Then a ≥ ⌈k/4⌉ ≥ 1. We claim

  q_iD_i ≤ 2q_i·Σ_{0≤s≤h−a}(1−q_i)^{⌊s/5⌋}η_{h−s}.              (3.3)

Use (2.6) r = ⌊i/4⌋ times and then (2.7) for the index i−4r ≤ 3. The masses M_i increase with i, so in each use the factor is at most 1−q_i. The use number t = 0, …, r−1 gives the terms η_{h−4t} and η_{h−4t−2}, with a factor at most (1−q_i)^t, and t ≥ ⌊(4t+2)/5⌋. The terms of (2.7) are η_{h−s} with 4r ≤ s ≤ 4r+4, with coefficients at most 2 and the factor (1−q_i)^r, and r ≥ ⌊(4r+4)/5⌋. All indices are at least a. Each index h−s occurs at most once in the first group, with s ≤ 4r−2, and the second group has s ≥ 4r. This proves (3.3).

All η in (3.3) are values of f. The numbers κ_s = q_i(1−q_i)^{⌊s/5⌋}, s ≥ 0, decrease and have the sum 5. So (κ_s) is a sum of functions c_n·1_{s<n} with c_n ≥ 0 and Σn·c_n = 5, and Σ_sκ_sf_{h−s} = Σ_nc_n(f_h+…+f_{h−n+1}) ≤ 5f*_h. This gives (3.2).

*Case a < h/4,* including a = −1. As D_i ≤ 2, w ≤ 2^{h/4} and M_i ≥ (4/3)^{h−3} by Lemma 1(b), q_iD_i ≤ 2w/M_i ≤ (128/27)·(2^{1/4}·¾)^h ≤ 5ρ^h. ∎

Lemma 4 has no law. The bound (3.1) holds at all splits at once.

## 4. Proof of Theorem 4

**Intervals.** Let T be a 2-tile of height H, k ≥ 8, and D = max_{k≤h<H}Δ_h (D = 0 if H = k). Let B be an interval of T that occurs in the partition of §3, M its mass, and 1 ≤ s ≤ M. Write a letter 2 as the sign +1 and a letter 1 as −1. We claim that the sum of the first s signs of B differs from s·β(B) by at most

  D·s·(1+log(M/s))+2^{k+2},                      (4.1)

and the same holds for the last s signs.

*Proof.* If B is a block, the difference is at most 2s ≤ 2·2^{k+1}. Let B be split into the intervals B₁, B₂ of masses L and R, and let δ = β(B₁)−β(B₂), |δ| ≤ D. Put φ_M(s) = s(1+log(M/s)) and φ_M(0) = 0.

Let s ≤ L. As β(B₁)−β(B) = δR/M, the difference for B is at most the one for B₁ plus D·s·R/M. Now R/M = 1−L/M ≤ log(M/L), and φ_L(s)+s·log(M/L) = φ_M(s).

Let s > L and t = s−L. The signs of B₁ and the first t signs of B₂ give, apart from the difference for B₂ and t, the term L(β(B₁)−β(B))+t(β(B₂)−β(B)) = δL(R−t)/M = δL(1−s/M). And φ_M(s)−φ_R(t) ≥ φ_M(s)−φ_M(t) = ∫_t^s log(M/z)dz ≥ L·log(M/s) ≥ L(1−s/M). The claim follows by induction. For the last s signs read backwards. ∎

*Theorem 4(a).* Since φ_M(s) ≤ M, an interval J of T with |J| ≥ α|T| is a difference of two initial intervals, and (4.1) with B = T gives

  |β(J)−β(T)| ≤ (2D+2^{k+3}/|T|)/α.                 (4.2)

Take k = ⌊H/3⌋ for large H. If e_m → 0, then f*_h ≤ sup_{i≥⌈k/4⌉}η_i → 0, so D → 0. And 2^{k+3}/|T| ≤ 8·2^{H/3}(3/4)^{H−3} → 0, since 2^{1/3} < 4/3. Nothing depends on the column of T. ∎

**From rows to prefixes.** We call the rows of K *flat* if for all α, t > 0 and all large H every factor of I_H of length at least α|I_H| has a bias that differs from m_H by less than t.

> *Claim.* If the rows are flat and m_H−m_{H−1} → 0, then the bias of K₁…K_N is m_H+o(1) for N_H < N ≤ N_{H+1}. So 2 has a density in K if and only if m_H converges, and then this density is (1+lim m_H)/2.       (4.3)

*Proof.* Fix r ≥ 1. By Lemma 1(c) the sites 1, …, N_{H−r} make up a share of at most (3/4)^r+2/N_H of the first N_H sites. The rows I_{H−r}, …, I_{H−1} have biases m_H+o(1). The remaining s = N−N_H sites begin the row I_H. Let α, t > 0. If s ≥ α|I_H|, their signs add up to s·m_H with an error of at most ts. Otherwise the error is at most 2α|I_H|. As P(x) ≤ 2x, |I_H| ≤ N_H < N. So the limsup of the difference between the bias of K₁…K_N and m_H is at most 2(3/4)^r+t+2α, for all r, t and α. The share of 2s in a word of bias β is (1+β)/2. If the density exists, take N = N_{H+1} to see that m_H converges. ∎

*Theorem 4(b).* The column of the row I_H is κ₁…κ_H with κ_i = K_{P^i(2)+1}. The cut 3 = P(2) has the column κ₂κ₃…, and as K_3 = 2 this is also g₂(κ₁κ₂…). And κ₁ = K_4 = 1. So κ₁…κ_H = 1g₂(κ₁…κ_{H−1}), and (2.2) gives |m_H−m_{H−1}| ≤ η_H+η_{H−1} → 0 for H ≥ 2. The rows are flat by (a). Use (4.3). ∎

## 5. Proof of Theorem 6

**Lemma 5 (one-sided maximal inequality).** Let f ≥ 0 be a function on ℤ with finite support and f* as in Lemma 4. Then Σ(f*_h)² ≤ 4Σf_h².

*Proof.* Let t > 0. The set E = {h : f*_h > t} is finite. Take its largest element h and the shortest interval [h−s+1, h] on which f has a mean above t. Each shorter interval that ends at h has a mean of at most t. So for 0 ≤ s′ < s the mean over [h−s+1, h−s′] is above t, and h−s′ ∈ E. So the interval lies in E. Remove it and go on with the largest element of E below it. This divides E into intervals with means above t. So t·#E ≤ Σ_{h∈E}f_h. Integrate over t > 0: ½Σ(f*_h)² ≤ Σf_hf*_h. The sum on the left is finite, as f*_h = O(1/h) for h → ∞ and f*_h = 0 below the support. Use Cauchy–Schwarz. ∎

**Exponential moments.** Draw a site of T uniformly, and let X be the bias of the block of §3 that contains it. For every real λ

  E exp(λ(X−β(T))) ≤ exp(λ²V/2),                 (5.1)

with V as in Theorem 6.

*Proof.* For an interval B of the partition let s(B) be the largest sum ΣΔ_h² over the labels h on a path from B down to a block. We show E_B exp(λ(X−β(B))) ≤ exp(λ²s(B)/8) for a uniform site of B, by induction. For a block X = β(B). Let B be split with label h into B₁ and B₂. The site lies in B_i with probability |B_i|/|B|, and is then uniform in B_i. The bias of the part that contains it has the mean β(B) and takes two values at a distance of at most D_h. By Hoeffding's lemma its exponential moment is at most exp(λ²D_h²/8). With s(B_i)+D_h² ≤ s(B) the claim follows.

By Lemma 4(b), s(T)/8 ≤ ¼Σ_{h=k}^{H−1}Δ_h². As Δ_h² ≤ 242(f*_h)²+50ρ^{2h}, Lemma 5 gives

  ½Σ_{h=k}^{H−1}Δ_h² ≤ 121·4·Σf_h²+25ρ^{2k}/(1−ρ²) ≤ V,

because 25/(1−ρ²) < 125 and Σf_h² = Σ_{⌈k/4⌉−1≤m≤H−2}e_m². ∎

**Windows.** Let T = T₁…T_{|T|}, and let X(z) be the bias of the block that contains the site z. For 0 ≤ s ≤ |T|−n let W_s be the window T_{s+1}…T_{s+n}. Replace each sign in W_s by X at its site. The sum over a block inside the window does not change. At most two blocks are cut by the ends of the window, and each costs at most 2·2^{k+1}. So β(W_s) differs from A_s = n^{−1}Σ_{i=1}^nX(s+i) by at most 2^{k+3}/n. Let u = t−2^{k+3}/n; we may suppose u > 0. For λ > 0, by convexity and (5.1),

  Σ_s exp(λ(A_s−β(T))) ≤ n^{−1}Σ_{i=1}^nΣ_s exp(λ(X(s+i)−β(T))) ≤ |T|·exp(λ²V/2).

In the last step s+i runs through different sites of T for fixed i (*change of law*, see §1.4). So at most |T|·exp(λ²V/2−λu) windows have β(W_s) ≥ β(T)+t. Take λ = u/V. The other sign is the same with λ < 0. ∎

**Under (F).** For every t > 0 and A > 0 there is a constant C, which depends only on t, A and the sequence (e_m), such that for every 2-tile T and 1 ≤ n ≤ |T|

  at most C·n^{−A}|T| windows of n letters inside T have a bias that differs from β(T) by t or more.  (5.2)

*Proof.* We may suppose that n ≥ 2^16. Put k = ⌊½log₂n⌋ ≥ 8. T has height H ≥ log₂|T| ≥ k. Then 2^{k+3}/n ≤ 8n^{−1/2}. By (F), V ≤ 484Σ_{m≥⌈k/4⌉−1}e_m²+125ρ^{2k} = o(1/k) = o(1/log n), uniformly in T. So the bound in Theorem 6 is at most n^{−A}|T| for all large n. For the other n enlarge C. ∎

## 6. Proof of Theorem 3

### 6.1 Columns of cuts

For a cut x ≥ 0 let c(x) = y₁y₂… be the infinite column with y_i = K_{P^i(x)+1}. Let S delete the first letter of a column. Then

  c(P(x)) = Sc(x), c(x+1) = g_c(c(x)) with the letter c = K_{x+1}.             (6.1)

F_h(x) is ψ_h of the first h letters of c(x). So it is a function of the column. It is defined at every cut, also if K_{x+1} = 1. As K_3 = 2, m_h = F_h(2).

By (2.3) with n = h+1 and (2.4), with (6.1),

  ω_h ≤ A_h = 5η_h+5η_{h+1}+2η_{h+2} for h ≥ 1.             (6.2)

**Lemma 6 (two cuts).** Let p, p′ be cuts of K with |p−p′| ≤ w, where w ≥ 2, and g = ⌈log_{4/3}w⌉. Then for h ≥ 1

  |F_h(p)−F_h(p′)| ≤ 5·Σ_{i=h}^{h+g}ω_i.                 (6.3)

*Proof.* Let p < p′ and d = p′−p. Let n be the largest cut with P(n) ≤ p, and n′ the same for p′. Then p−P(n) ≤ 1, as runs have at most two letters, and also p′−P(n′) ≤ 1. Going from p to P(n) at height i costs at most ω_i, and so does going from P(n) at height i to n at height i+1. For both cuts this is at most 4ω_i. Let r = n′−n ≥ 0. Then P(n′)−P(n) ≤ d+1, and P(n′)−P(n) ≥ r+⌊r/3⌋ ≥ (4r−2)/3, as K has no 111. So r−5 ≤ ¾(d−5). Do this at the heights h, h+1, …, h+g−1. At the end the distance is less than 6, since (3/4)^gw ≤ 1. Cross these at most five letters at height h+g, at a cost of at most 5ω_{h+g}. ∎

**From now on assume (K1).** Then ω_h → 0. For each fixed cut p, (6.3) with p′ = 2 gives

  F_h(p)−m_h → 0 as h → ∞.                      (6.4)

And c(3) = c(P(2)) = Sc(2). So F_{h+1}(2) differs from F_h(3) by at most ω_h, and F_h(3) from F_h(2) by at most ω_h:

  |m_{h+1}−m_h| ≤ 2ω_h → 0.                     (6.5)

**This is the place in the proof of Theorem 3 where P(2) = 3 is used.** It ties consecutive rows together (see §8).

### 6.2 Windows of a tile and their images

For a factor U = K(p, p′] of K write U_h = K(P^h(p), P^h(p′)] for its h-th image, U_0 = U. If T is a 2-tile of K, so is T_h. The number of letters of U_{h+1} is the letter sum of U_h, that is |U_h|·(3+β(U_h))/2.

**Lemma 7 (trimming).** Let U be a word of n letters, −1 ≤ β₀ ≤ 1, 0 < t ≤ 2 and |β(U)−β₀| ≥ t. Let d be an integer with 1 ≤ d ≤ tn/16. Then at least tn/8 of the windows of d letters inside U have a bias that differs from β₀ by t/2 or more.

*Proof.* Let β(U) ≥ β₀+t; the other case is the same. The *excess* of a word is the sum of its signs minus β₀ times its length; each letter contributes at most 2 in size. U has excess at least tn. For each offset 0 ≤ o < d cut U from the place o on into consecutive words of d letters. Fewer than 2d letters are left at the two ends. So these words have together an excess of at least tn−4d ≥ ¾tn. Those with excess below td/2 give at most (n/d)·td/2 = tn/2. Each other one gives at most 2d. So there are at least tn/(8d) others. The windows for different o are different. ∎

**From now on assume (K2) too,** with the exponent τ. For 0 < ε ≤ ¼ put r(ε) = (1−2ε/5)^{−1}(5/4−ε/2)^{−τ}. As ε → 0 this tends to (5/4)^{−τ} < 1. Fix ε with r = r(ε) < 1; how small ε has to be will be said below.

**Lemma 8 (first failures).** For 0 < t ≤ 2 there is a constant C(t), which depends on t, ε and the C_t of (K2), such that the following holds. Let L ≥ 1, let T be a 2-tile of K with |T| ≥ max(8, 2L), and let h ≥ 0 with tL(5/4−ε/2)^h ≥ 16. Consider the words U of L letters inside T, one for each start, such that

  |β(U_i)−β(T_i)| < ε for all 0 ≤ i < h, and |β(U_h)−β(T_h)| ≥ t.

Their number is at most C(t)·L^{−τ}r^h|T|.

*Proof.* Put b_i = |T_{i+1}|/|T_i| = (3+β(T_i))/2. By Lemma 1(c), b_i ≥ 4/3−2/(3|T_i|) ≥ 5/4. Let U be counted. Then |U_{i+1}|/|U_i| ≥ b_i−ε/2 for i < h, so

  n = |U_h| ≥ LD, D = Π_{i<h}(b_i−ε/2) ≥ (5/4−ε/2)^h.

Let d = ⌊tLD/16⌋. Then d ≥ 1, d ≥ tLD/32 and d ≤ tn/16. By Lemma 7 at least tLD/8 windows of d letters inside U_h have a bias that differs from β(T_h) by t/2 or more. Now take only starts in one residue class mod L. The words U are then disjoint, so their images U_h are disjoint parts of T_h, and the windows found in them are different. By (K2) for T_h there are at most C_{t/2}d^{−τ}|T_h| such windows (*change of law*, see §1.4). So at most 8C_{t/2}d^{−τ}|T_h|/(tLD) starts in this class are counted. Sum over the L classes. With |T_h| = |T|·Πb_i the number is at most

  (8·32^τC_{t/2}/t^{1+τ})·(LD)^{−τ}·Π_{i<h}b_i/(b_i−ε/2)·|T|.

As b_i ≥ 5/4, the product is at most (1−2ε/5)^{−h}. And D^{−τ} ≤ (5/4−ε/2)^{−τh}. ∎

*Consequence.* If L is large enough, in terms of ε and the constants of (K2), then for every 2-tile T of K with |T| ≥ max(8, 2L)

  |β(U_h)−β(T_h)| < ε for all h ≥ 0                     (6.6)

holds for the words U of L letters at all but at most |T|/8 starts in T. Indeed, take t = ε and L ≥ 16/ε. For each U that violates (6.6) there is a first h at which it fails. The sum of the bounds of Lemma 8 over h ≥ 0 is C(ε)L^{−τ}|T|/(1−r). All these sets of starts are subsets of one finite set, so infinitely many h do no harm. There are |T|−L+1 ≥ |T|/2 starts in all.

**Lemma 9 (a word and a sign fix the column).** Let U be a word and σ = ±1. There is at most one infinite column y such that, for every h ≥ 1, the expansion of U with first letters y₁…y_h has a bias of the sign σ (and not 0).

*Proof.* Given y₁…y_{h−1}, the two choices of y_h give complementary words, with opposite biases. At most one of them has the sign σ. ∎

If U = K(s, s+L], the first letters of its images in K are the letters of the column c(s).

### 6.3 Flat rows

The rows of K are flat (§4). Suppose that I_H has a factor of n ≥ α|I_H| letters whose bias differs from m_H by t or more, 0 < t ≤ 2. For d = ⌊tn/16⌋ Lemma 7 gives at least tn/8 ≥ αt|I_H|/8 windows of d letters in I_H whose bias differs from m_H by t/2 or more. By (K2) there are at most C_{t/2}d^{−τ}|I_H|. As d → ∞ with H, this is impossible for large H. With (6.5) and (4.3): **2 has a density in K if and only if m_H converges.**

### 6.4 The row biases converge

By (6.5) the cluster values of the sequence m_H form a closed interval. So it is enough to show that for every δ ∈ (0,1] there are only finitely many cluster values m with |m| ≥ δ.

Fix δ. Choose ε ≤ δ/2 as above, and L as in (6.6). Both depend on δ but not on m. For i ≥ 1 put t_i = ε/i, and choose h_i such that t_iL(5/4−ε/2)^h ≥ 16 for h ≥ h_i and Σ_{h≥h_i}C(t_i)L^{−τ}r^h ≤ 2^{−i}/8. By Lemma 8, for every 2-tile T of K with |T| ≥ max(8, 2L), the words U of L letters at all but at most |T|/8+|T|/8 starts in T satisfy (6.6) and

  |β(U_h)−β(T_h)| < t_i for all i ≥ 1 and h ≥ h_i.               (6.7)

As |T|/4 < |T|/2, there is at least one such start.

Let m be a cluster value with |m| ≥ δ, and m_j → m along a sequence of j. For each large j of the sequence take such a start s_j in T = I_j. Here T_h = I_{j+h}. Pass to a subsequence such that the words U = K(s_j, s_j+L] are all equal and the columns c(s_j) converge to a column y, letter by letter. Fix h. For large j of the subsequence the h-th image of K(s_j, s_j+L] is the expansion U^{(h)} of U with first letters y₁…y_h. By (6.5) m_{j+h} → m. So

  |β(U^{(h)})−m| ≤ ε ≤ δ/2 for all h ≥ 0, and |β(U^{(h)})−m| ≤ t_i for all i and h ≥ h_i.

By the first, all β(U^{(h)}) have the sign of m. By Lemma 9 the word U and the sign of m determine y and so all U^{(h)}. By the second, m = lim β(U^{(h)}). So U and the sign determine m, and there are at most 2·2^L cluster values with |m| ≥ δ. ∎

We only used that for each fixed h, m_{j+h} → m along the sequence. No uniformity in h is claimed.

### 6.5 If the limit is not 0, K has finitely many columns

Suppose that m = lim m_H ≠ 0. Let σ be its sign and θ = |m|/2. We show that **the set of all columns c(x), x ≥ 0, is finite.**

**Good cuts.** Choose ε ≤ θ/4 with ε ≤ ¼ and r(ε) < 1 as in §6.2, and L as in (6.6). Let 𝒢 be the set of all columns y such that for some word U of L letters over {1,2} the expansions of U with first letters y₁…y_h have a bias of the sign σ for all h ≥ 1. By Lemma 9, #𝒢 ≤ 2^L. Call a cut p of K *good* if c(p) ∈ 𝒢.

> (G) Let T be a 2-tile of K with |T| ≥ max(8, 2L) and σβ(T_h) ≥ ¾θ for all h ≥ 0. Then some start s in T is a good cut.

Indeed, take s with (6.6). Then σβ(U_h) > ¾θ−ε ≥ θ/2 for all h.

There are finitely many good columns. For each one that occurs in K take one cut p with this column and use (6.4). F_h depends on the column only. So there is an H₁ with

  σF_h(p) ≥ (7/8)θ for **all** good cuts p of K and all h ≥ H₁.             (6.8)

H₁ depends on K, θ and L. It is not effective.

**Lemma 10 (the distance shrinks).** For w ≥ 2 put s(w) = ⌈¼log₂w⌉. There is W ≥ 2 such that for all w ≥ W: if a cut q is within distance w of a good cut, then every cut n with P^{s(w)}(q) ≤ n ≤ P^{s(w)}(q+1) is within distance √w of a good cut.

*Proof.* Let p be the good cut and s = s(w). Among the cuts q, q+1, q+2 there is one, q′, with K_{q′+1} = 2, as K has no 111. So |q′−p| ≤ w+2.

Let h ≥ s. Then log₂w ≤ 4h. In (6.3) for p and q′, g ≤ log_{4/3}(w+2)+1 ≤ 2.41·(4h+1)+1, so h+g ≤ 11h if h is large. The range h ≤ i ≤ 11h is covered by four intervals [n, 2n] with n ≥ h. So by (K1) the right side of (6.3) is at most θ/8 for all h ≥ s(w), if w ≥ W and W is large. Let also s(W) ≥ H₁. Then (6.8) gives σF_h(q′) ≥ ¾θ for all h ≥ s.

Let T = K(P^s(q′), P^s(q′+1)]. This is a 2-tile of K, and T_h has the bias F_{s+h}(q′). So σβ(T_h) ≥ ¾θ for all h ≥ 0. By Lemma 1(b) W can also be taken so large that every 2-tile of height at least s(W) has at least max(8, 2L) letters. Then (G) applies to T: *W is so large that every such tile of height at least s(W) contains the start of a word of L letters that never fails.* So T contains a good cut f. Both f and n lie between P^s(q) and P^s(q+3). As P(x′)−P(x) ≤ 2(x′−x), |f−n| ≤ 3·2^s ≤ 6w^{1/4} ≤ √w if w ≥ 6⁴. ∎

The order of the choices is: θ, ε, L, the set 𝒢, H₁, W. None of them depends on w. The margin falls from 7θ/8 to 3θ/4 and θ/2 in each use of Lemma 10. It is restored each time by (6.8), because the new good cut has one of the same finitely many columns.

**End of the proof.** *A good cut exists:* apply (G) to T = I_j for a large j, since σm_h ≥ ¾θ for all large h. Now take a row I_{j_0}. All cuts x with N_{j_0} ≤ x ≤ N_{j_0+1} are within some finite distance w_0 ≥ W of this good cut. Put w_{i+1} = max(W, √w_i) and j_{i+1} = j_i+s(w_i). Every cut of the row I_{j_{i+1}} lies between P^s(q) and P^s(q+1) for a cut q of I_{j_i} with q < N_{j_i+1}, s = s(w_i). By Lemma 10 and induction, every cut of I_{j_i} is within w_i of a good cut, for all i. (Within √w_i is within w_{i+1}.) After finitely many steps w_i = W. From then on, every cut of I_{j_i} is reached from a good cut by crossing at most W letters, forwards or backwards. By (6.1), and since the maps g₁, g₂ are bijections, only finitely many columns occur in these rows.

A cut of the row I_{j+1} is P(q) or P(q)+1 for a cut q of I_j. Its column is Sc(q), or g_c(Sc(q)) with c the first letter of c(q). So it is determined by c(q) and this choice. The rows between I_{j_i} and I_{j_{i+1}} are at most s(W) steps below I_{j_i}. So all rows from some row on have together only finitely many columns. The cuts before that row are finite in number. ∎

### 6.6 Finitely many columns make K morphic

**Lemma 11** [PL, §3]. If the set of columns c(x), x ≥ 0, is finite, K is morphic.

*Proof.* For x ≥ 1 let v_x = (K_{x+1}, c(x)) be the *type* of the cut x. There are finitely many types. Define a substitution ζ on them. For a type (a, iu), with the first letter i of the column,

  ζ(1, iu) = (i, u), ζ(2, iu) = (i, u)(i, g_iu).

By (6.1) and §2, if K_{x+1} has the type v_x, then ζ(v_x) lists the types of the letters of K(P(x), P(x+1)], in order. In particular they are types of cuts of K. As P(1) = 1, ζ(v₁)ζ(v₂)ζ(v₃)… = v₁v₂v₃…. As K_2 = 2, ζ(v₁) = v₁v₂. So ζ(v₂)ζ(v₃)… = v₃v₄….

Take two new letters b₀, b₁ and put ζ(b₀) = b₀b₁, ζ(b₁) = v₂. Then ζ(b₀)ζ(b₁)ζ(v₂)ζ(v₃)… = b₀b₁v₂v₃v₄…. No image is empty, so ζⁿ(b₀) grows and b₀b₁v₂v₃… = ζ^ω(b₀). Map b₀ to 1, b₁ to 2 and each type to its letter. The image is K_1K_2K_3… = K. ∎

### 6.7 End of the proof of Theorem 3

By §6.4 m_H converges, and by §6.3 the density exists; it is (1+m)/2 with m = lim m_H. If it is not 1/2, then m ≠ 0, and K is morphic by §6.5 and Lemma 11. Conversely, let K be morphic. Then K has a parity lock [PL, Theorem A], and the density, which exists, is irrational [PL, Appendix A(iii)]. So it is not 1/2. ∎

## 7. Proofs of Theorem 1, Corollary 2 and Proposition 5

**Theorem 1.** Assume (F). By Cauchy–Schwarz (Σ_{n≤h≤2n+2}η_h)² ≤ (n+3)·Σ_{m≥n−1}e_m² → 0. With (6.2) this gives (K1). And (K2) is (5.2), with any τ; (5.2) holds for all 2-tiles, in particular for those of K, with one constant. So Theorem 3 applies. (F) implies e_m → 0, so Proposition 5 gives the last sentence. ∎

**Corollary 2.** Suppose that K contains every smooth word. Let w be a smooth word. There are letters a, b such that awb is smooth, and both expansions of awb, with first letter 1 and with first letter 2, are smooth. So both occur in K. In them w is read as a word of complete runs of K. In the two occurrences the first of these runs has opposite letters. Run number i of K has the letter 1 exactly if i is odd. So w starts in K at places of both parities. This holds for every w, so K has no parity lock, and K is not morphic [PL, Theorem A]. Use Theorem 1. ∎

**Proposition 5.** Let e_m → 0, and let K be morphic. By [PL, Theorem A] K has a parity lock: for some h₀ ≥ 3 every word of h₀ letters occurs in K only at places of one parity.

*There are finitely many columns* [PL, §3]. Let v = K(x, x+h₀]. By the lock v determines the parity of x, hence the letter y₁ = K_{P(x)+1} of run number x+1, hence the word K(P(x), P(x+h₀)] and its first h₀ letters K(P(x), P(x)+h₀]. Go on with P(x) in place of x. So v determines c(x).

*Uniform errors.* By (6.2) ω_h → 0. So (6.4) and (6.5) hold; their proofs used nothing else. F_h(x) depends only on the column, so ε_h = sup_{x≥0}|F_h(x)−m_h| → 0.

*Tiles of a 1.* Let K_{x+1} = 1, and let c(x) begin with exactly i letters 1, i < ∞. After i+1 expansions the letter is a 2, at the cut P^{i+1}(x). So for j > i its tile of height j has the bias F_{j−i−1}(P^{i+1}(x)). As there are finitely many columns, these i are bounded, and by (6.5) this bias is m_j+o(1) as j → ∞, uniformly in x. If c(x) = 111…, the tile is one letter for every j.

*Windows.* Fix j. A factor of K of n letters consists of whole tiles K(P^j(x), P^j(x+1)] and of parts of at most two others, which have at most 2·2^j letters. Tiles that stay single letters come from letters 1. There are at most two of these next to each letter 2, and a 2-tile has at least (4/3)^{j−3} letters. So for n → ∞ the share of these single letters is at most 2(3/4)^{j−3}+o(1). All other whole tiles have the bias m_j+o(1) as j → ∞. So there are δ_j → 0 such that for each j and all n ≥ n(j) all factors of n letters have a bias within δ_j of m_j. Hence m_j is a Cauchy sequence, and the biases of the factors of n letters converge to its limit, uniformly. This is the uniform frequency. It is also the density along prefixes, so it is irrational by [PL, Appendix A(iii)]. ∎

## 8. What the proof uses

**Where the alphabet {1,2} and K enter.** Three facts on the alphabet are used in §§2 to 6: no row contains 111; the crossing rule (2.1) holds at every cut; the two choices of a first letter give complementary rows, so the sign of the bias fixes the choice. The direction "morphic implies not 1/2" uses a fourth fact, inside [PL, Appendix A(iii)]: at density 1/2 the mean letter is 3/2, which is not an algebraic integer. Over {1,3} or {2,4} it is the integer 2 or 3, and the argument fails. Over {2,4} the statement itself is false: the sequence over {2,4} that starts with 2 and equals its own run-length sequence is morphic, by 22→2244 and 44→22224444, and has density 1/2. *K itself* enters through P(2) = 3, in (6.5): consecutive rows have nearly the same bias, so all late rows have one sign. In place of K one can take a 2 with an arbitrary infinite column y and all its images as rows. Without (6.5) the sign could change with the height. Then the good columns could be different in each row, and §6.5 would give finitely many columns in each row only.

**The alphabet {1,3}** shows that this can happen. There every crossing exchanges the letters of the column. So a letter 3 with column y has at most two columns in each row below it, but infinitely many in all if y is not eventually periodic. The analogue of e_m decays exponentially [LC, Proposition 11]. The bias is here (#3−#1)/length. For the column 3²1 3³1 3⁴1… the biases are at least 0.19 in size at all heights from 6 to 300, with changing signs. This is a numerical observation (`check.sh`) and is not proved for all heights. For the letter 3 and the column 333… the bias tends to 0.2055… [LC, Proposition 11]. So an analogue of (F) is true over {1,3}, and it does not give the value 1/2.

**Words with a free choice of letters.** There are sequences over larger alphabets that equal their own run-length sequence and have a density different from 1/2.
- *Over {1, 2, 1+2^s}, s ≥ 12,* see [SB, Theorem 6.1]. The letters 1 and 1+2^s can be chosen freely where the rule asks for an odd letter. So the parities in the column and the sign do not fix the next row. Lemmas 9 and 11 fail.
- *Over {1,3,5}* all letters are odd, so if the column of a cut records parities, there are only two columns. The step from good cuts to finitely many columns is then true. What fails is Lemma 11, and the passage from one row to the next: a letter and its parity column do not determine the children, because the letter of a run, for example 3 or 5, is not a function of them.

So the theorem uses more than concentration and bias: it uses that a letter and its column determine everything below.

## 9. What is open

- *Is (F) true?* Does e_m tend to 0 at all?
- *Is K morphic?* This is a known open problem. Theorem 1 says that under (F) it is the same question as Keane's.
- *(K1) and (K2)* are asked of K only. We do not know how to prove them without a bound on all columns. (K1) is still a supremum over all cuts of K.
- *Is Σ_{n≤m≤2n}e_m → 0 enough?* This gives (K1). Only (K2) needs more.

## 10. Checks

`check.sh` (about ten seconds, Python 3, standard library) runs `code/check.py` and compares the output with `expected/`. Lengths and letter counts are exact. Quotients and e_m are floating point. The program tests on finite cases:
- Lemma 1 on literal words (height ≤ 8) and by tables; Lemma 2 for all columns with heights up to 16; it recomputes e_m for m ≤ 15;
- (2.5), (2.6), (3.3) and (3.2) for all columns up to height 16;
- Lemma 5 on 200 sequences;
- the partition of §3 on 703 literal tiles: intervals, labels, masses, the difference at every split, (3.1) for k ≥ 8;
- (4.1), (5.1) and Theorem 6 on these tiles, *in a sharper form*: with the largest actual difference at each label in place of Δ_h, and with the actual size of the blocks. At these heights the printed constants give bounds above 1, so Theorem 6 itself says nothing there;
- (6.1) at 3000 cuts of K, the shrinking of distances in Lemma 6, and (6.3) for distances up to 12, with ω_i replaced by its maximum over these cuts;
- Lemma 7 on random words, and the counting in Lemma 8. On tiles of K no word fails at the sizes tested, so the count is also tested on synthetic rows with freely chosen letters;
- Lemma 9 for all words of 2 to 6 letters without 111 and 222: at most one column of 11 letters;
- the substitution of Lemma 11 on columns cut off at depth 14;
- the {1,3} example of §8.

No proof depends on the program. It does not test (F), (K1), (K2), Lemma 10 or any limit statement.

## References

- [CA] J. Paglino, *The two sides of a cut on average*, this repository, [structure/cut-averages](../cut-averages/NOTE.md).
- [CH] J. Cassaigne, R. Henry, *The complexity of smooth words over binary alphabets*, arXiv:2603.10733 (preprint).
- [DC] A. Della Corte, *Kolakoski sequence: links between recurrence, symmetry and limit density*, Open J. Discrete Appl. Math. 4 (2021), 29–44; arXiv:2002.08306.
- [De] F. M. Dekking, *On the structure of self-generating sequences*, Séminaire de Théorie des Nombres de Bordeaux 1980–81, Exposé 31.
- [FM] J. Paglino, *What follows if the Kolakoski sequence has finitely many minimal subsystems*, this repository, [structure/finitely-many-subsystems](../finitely-many-subsystems/NOTE.md).
- [Ke] M. S. Keane, *Ergodic theory and subshifts of finite type*, in: Ergodic Theory, Symbolic Dynamics and Hyperbolic Spaces, Oxford University Press, 1991, 35–70.
- [LC] J. Paglino, *Comparing the two sides of a cut in iterated run-length expansions*, this repository, [structure/local-comparison](../local-comparison/NOTE.md).
- [OM] J. Paglino, *One mean letter in every limit law of the Kolakoski sequence, under a condition on cancellation*, this repository, [structure/one-mean](../one-mean/NOTE.md).
- [PL] J. Paglino, *Parity lock is equivalent to morphicity for the Kolakoski word*, this repository, [structure/parity-lock-morphicity](../parity-lock-morphicity/NOTE.md).
- [SB] J. Paglino, *A self-reader with linearly many opposite seeds: a barrier for the opposite-seed route to Dekking's conjecture*, this repository, [structure/self-reader-barrier](../self-reader-barrier/NOTE.md).
