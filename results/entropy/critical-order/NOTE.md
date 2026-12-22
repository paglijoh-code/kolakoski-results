# Smooth words over {1,2}: when the count and the entropy have exactly the critical order

**Author:** Johnny Paglino

**Abstract.** Let p(n) be the number of smooth words of length n over {1,2}, and let H(n) be the entropy of a window of n letters under Dekking's law μ, a shift-invariant probability on the smooth sequences. The critical exponent is ρ = log 3/log(3/2) = 2.7095…. Dekking conjectured that p(n) has exact order n^ρ, and ρ·log n is the corresponding size for H(n). We ask when these orders are exact. Expand a single 2 again and again, choosing the starting letter of each expansion (its phase) freely. We prove that H(n) = ρ log n + O(1) if and only if the length-weighted law of the phases is equivalent to fair coin tossing (the two laws have the same null sets). Otherwise ρ log n − H(n) tends to infinity. The conjectured order of p(n) implies the bounded case. We also describe p(n)/n^ρ by a continuous periodic function of log n when the conjecture holds, prove limsup p(n)/n^ρ ≥ 0.05135 without any hypothesis, and show that p(n)/n^ρ has no limit if one explicit moment is below 1.03158. **It is not known which case holds,** for the entropy or for the count, and no bound for the moment is proved. Nothing follows for the density of 2s in the Kolakoski sequence K, or for whether every smooth word occurs in K.

**Status.** Proved, with the inputs named in §2. The parts were checked by independent referees on earlier write-ups. Another referee then checked the present text line by line, including the proofs that nobody else had read before (Lemmas 2.3 and 2.5, Propositions 5.1, 5.2 and 7.1), found no gap, and asked for small repairs, mostly to credits, which are applied. The hypothesis of Theorem 6 and the conditions of Proposition 7.1 are not proved. `check.sh` tests identities and inequalities on small cases; no proof depends on it.

**Disclosure.** This result was discovered with AI research tools, directed by the author. The proofs were checked by independent AI referees.

---

## 1. Results

Throughout, q = 3/2, D = log 2/log q = 1.7095… and **ρ = 1 + D = log 3/log q**. So q^D = 2 and q^ρ = 3. Logarithms are natural, φ(x) = x log x with φ(0) = 0, and y₊ = max(y,0).

**Expansions.** For a word w = w₁⋯w_l over {1,2} and a letter c, let R_c(w) be the word with run lengths w₁, …, w_l whose first run has letter c. Start with the single letter 2 and put U₀ = 2, U_k = R_{v_{k−1}}(U_{k−1}). The letters v₀, v₁, … are the *phases*. Let L_k = |U_k|. It depends only on v₀, …, v_{k−2}, because replacing the last phase by the other letter replaces U_k by its complement.

**The two laws of the phases.** β is the *fair law*: v₀, v₁, … are independent, each 1 or 2 with probability ½. By §2 the mean of L_k under β is 2q^{k−1}. The *length-weighted law* λ gives each string its fair probability times the relative length of its expansion:

λ[v₀⋯v_{j−1}] = 2^{−j}·L_{j+1}(v₀⋯v_{j−1})/(2q^j) = L_{j+1}(v₀⋯v_{j−1})/(2·3^j).  (1.1)

These numbers are consistent and define a probability λ on {1,2}^ℕ (§2). λ is the law of the phases below a letter 2 as seen from a typical site under Dekking's law [DL, §6, where it is called ν]. We write λ ~ β if λ and β have the same null sets, and λ ⊥ β if they are carried by disjoint sets.

**Dekking's law and entropy.** μ is Dekking's shift-invariant probability on the smooth sequences (§2), and

H(n) = −Σ_{|w|=n} μ[w] log μ[w].

**Theorem 1 (the entropy).** If λ ~ β, then H(n) = ρ log n + O(1). If not, then λ ⊥ β and ρ log n − H(n) → +∞ along all n. In particular

H(n) = ρ log n + O(1) if and only if λ ~ β.

**Theorem 2 (the count).** If p(n) = Θ(n^ρ), then λ ~ β, and hence H(n) = ρ log n + O(1). So if ρ log n − H(n) is unbounded, then p(n)/n^ρ → ∞.

We do not know whether the converse of Theorem 2 holds, nor which alternative of Theorem 1 is true.

Theorem 1 comes from an exact formula. For a ∈ {ε,1,2} let u₀ = a, u_j = P_{V_j}(u_{j−1}), where V₁, V₂, … are independent fair letters and P is the padded expansion of §2. Put Y_j = |u_j| + 4 and X_j = Y_j/(m_a q^j) for j ≥ 1, with m_ε = 4, m₁ = 14/3, m₂ = 16/3. For n ≥ 6 let τ be the first j with Y_j ≥ n + 3, and

K_a(n) = E φ(X_τ),  K_a(∞) = sup_{j≥1} E φ(X_j).

Here E is over the fair letters V_j. As E X_τ = 1, K_a(n) ≥ 0 is the relative entropy, with respect to the fair law, of the length-weighted law stopped at length n − 1.

**Theorem 3 (exact formula).** With γ_ε = (5/3) log 2 − log 3 = 0.0566… and γ₁ = γ₂ = ½ log 3 − (2/3) log 2 = 0.0872…, for all n ≥ 6

H(n) = ρ log(n+3) − (1/log q)·Σ_a γ_a m_a K_a(n) + r(n), −4.68 < r(n) < −1.14.  (1.2)

Each K_a(n) is nondecreasing in n and tends to K_a(∞) ∈ [0,∞].

So H(n) < ρ log(n+3) − 1.14 for n ≥ 6 in every case. What is open is only whether the defect is bounded.

**The moment.** For the count we use the chain with root a = ε, for which X_j = Y_j/(4q^j) also makes sense for j = 0 (X₀ = 1). Let

**m = sup_k E X_k^{−D} ∈ [1,∞].**  (1.3)

This is the only normalisation of the moment used in this note; Remark 2.6 compares it with the one in our note [OA]. By [OA], m < ∞ if and only if p(n) = Θ(n^ρ), and p(n)/n^ρ → ∞ if m = ∞. The martingale X_k has an almost sure limit X_∞ (§2).

**Theorem 4 (the profile).** Suppose p(n) = Θ(n^ρ), that is, m < ∞. Put

Φ(θ) = 4^{−D} Σ_{j∈ℤ} 2^{j−θ} E(1 − q^{j−θ}X_∞)₊.  (1.4)

Φ is continuous, positive and has period 1. If θ_n is the fractional part of log_q((n+3)/4), then p(n)/(n+3)^ρ − Φ(θ_n) → 0. The limit points of p(n)/n^ρ are exactly the values of Φ, and the mean of Φ over a period is 4^{−D}m/(ρ log 2).

**Theorem 5 (a lower bound without hypothesis).** For all integers n ≥ 1 and h ≥ −1,

p(n) ≥ 2^{h+1}(n+3) − 2·3^{h+1}.  (1.5)

Hence limsup p(n)/n^ρ ≥ C₀, where C₀ = (2/ρ)·4^{−D}·s^D = 0.051352… and s = 4 log 2/(3 log 3) = 0.84124….

**Theorem 6 (oscillation, under a numerical hypothesis).** Let M₀ = 2 log 2·s^D = 1.031584…. If m < M₀, then

liminf p(n)/n^ρ ≤ C₀·m/M₀ < C₀ ≤ limsup p(n)/n^ρ,

so p(n)/n^ρ has no limit, and every number in [C₀m/M₀, C₀] is a limit point.

The hypothesis m < M₀ is stronger than the conjecture p(n) = Θ(n^ρ), which only says m < ∞. Computed: E X₁₅^{−D} = 1.00549…. The numbers E X_k^{−D} increase with k, so this is a lower bound for m. No upper bound for m is proved.

**What is random, and what is counted.** Each statement uses one of four laws.

- *Site law*: μ, used only in H(n). A site is a fixed position in a sequence drawn from μ.
- *Fair phases*: independent fair letters, v_i for the expansions of a 2 or V_j for the padded words. All expectations E and probabilities P below are of this kind unless another law is named.
- *Length-weighted law*: a fair law multiplied by a length divided by its mean, such as λ. In §6 a weight X_∞^{−D} also occurs; it is named there.
- *Counting*: p(n) counts words, each once.

A change from one law to another is marked **[change of law]**. No statement is made about sites, cuts or ancestors in K.

## 2. Tools

**Dekking's law.** For a word w with all runs of length ≤ 2, w ∉ {ε,1,2}, let w′ be the word of its run lengths, with the first letter deleted if it is 1 and the last letter deleted if it is 1; for w = cc put w′ = 2. A word is *smooth* if it can be reduced in this way to ε, 1 or 2. Dekking's law [De] is the shift-invariant probability μ with

μ[ε] = 1, μ[1] = μ[2] = ½, μ[w] = ⅓μ[w′] for other w with runs of length ≤ 2, and μ[w] = 0 if w has a longer run.  (2.1)

A proof that such a law exists is in [DL, Lemmas 2.1, 2.2]. So μ[w] > 0 exactly for smooth w. This is all we use about μ.

**Padded expansion.** Let P_q(u) be the letter q, then R_{q̄}(u), then one letter different from the last letter so far, where q̄ is the letter other than q. For example P₁(ε) = 12 and P₁(2) = 1221. Then

|P_q(u)| = |u| + #₂(u) + 2,  (2.2)

P₁(u) and P₂(u) are complementary, and P_q(u) determines q and u. Let T₀(a) = {a} and T_{k+1}(a) = {P_q(u) : u ∈ T_k(a), q = 1,2} for a ∈ {ε,1,2}. So T_k(a) has 2^k words.

**Lemma 2.1.** For a word v let t_v(a,b) = μ[avb], a,b ∈ {1,2}, be its table.
- (a) The table of P_q(u) is ⅓ times the table of u, up to a permutation of the rows and one of the columns.
- (b) The smooth words v whose table has two nonzero rows and two nonzero columns are, once each, the words of T_k(a), k ≥ 0, a ∈ {ε,1,2}.
- (c) The table of ε has the entries t(1,1) = t(2,2) = 1/6 and t(1,2) = t(2,1) = 1/3. The table of 1 has t(1,1) = 0 and the other three entries 1/6, and the table of 2 is its complement.

*Proof.* [DL, Lemma 2.3]; we repeat it. (a) In a·P_q(u)·b the first run is qq if a = q, and it is kept as a 2; otherwise it is the single letter a, which is deleted, and q becomes an inner run of length 1. The right end is the same. So (aP_q(u)b)′ = αuβ, where α depends only on a and β only on b, bijectively. Use (2.1). (c) follows from (2.1): μ[11] = ⅓μ[2], μ[12] = ⅓μ[ε], μ[111] = 0, μ[112] = μ[211] = ⅓μ[2], μ[212] = ⅓μ[1]. (b) By (c) and (a) all words of the T_k(a) have the property. Let v ∉ {ε,1,2} have it. If v began with cc, then cv would have mass 0. So the first run of v is a single letter; so is the last, and there are at least two runs. Hence v = P_q(u) for unique q and u; the word u has the property by (a), and it is shorter. Repeat until ε, 1 or 2 is reached. ∎

**Lemma 2.2 (descendants are fair).** Let x be a block of consecutive letters in a word U. Expand U with phases c₁, c₂, …, and let B_s be the block of the letters that descend from x after s steps (B₀ = x). Then B_s = R_{e_s}(B_{s−1}), and for every s the map (c₁,…,c_s) ↦ (e₁,…,e_s) is a bijection of {1,2}^s. So if the c_i are fair, the e_i are fair. The same holds with padded expansions P_{c_i} instead of R_{c_i}.

*Proof.* The run that expands the first letter of B_{s−1} has letter c_s if this letter is at an odd place of its row, and the other letter if it is at an even place. The place is determined by U, x and c₁, …, c_{s−1}. For P_{c_s} the two cases are exchanged. So, given c₁, …, c_{s−1}, the map c_s ↦ e_s is a bijection. ∎

**The tile martingales.** For a letter z let L^z_s be the length of R_{e_s}⋯R_{e₁}(z) with fair e_i, so L^2_s has the law of L_s. Lengths satisfy |R_c(w)| = |w| + #₂(w). For s ≥ 1 the last word is one of two complementary words, with probability ½ each, given e₁, …, e_{s−1}; so the conditional mean of #₂ is half the length. As L^z_1 = z,

Λ^z_s = L^z_s/(z q^{s−1}), s ≥ 1, is a positive martingale with mean 1  (2.3)

for the filtration F_s generated by e₁, …, e_{s−1}. We write Λ_s = Λ²_s = L_s/(2q^{s−1}), as a function of the phases v₀, …, v_{s−2}. So (1.1) reads λ[v₀⋯v_{j−1}] = 2^{−j}Λ_{j+1}: **λ has density Λ_{j+1} with respect to β on the first j phases**, and the martingale property is the consistency of (1.1).

Let Λ_∞ = lim Λ_s, β-almost surely. By the standard theorem on such densities [Du, §4.3], λ(A) = ∫_A Λ_∞ dβ + λ(A ∩ {limsup Λ_s = ∞}) for Borel sets A, and β(limsup Λ_s = ∞) = 0. So λ ⊥ β if and only if Λ_∞ = 0 β-almost surely, and λ has density Λ_∞ with respect to β if and only if E Λ_∞ = 1, which holds if and only if (Λ_s) is uniformly integrable.

**Lemma 2.3 (dichotomy).** Either Λ_∞ = 0 β-almost surely and λ ⊥ β, or Λ_∞ > 0 β-almost surely, E Λ_∞ = 1 and λ ~ β.

*Proof.* (The dichotomy is also [DZ, Theorem 17(b)], with another proof.) All laws in this proof are fair.

*Zero or one.* Let ζ = β(Λ_∞ > 0) and n ≥ 2. The word U_{n−1} has at least two letters, so U_n has at least two runs and contains both letters. Follow the first 2 in U_n. Its descendants after s further steps number at most L_{n+s}, and by Lemma 2.2, given v₀, …, v_{n−1}, their numbers form a process with the law of (L_s)_s. So β(Λ_∞ > 0 | v₀,…,v_{n−1}) ≥ ζ. By Lévy's zero–one law the left side tends to the indicator of {Λ_∞ > 0}. So if ζ > 0, this indicator is positive almost surely, and ζ = 1.

*Mean one.* Let ζ = 1, c = E Λ_∞ and c₁ = E Λ^1_∞, where Λ^1_∞ = lim Λ^1_s. By Fatou's lemma both lie in [0,1], and c > 0. The word R_{e₁}(1) is the single letter e₁. By Lemma 2.2, if e₁ = 2, then Λ^1_∞ is 2/q = 4/3 times a variable with the law of Λ_∞, and if e₁ = 1, it is 1/q = 2/3 times a variable with the law of Λ^1_∞. So c₁ = ½·(4/3)c + ½·(2/3)c₁, which gives c₁ = c. Now fix n ≥ 1 and split U_{n+s} into the descendants of the letters x of U_n. This is a finite sum, and by Lemma 2.2, given v₀, …, v_{n−1}, each part, divided by x q^{s−1}, converges to a variable of mean c. The letters of U_n add up to L_{n+1}. Therefore

E[Λ_∞ | v₀,…,v_{n−1}] = (1/(2q^n))·Σ_x x·c = c·L_{n+1}/(2q^n) = c·Λ_{n+1}.

Let n → ∞. The left side tends to Λ_∞ almost surely, the right side to cΛ_∞. As Λ_∞ > 0, c = 1. So λ has the density Λ_∞ with respect to β, and since Λ_∞ > 0 almost surely, λ ~ β. ∎

**The padded chain.** Fix a root a and let u_j, Y_j, X_j be as in §1. Let G_j be generated by V₁, …, V_{j−1}.

**Lemma 2.4.** (a) (V₁,…,V_k) ↦ u_k is a bijection onto T_k(a), so Σ_{u∈T_k(a)} f(u) = 2^k E f(u_k). (b) Y_{j+1} = Y_j + #₂(u_j) + 2, so Y_j + 2 ≤ Y_{j+1} < 2Y_j, and Y_j is a function of V₁, …, V_{j−1}. (c) (X_j)_{j≥1} is a positive martingale for (G_j) with mean 1; for a = ε also from j = 0.

*Proof.* (a) P_q(u) determines q and u. (b) is (2.2), with #₂(u_j) ≤ |u_j| = Y_j − 4. (c) Given G_j, u_j is one of two complementary words with probability ½ each. So E[Y_{j+1} | G_j] = |u_j| + |u_j|/2 + 6 = qY_j. And Y₁ = |a| + #₂(a) + 6 is 6, 7, 8 for a = ε, 1, 2, which is m_a q; Y₀ = 4 = m_ε for a = ε. ∎

So X_j → X_∞ almost surely, X_∞ ≥ 0 and E X_∞ ≤ 1.

**Lemma 2.5 (padded words inside a tile).** Let a = ε. If λ ⊥ β, then X_∞ = 0 almost surely.

*Proof.* With the phases 2, 2, 1, 1 the letter 2 becomes 22, 2211, 112212, 121122122. Write the last word as A₀z₀B₀ with A₀ = 121, z₀ = ε, B₀ = 122122. Expand it with further fair phases. Suppose that after j steps the row is A_jz_jB_j with |A_j|, |B_j| ≥ 3 and z_j = P_{x_j}⋯P_{x₁}(ε). In the next row let x_{j+1} be the last letter of the image of A_j and y the first letter of the image of B_j. Letters alternate from run to run, so x_{j+1}·(image of z_j)·y = P_{x_{j+1}}(z_j) =: z_{j+1}. The parts that are left have lengths |A_j| + #₂(A_j) − 1 and |B_j| + #₂(B_j) − 1. These are at least |A_j| and |B_j|, because the row has no run longer than 2, so three consecutive letters contain a 2. Given the earlier phases, x_{j+1} is the new phase or the other letter, according to the parity of |A_j|. So x₁, x₂, … are independent and fair, and (z_j) is the padded chain with root ε. Moreover L_{4+j} ≥ |z_j| + 6 > Y_j, so on the event that the first four phases are 2, 2, 1, 1

Λ_{4+j} ≥ 4q^jX_j/(2q^{3+j}) = (16/27)·X_j,

with X_j built from x₁, …, x_j. If Λ_∞ = 0 almost surely, then X_∞ = 0 almost surely. (The embedding is the one in [DZ, Remark 10.2(b)] and [OA, §5, Step 2]; its use for the limit is new here.) ∎

**Remark 2.6 (two normalisations of the moment).** In [OA] the condition for the order of p(n) is that the sums M_k(−D) = Σ L_k(v)^{−D} over the 2^k strings v of k phases are bounded. In terms of tiles, 2^{D−1}M_k(−D) = E Λ_k^{−D}, with L_k divided by its mean 2q^{k−1}. The moment (1.3) is a different number: it uses the padded words, and Y_k = |u_k| + 4 divided by its mean 4q^k. It also occurs in [OA], in the proof of its Theorem 4. By [OA, (4) and (5)] the two are bounded together. But they are not equal: at k = 14 the computed values are 1.4083 for the tiles and 1.0055 for the padded words. The number M₀ = 1.0316 in Theorem 6 belongs to m only; comparing it with 1.4083 would be meaningless. The inequalities of [OA] give E X_k^{−D} ≤ 2^{2D+1}E Λ_k^{−D}, a factor of about 21.4. So a bound for the tile moment, however good, would not give m < M₀ in this way. After this remark the tile moment is not used again.

**Input from [OA].** p(n) = Θ(n^ρ) if and only if m < ∞; if m = ∞, then p(n)/n^ρ → ∞. ([OA, Theorem 4 and its proof], for the alphabet {1,2}; the chain called X_k there is the one used here.)

## 3. The entropy as a sum over padded words

**Proposition 3.1.** For every n ≥ 0,

H(n) = Σ_a γ_a Σ_{k≥0} 3^{−k} Σ_{u∈T_k(a)} min(n, |u|+1).  (3.1)

*Proof.* The law here is the site law. For a word v with table p_ij, row sums p_{i•}, column sums p_{•j} and total p = μ[v] > 0 let

I(v) = Σ_ij p_ij log(p_ij p/(p_{i•}p_{•j})) ≥ 0,

terms with p_ij = 0 being 0. This is p times the mutual information of the two letters next to v, given v. By shift invariance the row sums of all tables of n-words v are the masses of the (n+1)-words, and so are the column sums. Hence

H(n+2) − 2H(n+1) + H(n) = −Σ_{|v|=n} I(v).

If only one row or only one column of the table is nonzero, then I(v) = 0. By Lemma 2.1 the other words are those of the T_k(a), and I(v) = 3^{−k}I(a) for v ∈ T_k(a), since I is homogeneous of degree 1 and does not change under permutations of rows and columns. From the tables,

I(ε) = (1/3) log(2/3) + (2/3) log(4/3) = (5/3) log 2 − log 3 = γ_ε,
I(1) = I(2) = ½·[(2/3) log(3/2) + (1/3) log(3/4)] = ½ log 3 − (2/3) log 2 = γ₁.

Put ΔH(n) = H(n+1) − H(n). It is ≥ 0, because H(n) is the entropy of a part of the (n+1)-window, and it is nonincreasing. Let h ≥ 0 be its limit. Then

ΔH(n) = h + Σ_a γ_a Σ_k 3^{−k}·#{u ∈ T_k(a) : |u| ≥ n}.

For n = 0 the left side is H(1) = log 2, and the right side is h + 3(γ_ε + 2γ₁) = h + log 2. So h = 0. Now sum over 0, …, n−1 and use that |u| ≥ i holds for min(n,|u|+1) of these i. ∎

The formula for the second difference is known for every stationary process [CF].

## 4. Proof of Theorem 3

Fix n ≥ 6 and a root a.

**[Change of law: site → fair.]** In (3.1) a word of T_k(a) has the weight 3^{−k}, which comes from the site law, and there are 2^k such words. By Lemma 2.4(a), 3^{−k}Σ_{u∈T_k(a)} f(u) = q^{−k}E f(u_k). So H(n) = Σ_a γ_a C_a(n) with

C_a(n) = Σ_{k≥0} q^{−k} E min(n, Y_k − 3).

From here on the letters V_j are fair, and only one generation at a time came from μ; no statement about paths under μ is made.

**Stopping.** As Y₀, Y₁ ≤ 8 < n + 3 and Y_j increases by at least 2 in each step, 2 ≤ τ ≤ n. The event {τ > k} is decided by Y₁, …, Y_k, hence belongs to G_k. Now min(n, Y_k − 3) is Y_k − 3 for k < τ and n for k ≥ τ. With Σ_{k<τ} q^{−k} = 3(1 − q^{−τ}) and Σ_{k≥τ} q^{−k} = 3q^{−τ},

Σ_{k≥0} q^{−k} min(n, Y_k − 3) = Y₀ + m_a Σ_{1≤k<τ} X_k − 9 + 3(n+3)q^{−τ}.  (4.1)

**[Change of law: fair → length-weighted, stopped at τ.]** The time τ is bounded, so E X_τ = 1 and E[X_τ | G_k] = X_k on {τ > k}. Therefore

E Σ_{1≤k<τ} X_k = Σ_{k≥1} E[X_τ; τ > k] = E[X_τ(τ−1)] = E[X_τ τ] − 1.  (4.2)

E[X_τ τ] is the mean of τ under the law with density X_τ. Since log Y_τ = log m_a + τ log q + log X_τ,

E[X_τ τ] = (E[X_τ log Y_τ] − log m_a − K_a(n))/log q.

By Lemma 2.4(b), n + 3 ≤ Y_τ < 2(n+3). So E[X_τ log Y_τ] = log(n+3) + θ_a with 0 ≤ θ_a < log 2. Also q^{−τ} = m_aX_τ/Y_τ, so r_a = 3(n+3)E q^{−τ} satisfies 3m_a/2 < r_a ≤ 3m_a. Together

C_a(n) = (m_a/log q)·(log(n+3) − K_a(n)) + Y₀ − m_a − 9 − (m_a/log q)(log m_a − θ_a) + r_a.  (4.3)

Multiply by γ_a and add. Since m₁ + m₂ = 10,

Σ_a γ_a m_a = 4γ_ε + 10γ₁ = (20/3 − 20/3) log 2 + (5 − 4) log 3 = log 3,

so the coefficient of log(n+3) is log 3/log q = ρ. This is (1.2) with r(n) = Σ_a γ_a[Y₀ − m_a − 9 − (m_a/log q)(log m_a − θ_a) + r_a]. Here Y₀ = 4 for a = ε and 5 for a = 1, 2. The ranges of θ_a and r_a give −4.68 < r(n) < −1.14.

**Monotonicity.** φ is convex, so φ(X_j) is a submartingale. For n < n′ the bounded times τ satisfy τ(n) ≤ τ(n′), so K_a(n) ≤ K_a(n′) by optional stopping, and K_a(n) ≤ E φ(X_n) ≤ K_a(∞) because τ ≤ n. If j ≥ 1 and n + 3 > 5·2^j, then Y_i ≤ 5·2^i < n + 3 for all i ≤ j, so τ > j and K_a(n) ≥ E φ(X_j). Hence K_a(n) → K_a(∞). ∎

## 5. Proof of Theorems 1 and 2

**Proposition 5.1.** If λ is not equivalent to β, then K_ε(∞) = ∞ and m = ∞.

*Proof.* By Lemma 2.3, λ ⊥ β, and by Lemma 2.5, X_∞ = 0 almost surely for the root ε. If K_ε(∞) = sup_j E φ(X_j) were finite, then (X_j) would be uniformly integrable, because φ(x)/x → ∞ and φ ≥ −1/e, and then E X_∞ = 1. If m were finite, then E X_∞^{−D} ≤ m < ∞ by Fatou's lemma, so X_∞ > 0 almost surely. Both contradict X_∞ = 0. ∎

**Proposition 5.2.** If λ ~ β, then K_a(∞) < ∞ for a = ε, 1, 2.

*Proof.* All laws are fair except where Q appears.

*The fair tile.* Let z, e₁, e₂, … be independent fair letters, W₀ = 1 and W_n = |R_{e_n}⋯R_{e₁}(z)|/q^n. By (2.3), and since E z = q, W_n is a martingale with mean 1 for the filtration A_n generated by z, e₁, …, e_{n−1} (A₀ trivial). Moreover W_{n+1}/W_n ≤ 4/3, because an expansion at most doubles the length.

*Step 1: (W_n) is uniformly integrable.* By Lemma 2.3, (Λ_s) is uniformly integrable. Given z = 2, W_n has the law of (4/3)Λ_n. Given z = 1, let i be the number of leading 1s among e₁, …, e_{n−1}. If i = n − 1, then W_n = q^{−n} ≤ 1. If i < n − 1, the word after i + 1 steps is the single letter 2, so W_n = 2q^{−i−2}Λ_{n−i−1} ≤ Λ_{n−i−1}, with Λ built from the later letters, which are fair. So for K ≥ 1, E(W_n − K)₊ ≤ sup_s E((4/3)Λ_s − K)₊, and this tends to 0 as K → ∞. Fix K ≥ 1 with

sup_n E(W_n − K)₊ ≤ ¼, and put A = 4K, B = 4A/3.

*Step 2: a convex bound.* For i, j ≥ 0 and convex f ≥ 0, E[f(W_{i+j}/W_i) | A_i] ≤ E f(W_j). For i = 0 this is an equality. For i ≥ 1 let N = q^iW_i be the length of row i; it is A_i-measurable. W_{i+j}/W_i is the average over the N sites of row i of (number of descendants after j steps)/q^j. Given A_i, the row is one of two complementary words with probability ½ each, so the letter at each site is fair, and by Lemma 2.2 the later letters of its descendants are fair and independent of it. So each of the N terms has the law of W_j given A_i. Apply Jensen's inequality to the average.

*Step 3: stopping.* Fix n. Let T₀ = 0, and let T_{r+1} be the first i with T_r < i ≤ n and W_i ≥ A·W_{T_r}, or ∞ if there is none. **[Change of law: fair → length-weighted.]** Let Q have density W_n with respect to the fair law. Given A_i, the density of Q is W_n/W_i. So on {T_r = i}

Q(T_{r+1} ≤ n | A_i) = E[(W_n/W_i)·1{T_{r+1} ≤ n} | A_i] ≤ E[(W_n/W_i − K)₊ | A_i] + K·P(T_{r+1} ≤ n | A_i) ≤ ¼ + K/A = ½,

by Step 2 and by the maximal inequality for the positive martingale W_·/W_i. Hence Q(T_r ≤ n) ≤ 2^{−r}. At a finite time T_{r+1} we have W_{T_{r+1}} ≤ (4/3)W_{T_{r+1}−1} < B·W_{T_r}. So if T_r > n, r ≥ 1, then W_n < B^r. Therefore Q(W_n ≥ B^r) ≤ 2^{−r} for r ≥ 1, and

E φ(W_n) = E_Q log W_n ≤ log B·Σ_{r≥0} Q(W_n ≥ B^r) ≤ 2 log B for all n.  (5.1)

*Step 4: single letters.* We have φ(cx) = cφ(x) + xφ(c), and E Λ^z_n = 1. Splitting (5.1) at z gives, for n ≥ 1,

E φ(W_n) = ½ Σ_{z=1,2} [(z/q)·E φ(Λ^z_n) + φ(z/q)],

where ½(φ(2/3) + φ(4/3)) ≥ φ(1) = 0 and E φ(Λ^z_n) ≥ 0 by Jensen's inequality. So E φ(Λ^z_n) ≤ 6 log B for z = 1, 2 and n ≥ 1.

*Step 5: padded words.* Let k ≥ 1. A letter of u_k descends from a letter x of the root or from a pad: the first letter V_i or the last letter p_i of u_i, for some i ≤ k. So

Y_k = 4 + Σ_{x in a} |B_k(x)| + Σ_{i=1}^{k} (|B_{k−i}(V_i)| + |B_{k−i}(p_i)|),

where B_s denotes the descendants after s steps. If Y_k = Σ_i A_i with A_i ≥ 0 and E A_i > 0, then X_k = Y_k/E Y_k is the average of the A_i/E A_i with weights E A_i/E Y_k, so E φ(X_k) ≤ max_i E φ(A_i/E A_i) by convexity. For the constant 4 and for the pads with i = k (one letter) the value is 0. For a root letter x, |B_k(x)|/(x q^{k−1}) has the law of Λ^x_k by Lemma 2.2. For a pad with i < k, the letter V_i is fair, and so is p_i, since changing V_i alone replaces u_i by its complement; by Lemma 2.2 |B_{k−i}|/q^{k−i} has the law of W_{k−i}. By (5.1) and Step 4, E φ(X_k) ≤ 6 log B for all k ≥ 1. ∎

**Proof of Theorem 1.** If λ ~ β, all K_a(n) are bounded by Proposition 5.2, and Theorem 3 gives H(n) = ρ log n + O(1). If not, then λ ⊥ β by Lemma 2.3 and K_ε(n) → ∞ by Proposition 5.1 and Theorem 3. As γ_ε m_ε > 0 and the other two terms K_a(n) are ≥ 0, (1.2) gives ρ log n − H(n) → ∞ along all n. ∎

**Proof of Theorem 2.** If p(n) = Θ(n^ρ), then m < ∞ by the input from [OA], so λ ~ β by Proposition 5.1, and Theorem 1 applies. If ρ log n − H(n) is unbounded, then λ is not equivalent to β by Theorem 1, so m = ∞ and p(n)/n^ρ → ∞, again by [OA]. ∎

**What is known about the arrows.**

p(n) = Θ(n^ρ) ⟺ m < ∞ ⟹ λ ~ β ⟺ H(n) = ρ log n + O(1) ⟹ H(n)/log n → ρ.

We know no proof of the converse of either one-way arrow. The last arrow is about the first order only. By [DL, Theorem 6.1(c)] H(n)/log n converges to log 3/(log 3 − d) in any case, where d ≤ log 2 is the entropy per letter of λ. So λ ~ β implies d = log 2. Even d = log 2 would not decide between the two cases of Theorem 1.

## 6. The count: proof of Theorems 4, 5 and 6

In this section the root is ε, the letters V_j are fair, and x = n + 3.

**The formula for p(n).** For n ≥ 0,

p(n) = 1 + n + Σ_{k≥0} 2^k E(x − Y_k)₊.  (6.1)

*Proof.* The law is counting. Every smooth word extends to a smooth word on each side, since masses add. So p(n+2) − 2p(n+1) + p(n) is the sum over the smooth words v of length n of (nonzero entries) − (nonzero rows) − (nonzero columns) + 1 of the table of v. This is 0 if there is only one nonzero row or column. By Lemma 2.1 it is 4 − 2 − 2 + 1 = 1 on T_k(ε) and 3 − 2 − 2 + 1 = 0 on T_k(1) and T_k(2). With p(0) = 1 and p(1) = 2, two summations give p(n) = 1 + n + Σ_{u∈T(ε)} (n − 1 − |u|)₊, where T(ε) is the union of the T_k(ε), and n − 1 − |u| = x − (|u|+4). **[Change of law: counting → fair]** by Lemma 2.4(a). (This is [CH, Lemma 3.8 and Proposition 3.12] for {1,2}.) ∎

**Proof of Theorem 5.** By Lemma 2.4, E Y_k = 4q^k. By Jensen's inequality E(x − Y_k)₊ ≥ x − 4q^k. Use this in (6.1) for k ≤ h and drop the other terms, which are ≥ 0:

p(n) ≥ (x − 2) + Σ_{k=0}^{h} (2^kx − 4·3^k) = 2^{h+1}x − 2·3^{h+1}.

Write x = 4q^hy. As (4q^h)^ρ = 4^ρ3^h and 2^hq^h = 3^h, dividing by x^ρ gives

p(n)/x^ρ ≥ g(y) := 4^{−D}(2y^{−D} − (3/2)y^{−1−D}).

The derivative g′(y) has the sign of (3/2)ρ − 2Dy, so g is largest at y* = 3ρ/(4D) = 3 log 3/(4 log 2) = 1/s. There (3/2)/y* = 2D/ρ, so g(y*) = 4^{−D}s^D(2 − 2D/ρ) = 4^{−D}s^D·2/ρ = C₀. For each h take n = ⌊4q^hy*⌋ − 3. Then y → y* as h → ∞, so limsup p(n)/x^ρ ≥ C₀, and x^ρ/n^ρ → 1. ∎

**A lemma on X_∞.** *E X_∞^{−D} = m, with 0^{−D} = ∞.* By Fatou's lemma E X_∞^{−D} ≤ m. For the other direction, Fatou's lemma for conditional expectations gives

E[X_∞ | G_k] ≤ X_k.  (6.2)

As y^{−D} is decreasing and convex, X_k^{−D} ≤ (E[X_∞|G_k])^{−D} ≤ E[X_∞^{−D} | G_k]. Take expectations. ∎

**Proof of Theorem 4.** Let m < ∞. Then X_∞ > 0 almost surely and E X_∞^{−D} = m. Let h = ⌊log_q(x/4)⌋ and θ = log_q(x/4) − h, so x = 4q^{h+θ} and (x/4)^D = 2^{h+θ}. In (6.1) put k = h + j:

p(n)/x^ρ = (1+n)/x^ρ + 4^{−D} Σ_{j≥−h} 2^{j−θ} E(1 − q^{j−θ}X_{h+j})₊.  (6.3)

The first term tends to 0. We compare the sum with Φ(θ), uniformly in θ ∈ [0,1].

- *Terms j < −J.* They add up to at most 2^{−J} in (6.3) and in (1.4).
- *Fixed j.* |(1−cy)₊ − (1−cy′)₊| ≤ min(1, c|y−y′|), so the two terms with index j differ by at most 2^jE min(1, q^j|X_{h+j} − X_∞|), which tends to 0 as h → ∞.
- *Terms j ≥ J ≥ 0.* The function (1−cy)₊ is decreasing and convex. By (6.2) and Jensen's inequality, E(1−cX_k)₊ ≤ E(1 − cE[X_∞|G_k])₊ ≤ E(1−cX_∞)₊. So in both sums these terms add up to at most E Σ_{j≥J} 2^{j−θ}·1{q^{j−θ}X_∞ < 1}. For a given X_∞ the numbers 2^{j−θ} in the sum form a geometric series with ratio 2 whose largest term is 2^{j−θ} = (q^{j−θ})^D < X_∞^{−D}, and the sum is empty unless X_∞ < q^{1−J}. So the total is at most 2E[X_∞^{−D}; X_∞ < q^{1−J}]. This tends to 0 as J → ∞, because E X_∞^{−D} < ∞.

So p(n)/x^ρ − Φ(θ_n) → 0. Each term of (1.4) is continuous in θ, and the same bounds show that the series converges uniformly on [0,1]; shifting j gives Φ(θ+1) = Φ(θ). So Φ is continuous with period 1. It is positive, because E(1−q^{j−θ}X_∞)₊ → 1 as j → −∞.

*Limit points.* log_q((n+3)/4) tends to infinity with steps that tend to 0. So the θ_n come close to every point of the circle infinitely often, and the limit points of p(n)/x^ρ, which are those of p(n)/n^ρ, are the values of Φ.

*Mean.* With w = j − θ the sum over j and the integral over θ become one integral over w ∈ ℝ. Substitute q^w = y/X_∞, so 2^w = y^DX_∞^{−D} and dw = dy/(y log q):

∫₀¹ Φ dθ = 4^{−D} E ∫_ℝ 2^w(1 − q^wX_∞)₊ dw = 4^{−D} E X_∞^{−D}·(1/log q)∫₀¹ y^{D−1}(1−y) dy = 4^{−D}m/(D(D+1) log q),

and D log q = log 2, D + 1 = ρ. ∎

**Proof of Theorem 6.** Let m < M₀. Then m < ∞, so p(n) = Θ(n^ρ) and Theorem 4 applies. Since C₀/M₀ = (2/ρ)4^{−D}s^D/(2 log 2·s^D) = 4^{−D}/(ρ log 2), the mean of Φ is C₀m/M₀ < C₀. So min Φ ≤ C₀m/M₀, and max Φ ≥ C₀ by Theorem 5. By continuity Φ takes every value in between. ∎

**Remark 6.1 (Fourier coefficients).** The same substitution gives, for every integer l and with σ = D + 2πil/log q,

∫₀¹ Φ(θ)e^{−2πilθ} dθ = 4^{−D}E X_∞^{−σ}/(σ(σ+1) log q).

**[Change of law: fair → weighted by X_∞^{−D}/m.]** So, for m < ∞, p(n)/n^ρ converges if and only if the fractional part of log_q X_∞ is uniformly distributed under the law with density X_∞^{−D}/m with respect to the fair law. We know no argument that excludes this when only m < ∞ is assumed.

**Remark 6.2 (why M₀).** M₀ is the best threshold that can be obtained from the mean and the moment alone. Let X have the density Dx^{D−1}/c^D on [c,qc], with c = ρ/(2D) = 1/(qs). Its total mass is q^D − 1 = 1, its mean is (D/ρ)c(q^ρ − 1) = 2Dc/ρ = 1, and E X^{−D} = D log q·c^{−D} = log 2·(qs)^D = 2 log 2·s^D = M₀. Under the weight X^{−D} the fractional part of log_q X is uniform, so with this X in place of X_∞ the function (1.4) is the constant C₀. This X has no words behind it; nothing suggests that it is the law of X_∞.

## 7. Two sufficient conditions

The first condition is Weakley's and the second is Correia's. In both cases the exact order of p(n) is theirs, or follows from their work. The conclusions for λ and H(n) are new, as far as we found.

**Proposition 7.1.** Each of the following implies m < ∞, hence p(n) = Θ(n^ρ), λ ~ β and H(n) = ρ log n + O(1).
- (a) (Weakley's order.) For every k ≥ 0 the longest word of T_k(ε) is at most as long as the shortest word of T_{k+1}(ε). In this case m ≤ 2.
- (b) (Correia's condition.) There are C, η > 0 such that | #₂(w)/|w| − ½ | ≤ C(log|w|)^{−1/2−η} for all smooth words w of length ≥ 2.

*Proof.* (a) The longest word of T_k(ε) has |u| + 4 ≥ E Y_k = 4q^k. So Y_{k+1} ≥ 4q^k and X_{k+1} ≥ 1/q for every choice of the letters. Hence E X_{k+1}^{−D} ≤ q^D = 2.

(b) Let j ≥ 1 and Δ_j = |#₂(u_j) − |u_j|/2|. By Lemma 2.4 and complementarity, given G_j, Y_{j+1} = qY_j ± Δ_j with a fair sign. So X_{j+1} = X_j(1 ± δ_j) with δ_j = Δ_j/(qY_j), and δ_j ≤ 1/3 because Y_j ≤ Y_{j+1} ≤ 2Y_j for both signs. The function ½((1+δ)^{−D} + (1−δ)^{−D}) is even and smooth on [−1/3,1/3] and equals 1 at 0, so it is at most 1 + C₁δ² there. Hence

E X_{j+1}^{−D} ≤ (1 + C₁·max δ_j²)·E X_j^{−D},

with the maximum over the words of T_j(ε). The words u_j are smooth and have no run longer than 2, so #₂(u_j) ≥ (|u_j|−2)/3 and |u_{j+1}| ≥ (4/3)|u_j|. As |u₁| = 2, log|u_j| ≥ j log(4/3). So δ_j² ≤ (Δ_j/|u_j|)² ≤ C₂ j^{−1−2η}, which is summable, and the product of the factors converges. ∎

Neither condition is known to hold. (a) is Weakley's conjecture [CH, Conjecture 1.24]; the exact order of p(n) under (a) follows from [CH, Theorem 1.23], due to Weakley. The exact order of p(n) under (b) is Theorem 2 of Correia's preprint [Co]; it weakens the condition O((log|w|)^{−1−η}) of [CH, Theorem 1.35(iii)]. The proof of (b) is Correia's argument with the power −D in place of −2: the average there is over the same complementary pairs, with the same lower bound for the lengths. That proof bounds 2^{−k}Σ_{u∈T_k(ε)}(|u|+4)^{−2} by a constant times q^{−2k}, that is, sup_k E X_k^{−2} < ∞, and this already gives m < ∞ by the last sentence of this section. The condition is used only through the convergence of Σ_j max δ_j². Theorems 1 and 2 have no such hypothesis, but they do not decide anything about p(n): the condition m < ∞ restates the conjecture. A bound for a mean of a higher negative power would also be enough: since 2 > D, sup_k E X_k^{−2} < ∞ implies m < ∞ by Jensen's inequality.

## 8. Numbers

All values in this section are computed in floating point from exact word lengths, by `code/check.py`. They concern finite levels. They cannot decide between the cases of Theorem 1, and they bound m only from below: a slow divergence would not be visible.

**The entropy.** The fourth column is the defect term (1/log q)·Σ_a γ_a m_a K_a(n) in (1.2).

| n | H(n) | ρ log n − H(n) | defect term | r(n) |
|---|---|---|---|---|
| 6 | 2.890372 | 1.964421 | 0.001138 | −3.0619 |
| 10 | 3.886296 | 2.352585 | 0.002826 | −3.0606 |
| 30 | 6.401932 | 2.813651 | 0.003693 | −3.0682 |
| 60 | 8.165379 | 2.928294 | 0.003968 | −3.0565 |
| 120 | 9.973086 | 2.998677 | 0.004053 | −3.0615 |
| 250 | 11.920644 | 3.039817 | 0.004097 | −3.0680 |

The relative entropy of λ with respect to β on the first k − 1 phases, E φ(Λ_k), is 0.0566, 0.0630, 0.0641, 0.0642 for k = 2, 6, 10, 14.

**The moment m** (padded words, normalised as in (1.3)).

| k | min X_k | max X_k | E X_k^{−D} |
|---|---|---|---|
| 3 | 0.962963 | 1.037037 | 1.0031833 |
| 6 | 0.899863 | 1.075446 | 1.0048791 |
| 9 | 0.884418 | 1.086013 | 1.0053932 |
| 12 | 0.876711 | 1.098297 | 1.0054763 |
| 15 | 0.874070 | 1.102436 | 1.0054933 |

**The count.** For 766 ≤ n ≤ 1532 the ratio p(n)/(n+3)^ρ runs from 0.048556 (n = 1145) to 0.051352 (n = 1385). By Theorem 5 a limit would have to be at least 0.051352, so the low values would have to disappear. With X₁₅ in place of X_∞, formula (1.4) agrees with p(n)/(n+3)^ρ to within 10⁻⁵ at n = 300, 500, 1000, 1200 and 1500. The order in Proposition 7.1(a) holds for k < 15.

## 9. What is not proved

- **Which case holds.** We do not know whether λ ~ β, whether m < ∞, or whether λ ~ β implies m < ∞.
- **The hypothesis of Theorem 6.** No upper bound for m is proved. Oscillation of p(n)/n^ρ is therefore not proved, not even under the conjecture p(n) = Θ(n^ρ).
- **The remainder r(n)** is bounded, but we do not know whether it converges.
- **The Kolakoski sequence.** Nothing follows for the density of 2s in K, or for whether every smooth word occurs in K. The phases are free or random here, p(n) counts all smooth words, and μ is not known to describe K.

## 10. Credits and earlier work

"We did not find" refers to our own notes, a bibliography of the Kolakoski literature and short web searches. No database of mathematical reviews was searched. Weakley's paper [W] could not be opened; we know it through [CH].

- **The order of the count.** Dekking conjectured p(n) = Θ(n^ρ); see [CH, §1.2.4]. Cassaigne and Henry prove p(n) = Ω(n^ρ) and p(n) = O(n^{ρ+0.00023}) [CH, Theorem 1.31, Corollary 1.38]. A preprint of Correia, not peer reviewed, gives p(n) = O(n^b) with b − ρ < 0.00000002 [Co, Theorem 1]. Such bounds leave the exact order open: even the exponent ρ itself would allow p(n)/n^ρ → ∞ slowly.
- **Formula (6.1), the mean 4q^k and Theorem 5.** The tree of padded words, (6.1) and the mean length of a generation are in [CH, Lemma 3.8, Proposition 3.12, equation (6)], who extend work of Weakley [W]. Inequality (1.5) is in substance theirs: their proof of [CH, Theorem 1.31] uses the same lower bound for each generation and sums it. New here, as far as we found, are the constant C₀ and its use in Theorem 6. Weakley proved the order n^ρ for n in certain windows [CH, Theorem 1.23].
- **Negative powers of lengths.** Correia [Co, Lemma 3 and proof of Theorem 2] uses the mean of (length + 4)^{−2} over a generation, averaged over complementary pairs, to bound p(n) from above. Proposition 7.1(b) follows that proof. The criterion with the critical power −D is from our note [OA].
- **The law λ.** It is the length measure of [DZ, Theorems 16, 17], where the dichotomy λ ~ β or λ ⊥ β is proved. That bounded relative entropy is the same as λ ~ β, the content of Lemma 2.3 and Proposition 5.2, was known to us before in another form but has not been published. Proposition 5.2 is an argument of reverse Hölder type. Such arguments are classical for martingale weights (Doléans-Dade and Meyer; Izumisawa and Kazamaki [IK]); there the hypothesis is a uniform conditional bound, which Step 2 supplies here.
- **Entropy.** Crutchfield and Feldman [CF, Proposition 2] write the second difference of block entropy as a conditional relative entropy; this is the mutual information used in Proposition 3.1. The first-order law H(n)/log n → log 3/(log 3 − d) is in our note [DL]. The change to a size-biased law at a stopping time is a standard device. We did not find formula (1.2), Theorem 1 or Theorem 2, and we did not find a block entropy of the form c log n + O(1) characterised by the equivalence of two laws.
- **Oscillation.** A count of exact order n^c without a limit of the ratio is a known phenomenon, for example for the arithmetical complexity of some Toeplitz words; see the remark in [CFP, §3]. Periodic profiles in log n are usual where lengths grow by a fixed factor. We did not find a statement on the limit of p(n)/n^ρ for smooth words.

## References

- [CF] J. P. Crutchfield, D. P. Feldman, *Regularities unseen, randomness observed: levels of entropy convergence*, Chaos 13 (2003); arXiv:cond-mat/0102181.
- [CFP] J. Cassaigne, A. E. Frid, F. V. Petrov, *On possible growth of Toeplitz languages*, arXiv:1003.1489v2.
- [CH] J. Cassaigne, R. Henry, *The complexity of smooth words over binary alphabets*, preprint, arXiv:2603.10733v6 (5 November 2026).
- [Co] T. Correia, *An upper factor-complexity exponent within 0.00000002 of log(3)/log(3/2) for smooth binary words*, preprint, not peer reviewed, 8 December 2026, doi:10.5281/zenodo.24974212.
- [De] F. M. Dekking, *What is the long range order in the Kolakoski sequence?*, in *The Mathematics of Long-Range Aperiodic Order*, NATO ASI Ser. C 489, Kluwer, 1997, 115–125.
- [Du] R. Durrett, *Probability: Theory and Examples*, 5th ed., Cambridge University Press, 2019.
- [IK] M. Izumisawa, N. Kazamaki, *Weighted norm inequalities for martingales*, Tôhoku Math. J. 29 (1977), 115–124. Seen only in a search extract.
- [W] W. D. Weakley, *On the number of C^∞-words of each length*, J. Combin. Theory Ser. A 51 (1989), 55–62. Not opened.
- Our public notes: [DL] `measures/dekking-law`, [DZ] `structure/dekking-zero-one`, [OA] `relatives/odd-alphabet-complexity`, version 2.
