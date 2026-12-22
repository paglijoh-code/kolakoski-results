# Matching two trees of bispecial words by a random element of the decoding group

**Author:** Johnny Paglino

**Abstract.** The bispecial smooth words over {1,2} form three binary trees, so the words of generation n in a tree are labelled by the binary strings of length n. The closure G of the run-length decoding group permutes these strings. Choose one element g of G at random, by Haar measure, and use it to pair the words of generation n of one tree with those of another. We count the pairs, weighted by powers of the two lengths. For almost every g the sum Σ_v |u_v|^s |u′_{gv}|^t has the same exponential growth rate as its mean, for all real s, t in an interval [0, t_*) with t_* ≥ 3.289. For s = t = 1 the normalised sum even converges to a positive random limit. The infinite histories along which both words grow at the typical rate form a set whose Hausdorff dimension is given by the codimension formula. **Size warning.** The effect of this is not visible. By known computer-assisted bounds the pressure F(t) = log 2 + t log(3/2) + (error at most 5.4·10⁻⁵·|t − 1|) is almost linear, and the dimension of the intersection lies in [1 − 1.01·10⁻⁹, 1]. So the theorems say that a random matching loses nothing beyond what the mean predicts; they do not exhibit a loss. Nothing follows for the Kolakoski sequence K itself: G is sampled by Haar measure, the discrete group has measure 0 in it, and no product of letter maps read along K is considered.

**Status.** The two parts of this note (Theorem A; Theorems B–D) were each checked by an independent reader, and the text of the whole note was then read blind by a further independent reader. All repairs are applied. `check.sh` tests finite statements; no proof rests on it.

**Disclosure.** This result was discovered with AI research tools, directed by the author. The proofs of the two parts were checked by independent AI referees.

**Conventions.** Logarithms are natural. #₂(w) is the number of 2s in the word w, |w| its length, ε the empty word. For a probability λ on infinite or long finite binary strings, λ[v] is the mass of the strings that begin with v.

---

## 1. Setting and results

**Words.** For a word w over {1,2} let E_c(w) be the word with runs of lengths w₁, w₂, … in alternating letters, the first run in the letter c. Let P_c(u) be the letter c, then E_{3−c}(u), then the letter opposite to the last one; P_c(ε) = c(3−c). For a ∈ {ε, 1, 2} and v ∈ {0,1}ⁿ define u^a_v by

u^a_∅ = a, u^a_{vi} = P_{1+i}(u^a_v) for i ∈ {0,1}.

We call v the *history* of the word; its first bit is the innermost pad. These words are exactly the bispecial smooth words, each listed once [DL, Lemma 2.3]. Put

h(u) = |u| + #₂(u) + 6, so that h(u) = |P_c(u)| + 4 for both c.

**The group.** The letter maps g₁, g₂ act on binary strings by g_c(it) = (1−i)·g_{1+i}^c(t). For instance g₁(0t) = 1g₁(t) and g₂(1t) = 0g₂(g₂(t)). They describe how the colours used in iterated decoding change when one letter is crossed [ZO, §10.0]. G is the closure of the group they generate, in the automorphisms of the binary tree. It acts here on the labels v, bit by bit from the innermost pad; this is a choice of matching, not an operation on the words themselves.

**Laws.** Each probability in this note is for one of the following laws, and changes of law are marked in the proofs.

| name | definition | used in |
|---|---|---|
| *Haar law* | g from Haar probability on G; its action g_n on {0,1}ⁿ is uniform on the finite image G_n. Pr, E and "almost every g" refer to it | all theorems |
| *coset law* | the Haar law conditioned on g_n. It is not the law of a uniform element that acts trivially on {0,1}ⁿ | §3 |
| *counting* | every history v ∈ {0,1}ⁿ counts once | N_n, Z_m, all sums |
| *history laws* | λ_a, ν̃, β_m, λ^a, η: auxiliary probabilities on histories, chosen before g | §§4–5 |
| *intersection law* | 𝒬(dg, dx) = Haar(dg)·Q_g(dx), defined in §3 | §§3, 4 |
| *tilted law* | Π_n, depends on g | §6 |

None of these is the law of a site, a cut, or an ancestor in K or in a smooth sequence.

**Two quantities.** For γ ∈ {0,1}^m let W_m(γ) be the m-fold expansion of the letter 2: W₀ = 2 and W_{m+1}(γi) = E_{1+i}(W_m(γ)). Let L_m(γ) = |W_m(γ)|; it does not depend on the last bit of γ. Put

Z_m(t) = Σ_{γ∈{0,1}^m} L_m(γ)^t, F(t) = lim_m m⁻¹ log Z_m(t) (t ≥ 0).

F is the *pressure*. By Lemmas 1 and 2 below it exists, is convex, and is the exponent of Σ_v h(u^a_v)^t for each a; F(0) = log 2 and F(1) = log 3. (For t ≥ 1 this is the pressure of [ZO, Theorem 24(a)], up to the term log 2 + t log(3/2).)

The second quantity is a number d. The formula ν̃[p] = L_{j+1}(p)/(2·3^j), |p| = j, defines a probability on infinite strings [ZO, (10.9)], and there is a constant d with

−j⁻¹ log ν̃[x₁…x_j] → d for ν̃-almost every x [ZO, Theorem 22(b)].  (1)

(There the statement is for a measure ν whose cylinders have mass 2ν̃[p], which does not change the rate.) So j⁻¹ log L_j(x₁…x_j) → γ₀ := log 3 − d. Trivially d ≤ log 2, and d ≥ log(9/5) by (4) below. Whether d = log 2 is open.

**Theorem A (weight one).** For Haar-almost every g the following holds for all a, b ∈ {ε, 1, 2}.
- (a) (2/9)ⁿ Σ_{|v|=n} |u^a_v|·|u^b_{gv}| → (4/9)·h(a)h(b)·R(g), where R = R_{ab} > 0, E R = 1 and E R^p < ∞ for every real p. The convergence also holds in L^p for 1 ≤ p < ∞.
- (b) Let N_n(g,ε) be the number of v ∈ {0,1}ⁿ for which |u^a_v| and |u^b_{gv}| both lie in [e^{n(γ₀−ε)}, e^{n(γ₀+ε)}]. Then lim_{ε↓0} liminf_n n⁻¹ log N_n = lim_{ε↓0} limsup_n n⁻¹ log N_n = 2d − log 2 > 0.
- (c) Give {0,1}^ℕ the metric 2^{−(length of the common prefix)}, and let E_a be the set of x with n⁻¹ log |u^a_{x₁…x_n}| → γ₀. Then dim_H E_a = d/log 2 and dim_H(E_a ∩ g⁻¹E_b) = (2d − log 2)/log 2.

For the other weights let F′₋, F′₊ be the one-sided derivatives and put

t_* = sup{t ≥ 1 : F(t) − tF′₊(t) > ½ log 2} ∈ (1, ∞].

**Theorem B (all weights below t_*).** For Haar-almost every g, all a, b ∈ {ε, 1, 2} and all real s, t ∈ [0, t_*),

lim_n n⁻¹ log Σ_{|v|=n} h(u^a_v)^s h(u^b_{gv})^t = F(s) + F(t) − log 2,  (2)

and t_* ≥ log 2/(2 log(10/9)) = 3.2894…. The same holds with |u| in place of h(u).

**Theorem C (pairs at a given rate).** Let t ∈ (0, t_*) be a point where F is differentiable, and α = F′(t). Let N_n^α(g,ε) be the number of v ∈ {0,1}ⁿ for which n⁻¹ log h(u^a_v) and n⁻¹ log h(u^b_{gv}) are both within ε of α. For almost every g, for all a, b and all such t, the limits of n⁻¹ log N_n^α, first liminf or limsup in n and then ε ↓ 0, are both 2(F(t) − tα) − log 2 > 0.

**Theorem D (beyond t_*).** Suppose t_* < ∞, and put 𝒢(t) = 2F(t) − log 2 and X_n(t) = n⁻¹ log Σ_{|v|=n} (h(u^a_v)h(u^b_{gv}))^t. For almost every g, all a, b and all t ≥ t_*,

𝒢(t_*) + (t − t_*)𝒢′₋(t_*) ≤ liminf X_n(t) ≤ limsup X_n(t) ≤ min{𝒢(t), t𝒢(t_*)/t_*}.

If F is differentiable at t_*, then X_n(t) → t𝒢(t_*)/t_* for all t ≥ t_* ("freezing"). For t > t_* this value is less than 𝒢(t) as soon as F(t) − tF′₋(t) < ½ log 2. Whether t_* is finite is open.

**How large is all this?** Two known bounds, both resting on machine computations, show that the content is small.
- 0 ≤ log 2 − d < 3.48·10⁻¹⁰ [ZO, Theorem 23]. So dim_H(E_a ∩ g⁻¹E_b) lies in [1 − 1.01·10⁻⁹, 1]. It is 1 exactly when d = log 2.
- Let λ₊ be the growth rate of max_γ L_m(γ). Then 3/2 ≤ λ₊ ≤ 1.50008 [ZO, Theorem 11(b) with Input (9.0)]. As F(0) = log 2, F(1) = log 3 and the slopes of F are at most log λ₊, convexity gives |F(t) − log 2 − t log(3/2)| ≤ |t − 1|·log(λ₊/(3/2)) ≤ 5.4·10⁻⁵·|t − 1| for t ≥ 0.
- For t ≥ 1 the same bounds give F(t) − tF′₊(t) ≥ log 2 − t log(2λ₊/3), so t_* > 6400. If λ₊ = 3/2, which is open, then F is linear, t_* = ∞ and (2) reads log 2 + (s + t) log(3/2).

So Theorems A–C say that a random matching loses no more than the mean predicts. They do not show a visible loss, and the regime of Theorem D may be empty. Also at the lengths one can compute the choice of g hardly matters (§7).

**What is not said.** We do not claim the theorems for every g, and we do not describe the exceptional null set. They say nothing about a single given element of the discrete group ⟨g₁, g₂⟩, which is countable and so has Haar measure 0. In particular they say nothing about products of letter maps read along K, the density of K, or Dekking's conjecture.

## 2. Words and tiles

**Three facts.**
- **(I)** *In E_c(w) and in P_c(w), the letter of the run that expands w_i is, for fixed i, a bijective function of c.* It is c or 3 − c according to the parity of i.
- **(II)** *W_m(γ) and u^a_v contain no 111 and no 222.* They are single letters, empty, or alternating runs of lengths 1 and 2. So for such a word w

 (|w| − 2)/3 ≤ #₂(w) ≤ (2|w| + 2)/3.  (3)

- **(III)** *Mark a letter x at position i of a word w, and expand m times (always by E, or always by P) with bits δ₁, …, δ_m. The descendants of the marked letter form the block W^{(x)}_m(τ(δ)), where W^{(x)}_m is defined like W_m with start letter x, and τ is a bijection of {0,1}^m that preserves common prefixes.* Proof: let w be row 0. The block in row j + 1 is the expansion of the block in row j that begins with the letter of the run expanding its first letter. The position of that first letter in row j is fixed by w and δ₁, …, δ_{j−1}. So by (I) the (j+1)-st bit of τ(δ) is a bijective function of δ_{j+1} when the earlier bits are given.

As |E_c(w)| = |w| + #₂(w), L_m is nondecreasing along a string, and (3) gives L_{m+1} + 1 ≤ (5/3)(L_m + 1). Hence, in the worst case over γ,

L_m(γ) ≤ 2(5/3)^m.  (4)

So ν̃[p] ≤ (5/3)(5/9)^j for |p| = j, and d ≥ log(9/5). For m ≥ 2, W_m has at least two runs, so it contains a 2, and by (3)

#₂(W_m) ≥ max(1, (L_m − 2)/3) ≥ L_m/5 (m ≥ 2).  (5)

**Lemma 1.** Let t ≥ 0.
- (a) Σ_{γ∈{0,1}^m} |W^{(1)}_m(γ)|^t ≤ Z_m(t).
- (b) If t ≥ 1 and γ′ ∈ {0,1}^m, then Σ_{γ″∈{0,1}^l} L_{m+l}(γ′γ″)^t ≤ L_m(γ′)^t Z_l(t). So Z_{m+l} ≤ Z_mZ_l.
- (c) If 0 ≤ t ≤ 1 and m ≥ 1, then Z_{m+l} ≥ ½Z_mZ_l.
- (d) F(t) = lim m⁻¹ log Z_m(t) exists and is finite, and Z_m(t) ≥ e^{mF(t)} for t ≥ 1, m ≥ 0. F is convex on [0,∞), F(0) = log 2, F(1) = log 3, and 0 ≤ F(t+δ) − F(t) ≤ δ log(5/3) for δ ≥ 0.

*Proof.* (a) If all bits of γ are 0 the word stays 1. Otherwise let the first bit 1 be the j-th; row j is the single letter 2, and m − j expansions remain. So the sum is 1 + Σ_{j=1}^m Z_{m−j}. Since L_m is nondecreasing, Z_{m−j} ≤ 2^{−j}Z_m, and 1 = Z₀ ≤ 2^{−m}Z_m. The total is at most Z_m(2^{−m} + Σ_{j=1}^m 2^{−j}) = Z_m.
(b) Let N = L_m(γ′). L_{m+l} is the sum of the lengths of the N blocks of descendants, and (Σa_i)^t ≤ N^{t−1}Σa_i^t. By (III) and (a) the sum of each a_i^t over γ″ is at most Z_l(t).
(c) Now (Σa_i)^t ≥ N^{t−1}Σa_i^t. Changing the last bit of γ′ complements W_m and keeps N. So over the two values of this bit each site has the letter 2 once, and the sum of a_i^t over this bit and γ″ is at least Z_l(t). Hence Z_{m+l} ≥ Σ N^t Z_l over the first m − 1 bits, which is ½Z_mZ_l.
(d) By (b) and (c) log Z_m is subadditive for t ≥ 1, and log(½Z_m) is superadditive for t ≤ 1; and 2^m ≤ Z_m(t) ≤ 2^{m+mt}. Fekete's lemma gives the limit, and for t ≥ 1 it is the infimum. Convexity is Hölder's inequality. Pairing the two values of the last bit gives Z_{m+1}(1) = 2Σ_γ(L_m + #₂(W_m)) = 3Z_m(1) for m ≥ 1. The slopes follow from 1 ≤ L_m and (4). ∎

**Lemma 2 (the trees).** Let a ∈ {ε, 1, 2}.
- (a) h(P₁(u)) + h(P₂(u)) = 3h(u) for every word u, and |u^a_v| + 4 ≥ 4(4/3)ⁿ for |v| = n.
- (b) There are a string p = p(a) ∈ {0,1}⁴ and, for each n, a prefix-preserving bijection θ of {0,1}ⁿ (consistent in n), such that h(u^a_v) + 2 ≤ L_{n+5}(pθ(v)·) for v ∈ {0,1}ⁿ. (The last bit is irrelevant.)
- (c) If k ≥ 1 and p ∈ {0,1}^k, there is a prefix-preserving bijection τ_p of {0,1}^m with h(u^a_{pw}) ≥ |u^a_{pw}| ≥ L_m(τ_p(w)) for w ∈ {0,1}^m.
- (d) S^a_n(t) := Σ_{|v|=n} h(u^a_v)^t satisfies n⁻¹ log S^a_n(t) → F(t) for every t ≥ 0.

*Proof.* (a) P₁(u), P₂(u) are complements of each other, of length h(u) − 4. So the sum is 2(h(u) − 4) + (h(u) − 4) + 12. By (3), |P_c(u)| + 4 = |u| + #₂(u) + 6 ≥ (4/3)(|u| + 4).
(b) The 4-fold expansion of 2 with colours 2, 2, 1, 1 is 121122122 = A·a·B with A = 121 and a = ε or a = 1; its complement (colours 2, 2, 1, 2) serves a = 2. Suppose a row is A·u·B with |A|, |B| ≥ 3 and u in the tree of a. In the next row let x be the last letter of the image of A and z the first letter of the image of B. Runs alternate, so x·(image of u)·z = P_x(u), also for u = ε. By (II) A and B each contain a 2, so their images are longer by at least 1 and the remaining buffers still have length ≥ 3. By (I) x is a bijective function of the new bit, given the earlier ones. This gives θ, and W_{n+4}(pθ(v)) = A·u^a_v·B. One more expansion has length at least |u| + 6 + #₂(u) + 2 = h(u) + 2.
(c) P_c(u) contains both letters. Mark the first 2 of u^a_p and use (III).
(d) S^a_n(t) ≤ Z_{n+5}(t) by (b), and S^a_n(t) ≥ 2Z_{n−1}(t) by (c) with k = 1. ∎

## 3. Signs of a Haar element, and two intersection lemmas

For |v| = j let s_v(g) = +1 if g(v0) = g(v)0, and s_v(g) = −1 otherwise.

**Lemma 3 (coset law).** Given g_j, the signs s_v, |v| = j, have mean 0. If j ≥ 2 and v, v′ do not have the same prefix of length j − 2, then s_v and s_{v′} are uncorrelated.

*Proof.* Let S_j ≤ G be the subgroup that acts trivially on {0,1}^j. Given g_j, the action g_{j+1} is that of g′z with g′ fixed and z uniform in S_j modulo S_{j+1}, and s_v(g′z) = s_v(g′)s_v(z). So the correlations for the coset law are those for z up to signs, and it is enough to treat z. We quote [RE, Lemma 2 and Theorem A]. For j = 0, 1 the pattern (s_v(z))_v is one common fair sign. For j = 2m + 2 it is constant on the *quartets* (the sets of four v with the same prefix of length 2m), and its values on the quartets are s_e = σ_xσ_y, where e = xy runs over the edges of the diamond graph D_m and the σ_x are independent fair signs on the vertices. For j = 2m + 3 the patterns on the two half-trees are independent, each with the law for 2m + 2. The graph D_m has no loops, so s_e has mean 0. It has no multiple edges: D₀ is one edge, and for m ≥ 1 D_m consists of four copies of D_{m−1}, any two of which share at most one vertex. So for two different edges some vertex lies on exactly one of them, and E s_es_{e′} = 0. ∎

Within a quartet the signs can be dependent, and for the coset law they can even differ. Higher correlations between quartets do not vanish in general. The next two lemmas use only what Lemma 3 gives:

**(O_B)** *for every j, given g_j, the s_v, |v| = j, are centred, and {0,1}^j splits into classes of at most B elements (the partition may depend on g_j) such that s_v, s_{v′} are uncorrelated for v, v′ in different classes.*

They hold for Haar measure on any closed group of automorphisms of the binary tree that has (O_B) with one B for all levels. G has it with B = 4, the full automorphism group with B = 1. By induction on j, (O_B) implies that g(v) is uniform on {0,1}^j for each fixed v ∈ {0,1}^j.

*One step.* Let λ, η be probabilities on strings, δλ(v) = λ[v0] − λ[v1], δη(w) = η[w0] − η[w1]. The two children of v contribute λ[v0]η[g(v0)] + λ[v1]η[g(v1)] = ½(λ[v]η[gv] + δλ(v)δη(gv)s_v). So for R_j := 2^j Σ_{|v|=j} λ[v]η[gv],

R_{j+1} − R_j = 2^j Σ_{|v|=j} δλ(v)δη(gv)s_v.  (6)

Given g_j the coefficients are fixed. So (R_j) is a martingale with R₀ = 1, and by the Cauchy–Schwarz inequality in each class

E[(R_{j+1} − R_j)² | g_j] ≤ B·4^j Σ_{|v|=j} δλ(v)²δη(gv)².  (7)

**Lemma 4 (finite laws).** Assume (O_B). Let λ, η be probabilities on {0,1}ⁿ, and M_j(λ) = max_{|v|=j} λ[v]. Then for 0 ≤ k ≤ n

E(R_n − R_k)² ≤ B Σ_{j=k}^{n−1} 2^j M_j(λ)M_j(η).

*Proof.* In (7) use |δλ(v)| ≤ λ[v], |δη(w)| ≤ η[w]. As gv is uniform for each v, E Σ_v λ[v]²η[gv]² = 2^{−j}(Σ_vλ[v]²)(Σ_wη[w]²) ≤ 2^{−j}M_j(λ)M_j(η). Martingale increments are orthogonal. ∎

**Lemma 5 (intersection principle).** Assume (O_B). Let λ, η be probabilities on {0,1}^ℕ with λ[vi]/λ[v] and η[vi]/η[v] in [1−b₀, b₀] for all v, i, where ½ ≤ b₀ < 2/3. Put r = b₀/(2(1−b₀)) < 1.
- (a) R_n converges almost surely and in every L^p, 1 ≤ p < ∞, to a limit R > 0 with E R = 1 and E R^p < ∞ for every real p, and E(R − R_n)² ≤ C rⁿ.
- (b) For almost every g the masses 2^mΣλ[x]η[gx], summed over the x of length m that begin with v, converge for every v as m → ∞. The limits define a measure Q_g on {0,1}^ℕ of total mass R(g).
- (c) If −n⁻¹ log λ[x₁…x_n] → d₁ for λ-almost every x, and −n⁻¹ log η[x₁…x_n] → d₂ for η-almost every x, then for almost every g, −n⁻¹ log Q_g[x₁…x_n] → d₁ + d₂ − log 2 for Q_g-almost every x.
- (d) If E, E′ are Borel sets with λ(E) = η(E′) = 1, then for almost every g, Q_g gives full mass to E ∩ g⁻¹E′.

*Proof.* (a) Write w_v = λ[v]η[gv]/Σ_{|x|=n}λ[x]η[gx], D_v = δλ(v)/λ[v], D′_w = δη(w)/η[w] and c = (2b₀−1)² < 1/9. By (6), R_{n+1} = R_n(1 + U_n) with U_n = Σ_{|v|=n} w_vD_vD′_{gv}s_v and |U_n| ≤ c. When the children of a pair (v, gv) are matched, the sum of the two products of child fractions has the form pq + (1−p)(1−q) with p, q ∈ [1−b₀, b₀]. This is bilinear, so its minimum is at a corner, and it is 2b₀(1−b₀). Hence the denominator of w_v is at least (2b₀(1−b₀))ⁿ, the numerator is at most b₀^{2n}, and max_v w_v ≤ rⁿ. By (O_B),

E(U_n | g_n) = 0, E(U_n² | g_n) ≤ Bc²Σ_v w_v² ≤ Bc²rⁿ.  (8)

For every real p there is C_p with (1+u)^p ≤ 1 + pu + C_pu² for |u| ≤ c. So E(R_{n+1}^p | g_n) ≤ R_n^p(1 + C_pBc²rⁿ), and sup_n E R_n^p < ∞ for every real p. This gives convergence almost surely and in L^p for 1 ≤ p < ∞, and E R = 1. Fatou's lemma for negative p gives E R^p < ∞, so R > 0 almost surely. Finally E(R − R_n)² = Σ_{j≥n}E(R_j²U_j²) ≤ C Σ_{j≥n}r^j.

(b) For |v| = n ≤ m the mass in question is, by the one-step formula, a nonnegative martingale in m, bounded by R_m. It converges almost surely and in L², simultaneously for the countably many v, and the limits are additive. So Q_g exists and E(Q_g[v] | g_n) = 2ⁿλ[v]η[gv]. Put T_v = Q_g[v]/(2ⁿλ[v]η[gv]), |v| = n. We claim that for each real p

E(T_v^p | g_n) ≤ C′_p, uniformly in v and n.  (9)

Repeat (a) below v, with λ and η divided by λ[v] and η[gv]. Given g_{n+j}, the signs at the descendants of v at depth n + j satisfy the same condition, with the classes restricted to these descendants, and the largest weight is at most r^j. So the constants in (8) depend on j only. Take conditional expectations given g_n, and use Fatou's lemma.

*Change of law.* Since E R = 1, 𝒬(dg, dx) = Haar(dg)·Q_g(dx) is a probability on pairs (g, x). Its marginal in g is R·Haar, which has the same null sets as the Haar law because 0 < R < ∞.

(c), (d) For |v| = |w| = n, 𝒬(x ∈ [v], gx ∈ [w]) = E[1{gv = w}Q_g[v]] = 2ⁿλ[v]η[w]Pr(gv = w) = λ[v]η[w], because 1{gv = w} is a function of g_n. So under 𝒬 the pair (x, gx) has the product law λ × η. This gives (d) for 𝒬-almost every (g, x), hence for almost every g by the equivalence of null sets. It also gives −n⁻¹ log λ[x₁…x_n] → d₁ and −n⁻¹ log η[(gx)₁…(gx)_n] → d₂ 𝒬-almost surely. By (9), with x|n = x₁…x_n and p = ±1,

E_𝒬[T_{x|n}^p] = E Σ_{|v|=n} 2ⁿλ[v]η[gv]T_v^{p+1} ≤ C′_{p+1}.

So 𝒬(T_{x|n} ∉ [n^{−2}, n²]) = O(n^{−2}), and by Borel–Cantelli log T_{x|n} = O(log n), 𝒬-almost surely. Take logarithms in Q_g[x|n] = 2ⁿλ[x|n]η[g(x|n)]T_{x|n}. ∎

The exceptional null set in (c) and (d) depends on the laws and sets. The lemma is not a statement about all sets E, E′ at once.

## 4. Proof of Theorem A

**The laws.** By Lemma 2(a), λ_a[v] = h(u^a_v)/(3^{|v|}h(a)) defines a probability λ_a on {0,1}^ℕ. (Here one passes from counting histories to weighting them by length.) If w = P_c(u), then h(w)/(3h(u)) = (|w| + #₂(w) + 6)/(3(|w| + 4)), and by (3) this lies in [4/9, 5/9]. So Lemma 5 applies to λ = λ_a, η = λ_b with b₀ = 5/9 and r = 5/8.

**The rate of λ_a is d.** Let p, θ be as in Lemma 2(b). Condition ν̃ on [p] and carry the remaining bits to histories by θ⁻¹. The resulting law m has m[v] = ν̃[pθ(v)]/ν̃[p] = L_{n+5}(pθ(v)·)/(3ⁿL₅(p·)) for |v| = n. By (1), and since θ preserves prefixes, −n⁻¹ log m[x₁…x_n] → d for m-almost every x. By Lemma 2(b), λ_a[v] ≤ (L₅(p·)/h(a))·m[v] for all v. So λ_a ≪ m, and the ratio λ_a[x₁…x_n]/m[x₁…x_n] converges m-almost surely to the density, which is finite and positive λ_a-almost surely. Hence λ_a has the pointwise rate d, that is, n⁻¹ log h(u^a_{x₁…x_n}) → log 3 − d = γ₀ for λ_a-almost every x. As |u| ≤ h(u) ≤ 8|u| for |u| ≥ 1, λ_a(E_a) = 1.

**(a)** For n ≥ 1 the words u^a_{v0}, u^a_{v1} both have length h(u^a_v) − 4, and g(v0), g(v1) are the children of g(v). So

Σ_{|v|=n}(|u^a_v| + 4)(|u^b_{gv}| + 4) = 2Σ_{|v|=n−1}h(u^a_v)h(u^b_{gv}) = 2h(a)h(b)(9/2)^{n−1}R_{n−1}.  (10)

By Lemma 2(a), dropping the 4s changes each factor by a relative amount of at most (3/4)ⁿ. Use Lemma 5(a).

**(b)** *Upper bound.* Each v counted in N_n contributes at least e^{2n(γ₀−ε)} to the sum in (a). So limsup n⁻¹ log N_n ≤ log(9/2) − 2γ₀ + 2ε = 2d − log 2 + 2ε. *Lower bound.* By Lemma 5(c), (d), for almost every g the following holds for Q_g-almost every x and all large n: v = x₁…x_n is counted in N_n(g,ε), and Q_g[v] ≤ e^{−n(2d−log 2−ε)}. So the v with both properties carry Q_g-mass at least R/2 for large n, and N_n ≥ (R/2)e^{n(2d−log 2−ε)}. Finally 2d − log 2 ≥ log(81/50) > 0.

**(c)** *Upper bounds.* E_a ∩ g⁻¹E_b is contained, for each ε, in the union over M of the sets where the bands of (b) hold for all n ≥ M. Each of these sets is covered by N_n(g,ε) cylinders of diameter at most 2^{−n} for every n ≥ M, so its dimension is at most (2d − log 2 + 2ε)/log 2. For E_a alone use Σ_{|v|=n}h(u^a_v) = 3ⁿh(a): at most 3ⁿh(a)e^{−n(γ₀−ε)} histories have |u^a_v| ≥ e^{n(γ₀−ε)}, which gives (d + ε)/log 2. *Lower bounds.* λ_a gives mass 1 to E_a and has pointwise rate d; Q_g gives mass R > 0 to E_a ∩ g⁻¹E_b and has pointwise rate 2d − log 2. Restrict the measure to a set of positive mass on which all cylinders of depth n ≥ n₀ have mass at most e^{−n(rate−ε)}, and apply the mass distribution principle. Let ε ↓ 0. ∎

*Remark (link with Theorem C).* By the rate of λ_a, at least e^{n(d−ε)} words of generation n have length e^{n(γ₀±ε)} for large n. So F(t) ≥ d + tγ₀ = F(1) + (t−1)γ₀ for all t ≥ 0, and γ₀ = F′(1) if F is differentiable at 1. Then Theorem C at t = 1 gives the exponent 2(log 3 − γ₀) − log 2 = 2d − log 2 of Theorem A(b).

## 5. Proof of Theorem B

**The bound for t_*, and the intercept.** For t ≥ 1 convexity gives F(t) ≥ F(0) + t(F(1) − F(0)) = log 2 + t log(3/2). With F′₊ ≤ log(5/3),

F(t) − tF′₊(t) ≥ log 2 − t log(10/9) > ½ log 2 for 1 ≤ t < log 2/(2 log(10/9)).

If 0 ≤ s < t, then F(s) ≥ F(t) − (t−s)F′₊(t) and F′₊(s) ≤ F′₊(t) (for s = 0 only the first is needed), so F(s) − sF′₊(s) ≥ F(t) − tF′₊(t). The *intercept* F(t) − tF′₊(t) is thus nonincreasing, and it exceeds ½ log 2 for every t ∈ [0, t_*).  (11)

**Good laws.** For a law β on {0,1}^m, β[γ] for |γ| = j ≤ m is the mass of the strings that begin with γ.

**Lemma 6.** Let t ∈ [0, t_*). For all sufficiently small ε > 0 there are κ > ½ log 2, a nondecreasing sequence σ_m ≥ 0 with σ_m = o(m), and probabilities β_m on {0,1}^m, m ≥ 0, with
- (B1) β_m[γ] ≤ L_m(γ)^t e^{−m(F(t)−ε)+σ_m} for |γ| = m;
- (B2) β_m[γ] ≤ e^{σ_m−jκ} for |γ| = j ≤ m.

*Proof for 0 ≤ t ≤ 1.* By Lemma 1(d), F(t) − t log(5/3) ≥ F(1) − log(5/3) = log(9/5) > ½ log 2. Take ε < log(9/5) − ½ log 2. Write F_l = l⁻¹ log Z_l(t) > 0, and fix a block length l ≥ 2 with F_l − (t log 5)/l ≥ F(t) − ε. Define a law on infinite bit strings block by block. Given the first il bits γ, let W = W_{il}(γ), let S be the set of its sites with letter 2, and give the next block δ ∈ {0,1}^l the probability

q(δ | γ) = |S|⁻¹ Σ_{y∈S} L_l(τ_y(δ))^t / Z_l(t),

where τ_y is the bijection of (III) for the marked site y. Each summand is a probability in δ because τ_y is a bijection, so q is one. The blocks of lengths L_l(τ_y(δ)) are disjoint parts of W_{(i+1)l}(γδ). As x ↦ x^t is concave, and |S| ≥ L_{il}/5 by (5) (for i = 0, |S| = L₀ = 1),

q(δ | γ) ≤ (L_{(i+1)l}(γδ)/|S|)^t/Z_l ≤ 5^t(L_{(i+1)l}(γδ)/L_{il}(γ))^t/Z_l.

The product over i telescopes: a string γ of Kl bits has probability at most 5^{tK}L_{Kl}(γ)^tZ_l^{−K}. Let β_m be the law of the first m bits. For |γ| = j and K = ⌊j/l⌋, since L is nondecreasing and Z_l^{−K} ≤ Z_l e^{−jF_l},

β_m[γ] ≤ 5^{tK}L_j(γ)^tZ_l^{−K} ≤ Z_l·L_j(γ)^t e^{−j(F_l−(t log 5)/l)} ≤ Z_l·L_j(γ)^t e^{−j(F(t)−ε)}.

For j = m this is (B1), with the constant σ_m = log(2Z_l). With L_j^t ≤ 2(5/3)^{jt} it is (B2) with κ = log(9/5) − ε.

(For t < 1 the law proportional to L_m^t is not used, because Lemma 1(b) fails there.)

*Proof for 1 ≤ t < t_*.* Let σ(m) = max_{0≤j≤m}(log Z_j(t) − jF(t)); it is nondecreasing, ≥ 0 and o(m). Let β⁰_m[γ] = L_m(γ)^t/Z_m(t), |γ| = m. For |γ| = j ≤ m, Lemma 1(b), (d) give

β⁰_m[γ] ≤ L_j(γ)^tZ_{m−j}(t)/Z_m(t) ≤ L_j(γ)^t e^{−jF(t)+σ(m)}.  (12)

By (11) choose x > F′₊(t) with κ := F(t) − tx > ½ log 2, then δ > 0 with F(t+δ) − F(t) < δx, and put 2ϑ = δx − F(t+δ) + F(t) > 0. As Z_j(t+δ) ≤ Ce^{j(F(t+δ)+ϑ)} for all j,

Σ_{|γ|=j, L_j(γ)≥e^{jx}} L_j(γ)^t ≤ e^{−δxj}Z_j(t+δ) ≤ Ce^{j(F(t)−ϑ)}, so β⁰_m(L_j ≥ e^{jx}) ≤ Ce^{σ(m)−ϑj}.

Put j₂ = ⌈(σ(m)+√m)/ϑ⌉ = o(m). The event H_m that L_j < e^{jx} for all j with j₂ ≤ j ≤ m has β⁰_m(H_m) ≥ 1 − C′e^{−√m} ≥ ½ for m ≥ m₀. For these m let β_m be β⁰_m conditioned on H_m. Then β_m[γ] ≤ 2L_m^t/Z_m ≤ 2L_m^te^{−mF(t)}, which is stronger than (B1). For j₂ ≤ j ≤ m a string γ with L_j(γ) ≥ e^{jx} has mass 0, and for the others (12) gives β_m[γ] ≤ 2e^{σ(m)+jtx−jF(t)} = 2e^{σ(m)−jκ}. For j < j₂ use β_m[γ] ≤ 1 ≤ e^{κj₂−κj}. So (B2) holds with σ_m = log 2 + σ(m) + κj₂. For the finitely many m < m₀ take β⁰_m and a large constant. Replace σ_m by max_{i≤m}σ_i. ∎

**Transport to the trees.** Let 1 ≤ k ≤ n, m = n − k. With τ_p as in Lemma 2(c), define a probability on {0,1}ⁿ by λ^a[pw] = 2^{−k}β_m[τ_p(w)], |p| = k, |w| = m. It is uniform on the first k bits. As τ_p preserves prefixes, Lemma 6 gives

λ^a[v] ≤ 2^{−k}h(u^a_v)^t e^{−m(F(t)−ε)+σ_m} (|v| = n),  (13)
λ^a[v] = 2^{−j} (|v| = j ≤ k), λ^a[v] ≤ 2^{−k}e^{σ_m−(j−k)κ} (k ≤ |v| = j ≤ n).  (14)

**Proof of (2).** *Upper bound.* As gv is uniform, E Σ_{|v|=n}h(u^a_v)^sh(u^b_{gv})^t = 2^{−n}S^a_n(s)S^b_n(t) = e^{n(F(s)+F(t)−log 2)+o(n)} for all s, t ≥ 0. By Markov's inequality and Borel–Cantelli, for each fixed (s,t) almost surely limsup n⁻¹ log Σ_v ≤ F(s) + F(t) − log 2.

*Lower bound for fixed a, b and s, t ∈ [0, t_*).* Take a small ε and the data of Lemma 6 for s (with κ, σ_m) and for t (with κ′, σ′_m). Put ω_n = max(σ_n, σ′_n) = o(n) and

k = k_n = ⌈(2ω_n + √n)/log 2⌉ = o(n), m = n − k.

Let λ be λ^a built from the laws for s, and η be λ^b built from the laws for t, with this k. By (14) λ and η are uniform on the first k bits. So **R_k = 1 for every g**. By Lemma 4 with B = 4 and (14), with ρ = κ + κ′ − log 2 > 0,

E(R_n − 1)² ≤ 4Σ_{j≥k}2^j·2^{−2k}e^{2ω_n−(j−k)(κ+κ′)} = (4/(1−e^{−ρ}))·2^{−k}e^{2ω_n} ≤ Ce^{−√n}.

So Σ_n Pr(R_n < ½) < ∞, and almost surely R_n ≥ ½ for all large n. (The laws λ, η change with n. For each n this is a separate finite martingale, and Borel–Cantelli needs no relation between them.) By (13), returning from the history laws to counting,

Σ_v h(u^a_v)^sh(u^b_{gv})^t ≥ 4^k e^{m(F(s)+F(t)−2ε)−2ω_n}·2^{−n}R_n.

As m/n → 1, liminf n⁻¹ log Σ_v ≥ F(s) + F(t) − log 2 − 2ε. Let ε ↓ 0 along a sequence.

*All s, t at once.* Outside one null set the limit holds for all rational s, t ∈ [0, t_*) and all a, b. The function n⁻¹ log Σ_v h(u^a_v)^sh(u^b_{gv})^t is convex in (s,t). Finite convex functions that converge to a finite limit on a dense subset of an open convex set converge everywhere on it. Apply this on (0, t_*)² and, in one variable, on the edges s = 0 and t = 0; F is continuous there. At (0,0) the sum is 2ⁿ. Finally |u| ≤ h(u) ≤ 8|u| for |u| ≥ 1. ∎

## 6. Proofs of Theorems C and D

*Theorem C.* Fix g outside the null set of Theorem B, and let X_n(s,t) = n⁻¹ log Σ_v h(u^a_v)^sh(u^b_{gv})^t. *Change of law:* let Π_n be the probability on {0,1}ⁿ with mass proportional to (h(u^a_v)h(u^b_{gv}))^t. For small δ > 0

Π_n(n⁻¹ log h(u^a_v) ≥ α + ε) ≤ exp(−n[δ(α+ε) − X_n(t+δ,t) + X_n(t,t)]),

and the bracket tends to δ(α+ε) − F(t+δ) + F(t), which is positive for small δ because F′(t) = α. The other tail (with t − δ) and the other word are treated in the same way. So the band has Π_n-mass tending to 1. On the band (h(u^a_v)h(u^b_{gv}))^t = e^{2ntα+θ} with |θ| ≤ 2ntε. Returning to counting, n⁻¹ log N_n^α differs from X_n(t,t) − 2tα by at most 2tε + o(1). The limit 2(F(t) − tα) − log 2 is positive by (11). No new null set enters, so all t are covered. ∎

*Theorem D.* X_n(t) is convex and tends to 𝒢(t) on [0, t_*). For q < r < t_* ≤ t, X_n(t) ≥ X_n(r) + (t−r)(X_n(r) − X_n(q))/(r−q). Let n → ∞, then q ↑ r, then r ↑ t_*; the left derivative of a convex function is left-continuous. This is the lower bound. The upper bound 𝒢(t) is the first moment bound of §5, for rational t and then for all t by convexity. At t = t_* the two agree, so X_n(t_*) → 𝒢(t_*). For t ≥ t_* and y_v ≥ 0, Σy_v^t ≤ (Σy_v^{t_*})^{t/t_*}, which gives t𝒢(t_*)/t_*.

Let F be differentiable at t_*. The intercept is > ½ log 2 on [1, t_*), and F′₊(t) → F′(t_*) as t ↑ t_*; it is ≤ ½ log 2 for t > t_*, and F′₊ is right-continuous. So F(t_*) − t_*F′(t_*) = ½ log 2, that is 𝒢(t_*) = t_*𝒢′(t_*), and the lower and upper bounds coincide.

Last claim: let t > t_* and F(t) − tF′₋(t) < ½ log 2, that is 𝒢(t) < t𝒢′₋(t). The function 𝒢(r)/r has right derivative (r𝒢′₊(r) − 𝒢(r))/r² ≥ 0 for r ≥ t_*, and it is strictly increasing just to the left of t. So 𝒢(t)/t > 𝒢(t_*)/t_*. ∎

## 7. Checks and controls

`check.sh` (Python 3 with NumPy, under a minute) tests, for small n: Lemmas 1 and 2; the block law and (12) in Lemma 6; Lemma 3 for every coset up to level 5; the identities E R_n = 1 and R_k = 1 and the bound of Lemma 4 over all elements of G₆; and (10).

The numbers agree with the size warning; they are floating-point values, not proved bounds. For λ_a, λ_b with a = b = ε, all 16384 elements of G₆ give R₆ in [0.998, 1.003], with standard deviation 0.0014 (exact list, uniform law). For 20 long random products of g₁, g₂, which are only approximately uniform, and all nine pairs of roots, n⁻¹ log(sum/mean) at n = 12 lies in [−0.0002, 0.0005] for s = t = 1 and in [−0.0017, 0.0043] for s = t = 3.2. This is a consistency check and no evidence for the limits.

**Where the group enters.** Only through (O_B). Two controls:
- *All automorphisms of the tree.* (O_B) holds with B = 1, and all four theorems hold with the same proofs.
- *Translations.* Let g be the translation v ↦ v + x of {0,1}^ℕ by a string x of independent fair bits. Given x₁, …, x_j, all 2^j signs of level j are one common sign, so B is not bounded, and the proofs fail at Lemma 4 and at (8). The conclusion fails too, for other weights: if λ = η is the product law with masses π, 1−π, then Σ_{|v|=n}λ[v]η[v+x] is a product of n factors, each π² + (1−π)² or 2π(1−π) with probability ½. For π ≠ ½ its almost sure rate is below the rate −log 2 of its mean; for π = 0.7 it is −0.7061 against −0.6931. The binary odometer also has only one sign per level.

**Where 1 and 2 enter.** Strict alternation of runs gives (I) and (III). The absence of 111 and 222 gives (3) and all constants. Nothing special to K is used: the words are bispecial smooth words, not factors of K.

## 8. What is not proved

- Whether d = log 2, whether t_* is finite, and whether F is differentiable. If F has a corner at t_*, Theorem D gives only bounds.
- Negative weights. For t < 0 a long word has a small weight, and (13) fails.
- For s = t ≠ 1, a positive limit of the sum divided by its mean. Theorem B gives the exponent only.
- Anything about a given element of ⟨g₁, g₂⟩. For the identity and a = b the sum in (2) with s = t has rate F(2t) ≥ 2F(t) − log 2, by convexity.
- Anything about K. These results give nothing towards Keane's question or Dekking's conjecture.

## 9. Credits

- **Trees and one-tree sums.** Bispecial smooth words by generation, and the mean length in a generation, are due to Weakley [W] (not read; known to us through [CH]) and Cassaigne and Henry [CH, equation (6)]. The comparison of tree and tile sums (Lemma 2(b)–(d)) is in [DL, proof of Theorem B, Step 1]; the pressure for t ≥ 1 is in [ZO, Theorem 24(a)].
- **Intersections with random images.** Donoven and Falconer [DF, Theorem 1] prove codimension formulae in Cantor space for the full isometry group: almost sure upper bounds, and a lower bound for the essential supremum of the dimension, by means of an intersection martingale. Shmerkin and Suomala [SS] develop a general theory of such martingales when separated cubes are conditionally independent, and remark (after Definition 3.1) that weaker independence suffices. What is added here is that pairwise orthogonality outside bounded classes is enough for the statements above, that the closure of the decoding group has it, and that the lower bound holds almost surely for these sets.
- **Weights t ≠ 1.** The second moment truncated at an entropy threshold, and a linear regime beyond it, are standard for random energy models and branching random walks; see the survey [Ki] and [AB]. Here the weights are not a cascade. The proof starts from uniform histories at a shallow depth k = o(n), which makes the martingale start at exactly 1.
- We did not find these statements for a Haar element of a proper closed subgroup of the automorphisms of the tree, nor for lengths of words. The search was short, and no database of mathematical reviews was used.

## References

- [AB] N. Attia, J. Barral, *Hausdorff and packing spectra, large deviations, and free energy for branching random walks in ℝ^d*, arXiv:1305.2034 (abstract and part of the introduction read).
- [CH] J. Cassaigne, R. Henry, *The complexity of smooth words over binary alphabets*, arXiv:2603.10733 (preprint).
- [DF] C. Donoven, K. Falconer, *Codimension formulae for the intersection of fractal subsets of Cantor spaces*, Proc. Amer. Math. Soc. 144 (2016), 651–663; arXiv:1409.8070.
- [DL] J. Paglino, *The size of windows under Dekking's law on smooth words*, kolakoski-results, `results/measures/dekking-law`.
- [Ki] N. Kistler, *Derrida's random energy models. From spin glasses to the extremes of correlated random fields*, arXiv:1412.0958 (read in part).
- [RE] J. Paglino, *Random elements of the run-length decoding group: flips, fixed leaves and the split of two fixed leaves*, kolakoski-results, `results/structure/decoding-group-random-elements`. Lemma 2, Theorem A.
- [SS] P. Shmerkin, V. Suomala, *Spatially independent martingales, intersections, and applications*, Mem. Amer. Math. Soc. 251 (2018), no. 1195; arXiv:1409.6707 (read in part).
- [W] W. D. Weakley, *On the number of C^∞-words of each length*, J. Combin. Theory Ser. A 51 (1989), 55–62.
- [ZO] J. Paglino, *A zero-one law for opposite-parity repeats, and Dekking's conjecture*, kolakoski-results, `results/structure/dekking-zero-one`. Theorems 11(b), 16(b), 22(b), 23, 24(a); (10.9), Input (9.0).
