# Fine structure of smooth words over two odd letters

**Author:** Johnny Paglino

**Abstract.** A sequence over two letters is smooth if its sequence of run lengths, the run lengths of that, and so on, are all sequences over the same two letters. Let both letters be odd, a < b. We prove three results about the smooth sequences over {a,b}. (1) A *branching past* is a left-infinite word that can be continued by both letters. The set R of branching pasts, with its natural ultrametric, is Ahlfors regular if and only if a > 1 or {a,b} = {1,3}. In the other cases, a = 1 and b ≥ 5, no exponent and no gauge function works, the lower density of Hausdorff measure is 0 almost everywhere, and the packing measure is infinite. (2) Over {1,3} the number N(n) of n-letter suffixes of branching pasts satisfies N(n)/n^d → κ with 0 < κ < ∞, where 1+d is the growth exponent of the number p(n) of smooth words found in our companion note; and p(n)/n^{1+d} converges to a positive constant. (3) Under the natural shift-invariant law on smooth sequences, a typical window of n letters has probability n^{−α+o(1)} with 1 < α < log(a+b)/log((a+b)/2), while under almost every ergodic component of this law it has probability n^{−1+o(1)}. Over {1,3} we prove 1.948 < α < 1.989.

**Status.** Proved, using results of the companion note [OC], which rests on one published inequality of Cassaigne and Henry (preprint). Each of the three parts was checked by an independent reader on an earlier write-up. Another reader then checked the present text line by line, including the passages listed at the end of Section 13, found no gap, and asked for small repairs, which are applied. That reader also supplied part (c) of the Corollary to Theorem 3; a further independent reader checked its proof line by line, found the result correct, and corrected one counting step, which is now repaired. The third remark of Section 12 also uses a theorem of a second preprint [CH2], whose proof we have not read. `check.sh` tests finite statements and computes the numerical values; no proof depends on it.

**Disclosure.** This result was discovered with AI research tools, directed by the author. The proofs were checked by independent AI referees.

**What this does not say.** Everything here is about all smooth sequences over two odd letters. Nothing follows for the alphabet {1,2}, for the Kolakoski sequence K, for its letter frequencies, or for the question whether every smooth word occurs in K.

---

## 1. Definitions and results

**Alphabet.** A = {a,b} with a < b both odd, except where we say otherwise. m = (a+b)/2 ≥ 2, δ = (b−a)/2 ≥ 1, D = log 2/log m. So a+b = 2m and 1+D = log(a+b)/log m. We write q̄ for the letter other than q. Logarithms are natural. X ≍ Y means that X/Y lies between two positive constants, which depend only on the alphabet unless we say more.

**Smooth sequences.** X is the set of all x ∈ A^ℤ whose successive run-length sequences x^{(0)} = x, x^{(1)}, x^{(2)}, … all exist and are sequences over A; the run through site 0 gets the index 0. S is the shift. X is shift-invariant. It is compact: runs have length at most b, so the run-length map is continuous where it is defined, and the condition passes to limits level by level. It is not empty: the points that can be differentiated k times form a nonempty compact set for each k.

**Branching pasts.** R is the set of left-infinite words u such that ua and ub are both pasts of points of X. For u ≠ v in R let |u∧v| be the length of their longest common suffix, and dist(u,v) = 1/(1+|u∧v|). This is an ultrametric, and R is compact, since X is. B(x,r) is the closed ball in R. N(n) is the number of different n-letter suffixes of elements of R. Two points have the same n-suffix exactly when their distance is at most 1/(n+1), so N(n) is also the least number of closed balls of radius 1/(n+1) that cover R.

**The exponent d.** Let d = d_A > 0 be the number of [OC, Theorem 2]: the number of smooth words of length n is n^{1+d+o(1)}. By [OC, Theorem 3], d > D for odd letters. H^d is Hausdorff measure of dimension d.

**Regularity.** R is *Ahlfors s-regular* if there are a Borel probability λ on R and constants 0 < c ≤ C with c r^s ≤ λ(B(x,r)) ≤ C r^s for all x ∈ R and 0 < r ≤ 1. R is *uniformly perfect* if there is c ∈ (0,1) such that B(x,r) ∖ B(x,cr) ≠ ∅ whenever r > 0 and R ⊄ B(x,r).

**Theorem 1 (which odd alphabets are regular).** *For odd a < b the following are equivalent.*
- *(i) a > 1 or (a,b) = (1,3).*
- *(ii) R is Ahlfors d-regular.*
- *(iii) c r^d ≤ H^d(B(x,r)) ≤ C r^d for all x ∈ R and 0 < r ≤ 1, with constants 0 < c ≤ C.*
- *(iv) R is Ahlfors s-regular for some s > 0.*
- *(v) There are a finite Borel measure τ on R, a function h > 0 on (0,1] and constants 0 < c ≤ C with c h(r) ≤ τ(B(x,r)) ≤ C h(r) for all x ∈ R and 0 < r ≤ 1.*
- *(vi) R is uniformly perfect.*

**Packing measure.** For E ⊆ R let P₀(E) be the limit, as η → 0, of the supremum of Σ r_i^d over all countable families of disjoint balls B(x_i,r_i) with x_i ∈ E and r_i ≤ η. The packing measure is P^d(E) = inf Σ_i P₀(E_i), over all countable covers of E by sets E_i ⊆ R.

**Theorem 2 (the irregular alphabets).** *Let a = 1 and b ≥ 5. Then:*
- *(a) For H^d-almost every x ∈ R, liminf_{r→0} H^d(B(x,r))/r^d = 0 and c ≤ limsup_{r→0} H^d(B(x,r))/r^d ≤ C, with 0 < c ≤ C depending only on b.*
- *(b) P^d(E) = ∞ for every E ⊆ R with H^d(E) > 0. So R is not σ-finite for P^d.*

*In contrast, 0 < P^d(R) < ∞ if a > 1 or (a,b) = (1,3). For all odd a < b, 0 < H^d(R) < ∞ and N(n) ≍ n^d.*

**Theorem 3 (a leading constant over {1,3}).** *Let A = {1,3}. The limit κ = lim_{n→∞} N(n)/n^d exists and 0 < κ < ∞. It is given by formula (11) in Section 7.*

*Numerical value (floating point, not certified):* d ≈ 1.02919, κ ≈ 0.68598.

**Corollary (to Theorem 3).** *Over {1,3}:*
- *(a) N(⌊xn⌋)/N(n) → x^d for every x > 0, and N(n+1) − N(n) = o(n^d).*
- *(b) If p(n) is the number of smooth words of length n, then κ/(1+d) ≤ liminf p(n)/n^{1+d} ≤ limsup p(n)/n^{1+d} ≤ 3κ/(1+d).*
- *(c) p(n)/n^{1+d} converges to a positive limit.*

Numerically the bounds in (b) are 0.338 and 1.014, and the limit in (c) is about 0.446.

**The site law.** Let c₀ be uniform on A, let Z₁, Z₂, … be independent and uniform on the a+b pairs (c,k) with c ∈ A and 0 ≤ k < c, and let c₀ be independent of the Z_j. By Lemma 12 these data are almost surely the address of a point x of X, seen from site 0. The law μ of this point is shift-invariant. We call it the *site law*: site 0 is a typical site. Let μ = ∫ξ dπ(ξ) be its ergodic decomposition. The ergodic laws ξ are the *components*. If ξ is drawn from π and then x from ξ, then x has law μ.

**Theorem 4 (two exponents).** *Let a < b be odd.*
- *(a) There is a constant γ = γ_A with log m < γ ≤ log b such that, for μ-almost every x, the length L_h(x) of the h-tile of site 0 (Section 8) satisfies (1/h) log L_h(x) → γ.*
- *(b) (site law) For μ-almost every x, −log μ[x₀…x_{n−1}]/log n → α := log(a+b)/γ, and 1 < α < 1+D.*
- *(c) (one component) For π-almost every ξ and ξ-almost every x, −log ξ[x₀…x_{n−1}]/log n → 1.*

*(b) and (c) also hold for the windows x_{−n}…x_n.* So for a typical window log(ξ[x₀…x_{n−1}]/μ[x₀…x_{n−1}])/log n → α−1: knowing the component removes the share (α−1)/α of the information in the window.

**Theorem 5 (the constant over {1,3}).** *Let φ = (1+√5)/2, g(q) = ½((1+q)log(1+q) + (1−q)log(1−q)), q₋ = 1/(2(4−φ)²) and q₊ = 1/(2φ²). Then log 2 + g(q₋) ≤ γ_{1,3} ≤ log 2 + g(q₊). Hence 0.697035 < γ_{1,3} < 0.711498 and 1.94841 < α_{1,3} < 1.98885.*

*Numerical value (floating point, not certified):* γ_{1,3} ≈ 0.701254 and α_{1,3} ≈ 1.97688, so the share (α−1)/α is about 0.494.

**Three exponents.** Over odd letters 1 < α < 1+D < 1+d. The first is the exponent of a typical window under one component, the second under the site law, and 1+d is the exponent of the number of smooth words, a count without weights. Over {1,3} they are 1, about 1.977 and about 2.029, and 1+D = 2.

**Sampling laws.** Every probabilistic statement below is under one of these laws, and each change is pointed out.
- *Counting.* N(n), and the counts U_s(t) of Section 7: every object counts once.
- *The auxiliary measure λ* on R (Section 4). It is a limit of finite laws in which a word has the weight R^{−d}, where R is comparable to its length (Section 4). By Lemma 8 it is comparable to H^d.
- *The auxiliary Markov chain* of Section 7, with stationary law ν. It is a reweighting of a count.
- *The site law μ* and *the law ξ of one component*, as above.
- *The type law 𝐐* of Section 10: the law of the type of the tile that contains a μ-typical site. So a type is weighted by its length.

Nothing is stated about a sequence cut at a run boundary, about the ancestors of a site as a stationary process, or about letters chosen by fair coins. The letters a, b, m, δ, D, d, the sets X and R, the function N(n), the shift S and the names of the laws keep their meaning throughout. All other symbols are local to a part; in particular R(y) in Part I is a number, and S_w and S_l in Part II are sums of costs.

---

# Part I. Branching pasts

## 2. Records

For a word w and q ∈ A let P_q(w) be the word with run lengths a, w₁, …, w_{|w|}, a whose last run has letter q, as in [OC, Section 2]. So |P_q(w)| = 2a + (sum of the letters of w). For a word p = q₀q₁…q_{k−1} over A let

W(p) = P_{q₀}P_{q₁}⋯P_{q_{k−1}}(ε), W(ε) = ε.

The letter q₀ is applied last; it belongs to the outermost runs. For a left-infinite word u over A let F_q(u) be the left-infinite word whose last run is q^a and whose earlier runs have, from right to left, the lengths given by u read from right to left.

**Lemma 1 (one step).** *(i) F_q maps R into R. (ii) Every u ∈ R is F_q(u′) for exactly one pair (q,u′) with u′ ∈ R, and q is the last letter of u. (iii) If u′ ≠ v′ have the longest common suffix w, then F_q(u′) and F_q(v′) have the longest common suffix P_q(w).*

*Proof.* (i) Take y, y′ ∈ X with past u′ and next letters a and b. Expand both into runs, giving the run of this next letter the letter q. The results are in X, since their run lengths are points of X. Cut them a letters after the start of this run. Both pasts are F_q(u′). In the first point the run has ended there, so the next letter is q̄. In the second it goes on, as b > a, so the next letter is q.

(ii) Let q be the last letter of u and j the length of its last run, which is finite. In the continuation by q̄ this run is complete, so j ∈ {a,b}. In the continuation by q it is longer than j, so j < b. Hence j = a, and in the continuation by q this run has length b. Delete the last run and let u′ be the sequence of the lengths of the other runs. The run-length sequences of the two points are in X, have past u′ and next letters a and b. So u′ ∈ R and u = F_q(u′). Uniqueness is clear.

(iii) From the right, both words have the run q^a and then runs with the lengths w, in the same letters. The next runs have the same letter c and lengths a and b. After a common letters c one of them ends and the other goes on. So the common suffix is c^a, the runs with lengths w, and q^a. This is P_q(w). ∎

*R is not empty.* X has no periodic point. Suppose x ∈ X has least period p. If p = 1, x is one infinite run, which is impossible. Let p ≥ 2. A block of p letters that begins at the start of a run consists of r ≤ p complete runs, so x^{(1)} has period r. If r = p, all runs have length 1 and x^{(1)} is constant, which is impossible. So r < p, and x^{(1)} ∈ X has a smaller least period. Descent gives a contradiction. So X is infinite. If R were empty, then by compactness there would be an n such that n consecutive letters of a point of X always determine the next letter. Then the number of factors of length n+k would be bounded in k, and X would be finite. ∎

**Lemma 2 (records and balls).**
- *(a) Each u ∈ R has a unique record (q₀,q₁,…) ∈ A^ℕ with u = F_{q₀}(u₁), u₁ = F_{q₁}(u₂), …, all u_j ∈ R. The map u ↦ record is a bijection from R onto A^ℕ. If two records first differ at the index k, the longest common suffix of the two pasts is W(q₀…q_{k−1}).*
- *(b) |W(q₀…q_k)| ≥ |W(q₀…q_{k−1})| + 2a.*
- *(c) For a word p over A let [p] be the set of all u ∈ R whose record begins with p. Then diam [p] = 1/(|W(p)|+1). If p is not empty and p⁻ is p without its last letter, then for x ∈ [p]*

  B(x,r) = [p] exactly for 1/(|W(p)|+1) ≤ r < 1/(|W(p⁻)|+1).  (1)

- *(d) N(n) = 1 + #{p : |W(p)| < n} for n ≥ 0.*

*Proof.* (a) The record exists and is unique by Lemma 1(ii). If two records first differ at k, then u_k and v_k end in different letters, so their common suffix is ε. Apply Lemma 1(iii) k times. If two records are equal, then u_k and v_k agree at least in the last letter, and by the proof of Lemma 1(iii) agreement on j letters becomes agreement on at least 2a+j letters. So u and v agree on every finite suffix. *Onto:* let (q_j) be given, r ∈ R and u^{(k)} = F_{q₀}⋯F_{q_{k−1}}(r) ∈ R. Its record begins with q₀…q_{k−1}. The first k letters of a record depend on a finite suffix only. So a limit point of the u^{(k)} has the record (q_j).

(b) W(q₀…q_k) and W(q₀…q_{k−1}) come from P_{q_k}(ε) and ε by the same k maps P_q. If w is a proper suffix of w′, then P_q(w) is a proper suffix of P_q(w′), and the difference of the lengths does not decrease, since it becomes the sum of the additional letters. At the start it is 2a.

(c) Two points of [p] have records that agree on p, so their distance is at most 1/(|W(p)|+1) by (a) and (b), and points with different next letters have exactly this distance. A point of [p⁻] outside [p] has the distance 1/(|W(p⁻)|+1) from x, and points outside [p⁻] are farther away.

(d) By (a) two points have the same n-suffix if and only if their records first differ at a k with |W(q₀…q_{k−1})| ≥ n. So the classes are the sets [p], where p is a shortest word along its record with |W(p)| ≥ n. These p are the leaves of a finite binary tree, whose interior vertices are the p with |W(p)| < n, by (b). There is one more leaf than there are interior vertices. ∎

The words W(p) with |p| = k are the words of generation k of the tree T of bispecial words of Cassaigne and Henry [OC, Section 2]. So N(n) = 1 + G(n), where G(n) is the number of words of T of length less than n.

**Lengths in record order.** For p = q₀…q_{j−1} with j ≥ 2 put s_i = 1 if q_i ≠ q_{i+1} and s_i = 0 otherwise, and call y = s₁s₂…s_{j−2} the *sign word* of p. It does not contain s₀. Put Z(p) = |W(p)|+2. By the recursion of [OC, Section 7, (6)], Z(p) depends only on y, so we also write Z(y): it is the last term of

Z₀ = 2, Z₁ = 2(a+1), Z₂ = 2(a+1)+2am, Z_{i+1} = mZ_i − δ²Z_{i−2} − 2(δ−1) + 2δ²e_iZ_{i−2} (2 ≤ i ≤ j−1),  (2)

with e_i = s_{j−i}. Indeed, in [OC] the word is built from the inside with the letters v_i = q_{j−i}, and e_i = 1 if v_i ≠ v_{i−1}. So **e₂…e_{j−1} is y read backwards**: the sign s₁ is applied last, and a longer record adds a sign at the right end of y, where it is applied first.

## 3. What is used from the companion note

Everything in this section is proved in [OC, Section 7]. There sign words are read in the order in which they are applied. We translate to record order. For a sign word y = y₁…y_l let

M_y = B_{y₁}B_{y₂}⋯B_{y_l}, R(y) = the sum of the coordinates of M_y𝐚, Q(y) = the sum of the entries of M_y.

Here B₀, B₁ are nonnegative 4×4 matrices and 𝐚 is a vector:

B_e(x, y, z, h) = (ηx + rηy + rh + 2δ²ez, x, y, rh + 2δ²ez), 𝐚 = (Z₂, Z₁, Z₀, H₁).  (3)

The constants satisfy: if a = 1, then r = δ, η = 1 and H₁ = 0; if a > 1, then δ < r < m, 0 < η < 1 and H₁ > 0. Let **1** = (1,1,1,1), so Q(y) is the sum of the coordinates of M_y**1**. Inequalities between vectors are meant in each coordinate. In this part c and C are positive constants that depend only on the alphabet and may change from line to line, and Λ > 1 is a constant.

- (F1) Z(y) ≍ R(y), and R(y) ≥ cΛ^{|y|}. [OC, (8) and the growth bound before it]
- (F2) The first three coordinates of M_y𝐚 are at least cR(y). [OC, after (8)]
- (F3) cR(y)R(u) ≤ R(yu) ≤ Q(y)R(u) and Q(yu) ≤ Q(y)Q(u). [OC, (9)]
- (F4) U_l := Σ_{|y|=l} R(y)^{−d} satisfies U_l ≍ 1 for l ≥ 0. [OC, (10)]
- (F5) N(n) ≍ n^d for n ≥ 1. [OC, proof of Theorem 3, "Counting": G(n) ≍ n^d for large n]

(F4) is a sum over all sign words of a given length, so reading them backwards changes nothing. No statement about single cylinders is taken from [OC]; the order of reading matters for those.

If a = 1 and δ ≥ 2, the recursion behind (3) is [OC, (7)], with C₀ = 2:

Z_{j+1} = Z_j + δZ_{j−1} + 2 + H_j (j ≥ 1), H_j = δH_{j−1} + 2δ²e_jZ_{j−2} (j ≥ 2), H₁ = 0, Z₀ = 2, Z₁ = 4.  (4)

## 4. The dichotomy, and the auxiliary measure

**Lemma 3.** *If a > 1 or (a,b) = (1,3), then Q(y) ≤ C·R(y) for every sign word y. For {1,3} one can take C = 5/2.*

*Proof.* *a > 1.* All coordinates of 𝐚 are positive, so 𝐚 ≥ c**1** and R(y) ≥ cQ(y).

*{1,3}.* Here δ = r = η = 1, m = 2, 𝐚 = (8,4,2,0) and B_e(x,y,z,h) = (x+y+h+2ez, x, y, h+2ez). Let f = (0,0,0,1) and let F₁ = F₂ = 1, F₃ = 2, … be the Fibonacci numbers. By induction

B₀^i𝐚 = (4F_{i+3}, 4F_{i+2}, t_i, 0) with t₀ = 2 and t_i = 4F_{i+1} for i ≥ 1, and B₀^if = (x_i, x_{i−1}, x_{i−2}, 1) with x_i = F_{i+2} − 1 for i ≥ 0 and x_{−1} = x_{−2} = 0,

because x_{i+1} = x_i + x_{i−1} + 1. So B₀^if ≤ B₀^i𝐚 + f. Moreover B₁f = (1,0,0,1), and the first and the fourth coordinate of B₁B₀^i𝐚 are at least 2t_i ≥ 4. So B₁f ≤ B₁B₀^i𝐚, and therefore B₁B₀^if ≤ 2B₁B₀^i𝐚. If y contains a 1, write y = z10^i and apply M_z ≥ 0: M_yf ≤ 2M_y𝐚. If y = 0^i, the sum of the coordinates of M_yf is at most R(y)+1 ≤ 2R(y). Finally (1,1,1,0) ≤ 𝐚/2. Together Q(y) ≤ (½+2)R(y). ∎

**Lemma 4.** *Let a = 1 and b ≥ 5. Then g_k := Z(0^k1)/Z(0^k) → ∞. More precisely g_k = k + 10/3 + o(1) for b = 5, and g_k ≥ c(δ/ρ)^k for b ≥ 7, where ρ = (1+√(1+4δ))/2 < δ.*

*Proof.* We use (4), with δ ≥ 2. *The word 0^k.* All H_j are 0. So T_j = Z_j + 2/δ satisfies T_{j+1} = T_j + δT_{j−1}, and T_j ≤ T*ρ^j with T* = max(T₀, T₁/ρ), since ρ² = ρ+δ. Hence Z(0^k) = Z_{k+2} ≤ T*ρ^{k+2}. *The word 0^k1.* The sign 1 is applied first: e₂ = 1, and the later signs are 0. So H₂ = 4δ², H_j = 4δ^j for j ≥ 2, and Z(0^k1) = Z_{k+3} ≥ H_{k+2} = 4δ^{k+2}.

*b ≥ 7.* As δ ≥ 3, δ² > 2δ, so δ² − δ − δ > 0 and ρ < δ. Hence g_k ≥ (4/T*)(δ/ρ)^{k+2}.

*b = 5.* Here δ = ρ = 2. For the word 0^k we get Z(0^k) = z_{k+2} with z_j = (8·2^j + (−1)^j)/3 − 1. Let Y_j be the difference between the sequence Z for the word 0^k1 and z_j. Then Y₁ = Y₂ = 0 and Y_{j+1} = Y_j + 2Y_{j−1} + 4·2^j for j ≥ 2, so Y_j = (4/3)j2^j − (20/9)2^j − (16/9)(−1)^j, and Z(0^k1) = z_{k+3} + Y_{k+3}. Division gives g_k = 2(1 + (k+3)/2 − 5/6) + o(1) = k + 10/3 + o(1). ∎

So Lemma 3 fails for a = 1, b ≥ 5: by (F1) and (F3), Z(0^k1) ≤ C·Q(0^k)R(1).

**The measure λ.** For l ≥ 0 choose a sign word y of length l with probability R(y)^{−d}/U_l, and independently two fair bits, for q₀ and s₀. Take y = s₁…s_l and continue the record in some fixed way. Let λ be a weak limit of these laws along a subsequence of l → ∞, as a probability on records, hence on R. Let λ̂(y) be the λ-probability that (s₁,s₂,…) begins with y. For p with |p| ≥ 2 and sign word y,

λ[p] = ¼λ̂(y), λ̂(y) = lim_l Σ_{|u|=l−|y|} R(yu)^{−d}/U_l,  (5)

with l in the subsequence, because cylinders are open and closed. By (F3) and (F4) all these limits are positive. For |p| = 0, 1 the masses are 1 and ½. The constants below are the same for every weak limit λ.

**Lemma 5.** *λ̂(y) ≤ C·R(y)^{−d} for every y. If Q(y) ≤ C′R(y), then λ̂(y) ≥ cR(y)^{−d}, with c depending only on C′ and the alphabet.*

*Proof.* cR(y)R(u) ≤ R(yu) ≤ Q(y)R(u) by (F3). Insert this in (5) and use (F4). ∎

**Lemma 6 (after a sign 1).** *For every sign word z: R(z1) ≍ Q(z), and λ̂(z1) ≍ Q(z)^{−d} ≍ R(z1)^{−d}. Also R(z1u) ≍ Q(z)R(u) for all z and u.*

*Proof.* By (F2) the first three coordinates of M_u𝐚 are at least cR(u). The coordinates of B₁(x,y,z′,h) are at least ηx, x, y and 2δ²z′, and η > 0. So B₁M_u𝐚 ≥ cR(u)**1**, and R(z1u) ≥ cR(u)Q(z). Conversely R(z1u) ≤ Q(z)Q(1)R(u). This is the last claim. For u = ε it is the first. Insert it in (5) and use (F4) for the second. ∎

## 5. Proof of Theorem 1

**Lemma 7.** *For a nonempty word p put J(p) = (|W(p)|+1)/(|W(p⁻)|+1). R is uniformly perfect if and only if J is bounded.*

*Proof.* Let p be nonempty, x ∈ [p] and r₁ = 1/(|W(p)|+1). By (1), B(x,r) = [p] ≠ R for r₁ ≤ r < J(p)r₁. If c is as in the definition of uniform perfectness, then cr < r₁ for all these r, since otherwise B(x,r) = B(x,cr). Let r → J(p)r₁: J(p) ≤ 1/c. Conversely let J ≤ J₀ and c < 1/J₀. If R ⊄ B(x,r), then B(x,r) = [p] for a nonempty p, and r < J₀r₁. So cr < r₁, and B(x,cr) ≠ [p]. ∎

Since |W(p)| ≥ |W(p⁻)|, J(p) ≥ Z(p)/Z(p⁻).

**(i) ⇒ (ii).** By Lemmas 3 and 5 and (F1), λ[p] ≍ Z(p)^{−d} for |p| ≥ 2. Let |p| ≥ 3 and let y = y⁻e be the sign word of p. By (F3) and Lemma 3, R(y) ≤ Q(y⁻)R(e) ≤ C·R(y⁻), so Z(p) ≤ C·Z(p⁻). Now let n ≥ 1 and B(x,1/(n+1)) = [p]. By (1), |W(p⁻)| < n ≤ |W(p)|. So Z(p⁻) ≤ n+1 < Z(p), and hence λ(B(x,1/(n+1))) ≍ (n+1)^{−d} if |p| ≥ 3. The finitely many p with |p| ≤ 2 have positive masses and concern finitely many n, so they only change the constants. Distances are reciprocals of integers, so B(x,r) = B(x,1/(n+1)) for 1/(n+1) ≤ r < 1/n. This gives (ii) for all r ∈ (0,1].

**(ii) ⇒ (iv) and (ii) ⇒ (v)** are clear.

**(iv) ⇒ (vi).** Let λ′ be the regular probability. For a nonempty p and x ∈ [p], (1) gives c r^s ≤ λ′[p] ≤ C r₁^s for all r < J(p)r₁. So J(p)^s ≤ C/c. Use Lemma 7.

**(vi) ⇒ (i).** Let a = 1 and b ≥ 5. If p has the sign word 0^k1, then p⁻ has the sign word 0^k, and J(p) ≥ g_k. By Lemma 4 J is not bounded, and by Lemma 7 R is not uniformly perfect.

**(v) ⇒ (ii).** The balls of radius 1/(n+1) divide R into N(n) sets, whose τ-masses lie between c·h(1/(n+1)) and C·h(1/(n+1)). So h(1/(n+1)) ≍ τ(R)/N(n) ≍ n^{−d} by (F5), for n ≥ 1, and τ(R) > 0. Every ball of radius r ∈ (0,1] is a ball of radius 1/(n+1) with 1/(n+1) ≤ r ≤ 2/(n+1). So τ/τ(R) is d-regular.

So (i), (ii), (iv), (v) and (vi) are equivalent. (iii) implies (v), since H^d(R) < ∞ by the upper bound at r = 1. That (i) implies (iii) follows from the proof of (i) ⇒ (ii) and the next lemma. ∎

**Lemma 8 (every odd a < b).** *cH^d(E) ≤ λ(E) ≤ CH^d(E) for every Borel set E ⊆ R. In particular 0 < H^d(R) < ∞.*

*Proof.* *Upper bound for λ.* If B(x,1/(n+1)) = [p], then Z(p) > n+1, and by Lemma 5 and (F1) its mass is at most C(n+1)^{−d} (adjust C for |p| ≤ 1). A set V of diameter 1/(n+1) lies in one such ball, so λ(V) ≤ C(diam V)^d. A point has mass 0, as R(y) → ∞. Sum over a cover of E.

*Lower bound for λ.* The set E₀ of points whose signs are 0 from some place on is countable, so H^d(E₀) = 0. Let θ, ε > 0 and let O ⊇ E be open with λ(O) ≤ λ(E)+ε. A point x ∈ E∖E₀ has infinitely many prefixes p of its record whose sign word ends in 1. For these, Lemma 6 and (F1) give λ[p] ≥ cZ(p)^{−d} ≥ c2^{−d}(diam [p])^d, as Z(p) ≤ 2(|W(p)|+1). Take the shortest such p with [p] ⊆ O and diam [p] ≤ θ. Cylinders are nested or disjoint, and each lies in only finitely many others. So the maximal ones among the chosen cylinders are disjoint and cover E∖E₀, and the sum of (diam [p])^d over them is at most C·λ(O) ≤ C(λ(E)+ε). Let θ → 0 and then ε → 0. ∎

**What decides.** For a = 1 the fourth coordinate of 𝐚 is 0, and the signs 0 keep it 0. A sign 1 that is older than the zeros makes it positive, and from then on it grows like δ^k. Without it the length grows like ρ^k. For {1,3}, δ = 1 < ρ, so this does no harm. For b ≥ 7, δ > ρ. At b = 5, δ = ρ = 2, and the factor is k.

**Proposition 9 (every odd a < b).** *R is doubling: there is M such that every ball of radius r is covered by at most M balls of radius r/2.*

*Proof.* Let r ≤ 1, B(x,r) = [p] and 1/(n+1) ≤ r < 1/n (or n = 0, r = 1). By (F1) and (F3), Z(pq) ≥ cΛ^iZ(p) for |p| ≥ 2 and every word q of length i. Choose i₀ with cΛ^{i₀} ≥ 4. Then |W(pq)|+2 ≥ 4(n+2) for |q| = i₀, so diam [pq] ≤ 1/(2n+2) ≤ r/2, and the 2^{i₀} sets [pq] are enough. For |p| ≤ 1 use words q of length i₀+2. For r > 1, B(x,r) = R is a finite union of balls of radius ½. ∎

*Remark (not used).* The uniformization theorem of David and Semmes says that a compact, doubling, uniformly disconnected and uniformly perfect space is quasisymmetrically equivalent to the middle-third Cantor set, and these properties are quasisymmetry invariants (quoted from [I]; compare [Ve]). R is ultrametric, so it is uniformly disconnected. With Proposition 9 and Theorem 1, R is quasisymmetrically equivalent to the Cantor set exactly when a > 1 or (a,b) = (1,3).

## 6. Proof of Theorem 2

First let a = 1 and b ≥ 5. By Lemma 8 we may replace H^d by λ in all statements, at the cost of constants. *This is the only change of law in this section.*

**Lemma 10.** *Let a = 1, b ≥ 5, k ≥ 1, and let z be a sign word.*
- *(a) Z(z10^k1) ≥ cg_kZ(z10^k).*
- *(b) If p has the sign word z10^k, then λ[p] ≤ C·g_k^{−d}(diam [p])^d.*
- *(c) For λ-almost every x and every k, the sign sequence of x contains infinitely many blocks 10^k1.*

*Proof.* (a) By Lemma 6 with u = 0^k1 and with u = 0^k, R(z10^k1) ≍ Q(z)R(0^k1) and R(z10^k) ≍ Q(z)R(0^k). Use (F1).

(b) λ has no atoms, so λ̂(z10^k) = Σ_{i≥k} λ̂(z10^i1). By Lemma 5 and Lemma 6 each term is at most C·Q(z)^{−d}R(0^i1)^{−d}. By (F3) and (F1), R(0^i1) ≥ cR(0^{i−k})R(0^k1) ≥ cΛ^{i−k}R(0^k1). So the sum is at most C·Q(z)^{−d}R(0^k1)^{−d}. By (a) and its proof this is at most C·g_k^{−d}Z(z10^k)^{−d}, and diam [p] ≥ 1/Z(p).

(c) Fix k. By Lemma 6, applied to z10^k1 and to z1,

λ̂(z10^k1) ≥ cQ(z10^k)^{−d} ≥ c(Q(z)Q(10^k))^{−d} ≥ c_kλ̂(z1), with c_k > 0 independent of z.

Outside the countable set E₀, which has λ-mass 0, the sign 1 occurs infinitely often. Let G_n be the event that exactly k zeros stand between the n-th and the (n+1)-st sign 1. Given the signs up to the n-th 1, G_n has conditional λ-probability at least c_k, and G_n is decided by the signs up to the (n+1)-st 1. So the probability that G_n fails for n₀ ≤ n ≤ n₁ is at most (1−c_k)^{n₁−n₀+1}. Hence almost surely infinitely many G_n occur. Intersect over k. ∎

**Proof of (a).** The bound limsup ≤ C is in the proof of Lemma 8. Outside E₀, x has infinitely many prefixes p whose sign word ends in 1. For r = 1/(|W(p)|+1), Lemma 6 gives λ(B(x,r)) = λ[p] ≥ cr^d. This is the lower bound for the limsup. For the liminf let x contain a block 10^k1, and let p be the prefix of its record whose sign word ends with this block. For r just below 1/(|W(p⁻)|+1), (1), Lemma 5 and Lemma 10(a) give λ(B(x,r)) = λ[p] ≤ C·Z(p)^{−d} ≤ C·g_k^{−d}Z(p⁻)^{−d}, while r^d ≥ cZ(p⁻)^{−d}. So λ(B(x,r))/r^d ≤ C·g_k^{−d} for some r. By Lemma 10(c), λ-almost every x contains such blocks for every k, arbitrarily far to the right in its sign sequence. So the quotient is at most C·g_k^{−d} for arbitrarily small r, for every k. As g_k → ∞, the liminf is 0.

**Proof of (b).** Let H^d(E) > 0. Then the outer measure λ*(E) is positive: a Borel set E′ ⊇ E with λ(E′) = λ*(E) has λ(E′) ≥ cH^d(E′) > 0. Let ε, η > 0. By Lemma 10(b), (c), λ-almost every x ∈ E has a prefix p of its record with diam [p] ≤ η and λ[p] ≤ ε(diam [p])^d. Take the shortest one. Two of the cylinders obtained in this way are equal or disjoint: if [p] ⊊ [p′], then p′ is a shorter admissible prefix for the point that gave p. There are countably many of them, and by (1) each is a ball with centre in E and radius diam [p]. They cover E up to a λ-null set. So the sum of (diam [p])^d over them is at least λ*(E)/ε. Let η → 0 and ε → 0: P₀(E) = ∞. If countably many sets E_i cover E, then λ*(E_i ∩ E) > 0 for some i, so P₀(E_i) ≥ P₀(E_i ∩ E) = ∞. Hence P^d(E) = ∞. If R were a countable union of sets E_i with P^d(E_i) < ∞, then H^d(E_i) = 0 for all i and H^d(R) = 0, which contradicts Lemma 8.

**The regular case.** Let (i) of Theorem 1 hold. For disjoint balls, Σr_i^d ≤ CΣλ(B(x_i,r_i)) ≤ C. So P^d(R) ≤ P₀(R) < ∞. Conversely, let sets E_i cover R. For small η the balls of radius η that meet E_i are disjoint, cover E_i, and have centres in E_i. So P₀(E_i) ≥ cλ*(E_i), and P^d(R) ≥ cλ(R) > 0. The last sentence of Theorem 2 is Lemma 8 and (F5). ∎

*Remark.* The same holds if packing measures are defined with diameters instead of radii. In all cases the Hausdorff, packing and box dimensions of R are d, because 0 < H^d(R) and N(n) ≍ n^d.

---

# Part II. A leading constant over {1,3}

## 7. Proof of Theorem 3

In this section A = {1,3}, m = 2, δ = 1. *Law:* everything is a count, until Step 3 introduces an auxiliary Markov chain. Step 9 returns to the count. From [OC] we use only the recursion (2), and for part (b) of the Corollary inequality (1) of [OC].

**Setting.** For {1,3} the recursion (2) has no constant term:

Z₀ = 2, Z₁ = 4, Z₂ = 8, Z_{j+1} = 2Z_j + (2e_j−1)Z_{j−2} for j ≥ 2.  (6)

Here signs are read in the order in which they are applied. Put E = [3/2, 22/9]², and for s = (r,r′) ∈ E and e ∈ {0,1}

g_e(s) = 2 + (2e−1)/(rr′), T_e(s) = (g_e(s), r), ψ_e(s) = log g_e(s).

For a sign word w = w₁…w_l let T_w = T_{w_l}∘⋯∘T_{w₁} and S_w(s) = Σ_{i=1}^{l} ψ_{w_i}(T_{w₁…w_{i−1}}s), S_ε = 0. With s₂ = (2,2) = (Z₂/Z₁, Z₁/Z₀) and e₂…e_{l+1} = w, (6) gives

Z_{l+2} = 8·exp S_w(s₂).  (7)

**Step 0: from N to sign words.** By Lemma 2(d), N(n) = 1 + #{p : |W(p)| < n}. The empty word has |W| = 0, and the two words p of length 1 have |W(p)| = 2. For k ≥ 2, each sign word of length k−2 belongs to four words p of length k. So for n ≥ 3

N(n) = 4 + 4U_{s₂}(log((n+2)/8)), where U_s(t) = #{w : S_w(s) < t}.  (8)

**Step 1: contraction.** For s ∈ E we have 1/(rr′) ≤ 4/9, so g_e(s) ∈ [14/9, 22/9] ⊂ [3/2, 22/9]. Hence T_e(E) ⊆ E, and

c₀ ≤ ψ_e ≤ log(22/9), with c₀ = log(14/9) > 0.  (9)

On E both partial derivatives of g_e are at most 8/27 in absolute value. For the metric ρ(s,s̃) = |r−r̃| + ½|r′−r̃′| we get

ρ(T_es, T_es̃) ≤ (8/27)(|r−r̃|+|r′−r̃′|) + ½|r−r̃| ≤ θρ(s,s̃), θ = max(8/27+1/2, 16/27) = 43/54.

Also |ψ_e(s)−ψ_e(s̃)| ≤ (9/14)(8/27)(|r−r̃|+|r′−r̃′|) ≤ (8/21)ρ(s,s̃). Summing along w, with K = (8/21)/(1−θ),

|S_w(s) − S_w(s̃)| ≤ Kρ(s,s̃) for every word w.  (10)

Note that S_{uv}(s) = S_u(s) + S_v(T_us).

**Step 2: the exponent.** For t ≥ 0 let u_l(t) = Σ_{|w|=l} e^{−tS_w(s₂)} and K₁ = exp(tK·diam E). By (10), K₁^{−1}u_iu_j ≤ u_{i+j} ≤ K₁u_iu_j. So P(t) = lim (1/l) log u_l(t) exists and K₁^{−1}e^{lP(t)} ≤ u_l(t) ≤ K₁e^{lP(t)} for l ≥ 1. By (9), P decreases with slopes between −log(22/9) and −c₀, and P(0) = log 2. So P has exactly one zero, and it is positive. By (7), Σ_{|p|=k}(|W(p)|+2)^{−t} = 4·8^{−t}u_{k−2}(t) for k ≥ 2, so this zero is the number d of [OC, Theorem 2] (there the sums are over the generations of T, which are the words W(p) with |p| = k, with |w|+c and c = 2 here). From now on t = d. Then u_l(d) ∈ [K₁^{−1},K₁], and by (10)

L^l1(s) = Σ_{|w|=l} e^{−dS_w(s)} ∈ [K₁^{−2},K₁²] for all s ∈ E, l ≥ 1, where Lf(s) = Σ_e e^{−dψ_e(s)}f(T_es).

**Step 3: an eigenfunction and an auxiliary chain.** By (10), L^l1(s) ≤ e^{dKρ(s,s̃)}L^l1(s̃). So the averages h_n = (1/n)Σ_{l<n}L^l1 are uniformly bounded and equicontinuous. Let h be a uniform limit along a subsequence. Since Lh_n − h_n = (L^n1−1)/n → 0, Lh = h, and h is continuous and lies between two positive constants. Put

p_e(s) = e^{−dψ_e(s)}h(T_es)/h(s).

These are positive continuous functions with p₀+p₁ = 1. The *auxiliary chain* moves from s to T_es with probability p_e(s). It produces the word w from s with probability e^{−dS_w(s)}h(T_ws)/h(s). It maps continuous functions to continuous functions and E is compact, so it has a stationary probability ν. Let γ′ = ∫Σ_e p_e(s)ψ_e(s) ν(ds) ∈ [c₀, log(22/9)]. We show that for every s ∈ E

lim_{t→∞} e^{−dt}U_s(t) = h(s)·c*, c* = (∫h^{−1}dν)/(d·γ′). Hence κ = 4·8^{−d}·h(2,2)·c*.  (11)

(κ is a limit, so it does not depend on the choice of h and ν. Their uniqueness is not needed.)

**Step 4: the renewal equation.** Splitting off the first sign, U_s(t) = 1[t>0] + Σ_e U_{T_es}(t−ψ_e(s)) for all real t. So v(t,s) = e^{−dt}U_s(t)/h(s) satisfies

v(t,s) = e^{−dt}1[t>0]/h(s) + Σ_e p_e(s)v(t−ψ_e(s), T_es).  (12)

*Change of law, from the count to the chain:* v(t,s) = E_s Σ_{l≥0} h(X_l)^{−1}e^{−d(t−S_l)}1[S_l<t], where X_l is the chain started at s and S_l the sum of the first l costs. The S_l increase by at least c₀, so at most 1+1/c₀ of them lie in any half-open interval of length 1. Hence 0 ≤ v ≤ B with a constant B.

**Step 5: smoothing.** Fix η > 0 and let V(t,s) = (1/η)∫₀^η v(t+x,s)dx. By (12)

V(t,s) = q(t,s) + Σ_e p_e(s)V(t−ψ_e(s), T_es), q(t,s) = (1/(ηh(s)))∫₀^η e^{−d(t+x)}1[t+x>0]dx.  (13)

Here q → 0 uniformly in s as t → ∞, q = V = 0 for t ≤ −η, and ∫q(t,s)dt = 1/(d·h(s)). V is bounded, and it is uniformly continuous on ℝ×E. In t this holds because |V(t,s)−V(t̃,s)| ≤ 2B|t−t̃|/η. In s: let ε = Kρ(s,s̃). By (10), U_s(t) ≤ U_{s̃}(t+ε), so with B′ = B·max h

h(s)V(t,s) ≤ e^{dε}(1/η)∫_ε^{η+ε} e^{−d(t+x)}U_{s̃}(t+x)dx ≤ e^{dε}(h(s̃)V(t,s̃) + B′ε/η),

and the same with s and s̃ exchanged. So hV, and hence V, is uniformly continuous in s, uniformly in t.

By the Arzelà–Ascoli theorem every sequence t_n → ∞ has a subsequence along which V(t_n+·,·) converges, uniformly on compact subsets of ℝ×E, to a bounded and uniformly continuous Φ with

Φ(x,s) = Σ_e p_e(s)Φ(x−ψ_e(s), T_es) for x ∈ ℝ, s ∈ E.  (14)

**Step 6: the costs do not lie in a lattice.** A fixed point of T₀ in E is (r,r) with r = 2−1/r², that is (r−1)(r²−r−1) = 0. So s⁰ = (φ,φ), φ = (1+√5)/2, is the only one. The fixed point of T₁ is s¹ = (ω,ω) with ω³ = 2ω²+1, ω ≈ 2.2056. Put α₀ = log φ = ψ₀(s⁰) and β = log ω = ψ₁(s¹).

*α₀/β is irrational.* Otherwise φ^i = ω^j with integers i, j ≥ 1. The cubic x³−2x²−1 has no rational root (its values at ±1 are −2 and −4). So ℚ(ω) has degree 3 and ℚ(ω)∩ℚ(φ) = ℚ, and φ^i would be rational. But φ^i = (Λ_i+F_i√5)/2 with the Lucas number Λ_i and the Fibonacci number F_i ≥ 1.

**Lemma 11.** *For every s ∈ E and ε > 0 there is a number x₀ such that for every x ≥ x₀ there is a word w with |S_w(s)−x| ≤ ε and ρ(T_ws,s⁰) ≤ ε.*

*Proof.* Take w = 1^i0^j. By Step 1, T₁^is → s¹ geometrically, so S_{1^i}(s) = iβ + c₁ + o(1) with a constant c₁ = c₁(s). In the same way S_{0^j}(y) = jα₀ + c₂(y) + O(θ^j), uniformly in y ∈ E, with c₂ continuous. So S_w(s) = iβ + jα₀ + c₁ + c₂(s¹) + o(1) as min(i,j) → ∞, and ρ(T_ws,s⁰) ≤ θ^j diam E. Choose I such that for i, j ≥ I both errors are at most ε/2. Since β/α₀ is irrational, there is a finite set of numbers i ≥ I for which the numbers iβ+c₁+c₂(s¹) are (ε/2)-dense modulo α₀. For large x one of these i and a suitable j ≥ I give |iβ+jα₀+c₁+c₂(s¹)−x| ≤ ε/2. ∎

**Step 7: every bounded, uniformly continuous Φ with (14) is constant.** *Invariance in x.* Let τ > 0, Ψ(x,s) = Φ(x+τ,s)−Φ(x,s), M = sup Ψ, and suppose that M > 0. Choose (x_n,s_n) with Ψ(x_n,s_n) → M. After passing to a subsequence, s_n → s* and Φ(x_n+·,·) → Φ*, uniformly on compact sets. Φ* is bounded, uniformly continuous and satisfies (14). So does Ψ* = Φ*(·+τ,·)−Φ*, and Ψ* ≤ M = Ψ*(0,s*). As p₀, p₁ > 0, (14) gives Ψ*(−ψ_e(s*),T_es*) = M for both e, and by induction Ψ*(−S_w(s*),T_ws*) = M for every word w. By uniform continuity and Lemma 11 for s*, there is x₀ with Ψ*(−x,s⁰) ≥ M/2 for all x ≥ x₀. Therefore

Φ*(−x₀,s⁰) − Φ*(−x₀−Jτ,s⁰) = Σ_{k=1}^{J} Ψ*(−x₀−kτ,s⁰) ≥ JM/2 for every J,

which contradicts the boundedness of Φ*. So Ψ ≤ 0. The same argument for −Φ gives Ψ = 0, and Φ(x,s) = Φ(s).

*Invariance in s.* Now Φ = Σ_e p_e·(Φ∘T_e) on E. If Φ is maximal at s, it is maximal at T₀^js for every j, hence at s⁰. The same holds for the minimum. So Φ is constant.

**Step 8: the constant is always c\*.** Integrate (13) against ν. By stationarity ∫V(t,s)ν(ds) = ∫Σ_e p_e(s)V(t,T_es)ν(ds), so for every t

0 = ∫q(t,s)ν(ds) + ∫Σ_e p_e(s)[V(t−ψ_e(s),T_es) − V(t,T_es)]ν(ds).

Integrate over (−∞,t]; everything vanishes below −η. This gives

∫Σ_e p_e(s)(∫_{t−ψ_e(s)}^{t} V(x,T_es)dx)ν(ds) = ∫_{−∞}^{t}∫q(x,s)ν(ds)dx.

As t → ∞ the right side tends to (1/d)∫h^{−1}dν. Along a sequence with V(t_n+·,·) → Φ, a constant, the left side tends to Φ·γ′, since the inner integrals run over bounded intervals. So Φ = c* for every sequence and every η, and V(t,s) → c* uniformly in s.

**Step 9: back to the count.** U_s is nondecreasing, so V(t,s) ≥ e^{−dη}v(t,s) and V(t−η,s) ≤ e^{dη}v(t,s). Let t → ∞ and then η → 0: v(t,s) → c*. This is the first part of (11). With s = s₂ and t = log((n+2)/8), (8) gives

N(n)/n^d = 4n^{−d} + 4·8^{−d}((n+2)/n)^d·h(s₂)·v(t,s₂) → 4·8^{−d}h(2,2)c* = κ. ∎

**Proof of the Corollary.** (a) N(⌊xn⌋)/N(n) → κx^d/κ, and (N(n+1)−N(n))/n^d → κ−κ = 0. (b) By [OC, (1)], which is [CH, Proposition 3.12], 1+n+Π(n) ≤ p(n) ≤ 1+n+3Π(n) with Π(n) = Σ_{1≤j<n}G(j), and G(j) = N(j)−1. By Theorem 3, Π(n)/n^{1+d} → κ/(1+d).

(c) By [CH, proof of Proposition 3.12, (5)], p(n) = 1+n+Π(n)+Π₁(n)+Π₂(n)−Π₃(n)−Π₄(n). Here Π_i(n) = Σ_{1≤j<n}G_i(j), and G_i(j) is the number of words of length less than j in the tree that is built like T from the root 1, 3, 11, 33 (i = 1, 2, 3, 4). *Recursion.* Let u be any word over {1,3}, N = |u|+2, ε(3) = 1, ε(1) = −1, v = P_{q′}(u) and w = P_q(v). Let S(v) be the alternating sum of the letters of v, read from the right and starting with +. Counting letters run by run, the sum of the letters of w is 2|w| + ε(q)(2·1[|v| odd] − S(v)). All N runs of v are odd, so S(v) = Σ_{0≤j<N}(−1)^j(letter of run j, from the right). This is Nε(q′) for even N and 2+Nε(q′) for odd N, and |v| ≡ N mod 2. So |P_r(w)|+2 = 2(|w|+2) − ε(q)ε(q′)(|u|+2) in both cases. Hence Z = |·|+2 satisfies Z_{j+1} = 2Z_j + (2e_j−1)Z_{j−2}, j ≥ 2, along every branch of the four trees. *Starts.* The triples (Z₀,Z₁,Z₂) are (3,5,9), (3,5,11) for the root 1, (3,7,13), (3,7,15) for 3, (4,6,12) for 11 and (4,10,20) for 33. Here e_j = 1 if the letters q_j and q_{j−1} of the maps P applied at steps j and j−1 are different, and e_j = 0 otherwise. Fix a vertex v of depth 1. Its two children have the same length, so (Z₀,Z₁,Z₂) depends only on v. A vertex of depth k ≥ 2 below v is given by q₂, …, q_k, and its length depends only on v and e₂, …, e_{k−1}. Each sign word of length k−2 comes from exactly two choices of q₂, …, q_k. So exactly 2U_s(log((n+2)/Z₂)) vertices below v have depth at least 2 and length less than n, with s = (Z₂/Z₁, Z₁/Z₀). Hence G_i(n) is the sum of these two numbers for the two vertices v of depth 1, plus at most 3. For the first three roots s ∈ E. For the root 33, s = (2, 5/2) is not in E, but T₀s = (9/5, 2) and T₁s = (11/5, 2) are; split off the first sign: U_s(t) = 1[t>0] + U_{(9/5,2)}(t−log(9/5)) + U_{(11/5,2)}(t−log(11/5)). So (11) gives G_i(n)/n^d → κ_i, where, with c* and h as in (11), κ₁ = 2c*(9^{−d}h(9/5,5/3) + 11^{−d}h(11/5,5/3)), κ₂ = 2c*(13^{−d}h(13/7,7/3) + 15^{−d}h(15/7,7/3)), κ₃ = 4c*·12^{−d}h(2,3/2) and κ₄ = 4c*(36^{−d}h(9/5,2) + 44^{−d}h(11/5,2)). As d > 0, Σ_{1≤j<n} j^d ~ n^{1+d}/(1+d) and 1+n = o(n^{1+d}), so p(n)/n^{1+d} → (κ+κ₁+κ₂−κ₃−κ₄)/(1+d). By (b) the limit is at least κ/(1+d) > 0. ∎

**Where {1,3} is used.** The constant term in (2) is −2(δ−1), and it vanishes only for δ = 1. The number 43/54 is computed for m = 2, δ = 1. The irrationality is that of log φ/log ω. We claim nothing for other odd alphabets.

**A control: {2,4}.** Over {2,4} all words W(p) with |p| = k have the same length [OC, end of Section 4], and |P_q(w)| = 4+3|w| for w ∈ T gives the length 2·3^k−2. So N(n) = 2^k for 2·3^{k−1}−2 < n ≤ 2·3^k−2, and N(n)/n^D, D = log 2/log 3, tends to 2^{−D} = 0.645… along n = 2·3^k−2 and to 2·2^{−D} = 1.291… along n = 2·3^k−1. There is no limit. Every step costs exactly log 3, so Lemma 11 fails. (Lemmas 1 and 2 do not use that the letters are odd.)

---

# Part III. Window masses under the site law and under one component

Lemmas 12, 13 and 15(i) and Lemmas 16, 17 and 18 hold for every two-letter alphabet, with the same proofs. Lemma 14 and what depends on it need letters of equal parity. Section 10 needs odd letters.

## 8. Tiles, addresses, types

**Tiles.** Let x ∈ X. The 0-tiles of x are the sites. A (j+1)-tile is the union of the j-tiles whose letters form one run of x^{(j)}; its letter is the length of this run. Q_h(s) is the h-tile that contains the site s, and L_h(x) = |Q_h(0)|. Q_h^{[i]} is the i-th h-tile to the right of Q_h(0), or to the left if i < 0. Let c_j = x^{(j)}₀, let k_j be the number of j-tiles of Q_{j+1}(0) to the left of Q_j(0), and Z_{j+1} = (c_{j+1},k_j). The *h-address* of x is (c₀;Z₁,…,Z_h). A_h(x) is the set of all y ∈ X with the same h-address as x.

**Type.** The type of x is T_h(x) = (c_h; l_{h−1},…,l₀), where l_j is the letter of the leftmost j-tile of Q_h(0). The type of any h-tile is defined in the same way. It determines the word on the tile and its length, which we write L_h(t) for t ∈ A^{h+1}: row h is the letter c_h, and row j starts with l_j, alternates its letters from run to run and has the letters of row j+1 as its run lengths.

**Lemma 12 (coding).**
- *(i) (c₀;Z₁,…,Z_h) ↔ (T_h,j_h), where j_h is the number of sites of Q_h(0) to the left of 0, is a bijection onto {(t,j) : t ∈ A^{h+1}, 0 ≤ j < L_h(t)}. So μ(T_h = t) = L_h(t)/(2(a+b)^h), and given T_h the offset j_h is uniform. In particular Σ_t L_h(t) = 2(a+b)^h, and μ(A_h(x)) = 1/(2(a+b)^h).*
- *(ii) E_μ[1/L_h] = m^{−h} and μ(Q_h(0) ⊉ [−n,n]) ≤ 2n·m^{−h}.*
- *(iii) Almost every address belongs to a point of X, and μ is S-invariant.*

*Proof.* (i) The type gives all rows of the tile. A site of the tile determines its ancestor in each row, hence all c_j and k_j. Conversely, build the rows from the top. If row j+1 and the marked position p_{j+1} in it are known, then the marked letter of row j is c_j, and it lies in the run number p_{j+1} (counted from 0) at the offset k_j. So l_j = c_j if p_{j+1} is even, and l_j is the other letter if p_{j+1} is odd. The two maps are inverse to each other, and all 2(a+b)^h addresses have the same mass.

(ii) Σ_t (1/L_h(t))·L_h(t)/(2(a+b)^h) = 2^{h+1}/(2(2m)^h) = m^{−h}. Given T_h, [−n,n] ⊄ Q_h(0) means j_h < n or j_h ≥ L_h−n, which has conditional probability at most 2n/L_h.

(iii) The pointed h-tile is a factor of the pointed (h+1)-tile. By (ii) the tiles exhaust ℤ almost surely. For the row of level j ≥ 1 the data are (c_j;Z_{j+1},Z_{j+2},…). *Their law is not that of (c₀;Z₁,Z₂,…):* c_j is a coordinate of Z_j, so it is the letter c with probability c/(a+b) and not ½. But c_j is still independent of Z_{j+1}, Z_{j+2}, …, so the law of these data has a bounded density with respect to that of (c₀;Z₁,…). So the tiles of level j also exhaust their row almost surely. Hence all rows are two-sided, each one is the run-length sequence of the row below it, and the point is in X and has the given address. For the invariance let f depend on the coordinates in [−r,r]. Given T_h, the averages of f∘S and of f over the L_h offsets have all but at most 2r+1 terms each in common. So |E f∘S − E f| ≤ 2(2r+1)‖f‖_∞ m^{−h} → 0. ∎

*Credit.* μ is the law of Sing [S, Theorem 3.1], who proves its invariance under shift, mirror and reversal for every two-letter alphabet. Both laws satisfy μ[w] = μ[w*]/(a+b) for words w with at least two runs, where w* is the derived word. For {1,2} this is Dekking's law. We use only the construction above.

**Lemma 13 (neighbours, site law).** *For i ≠ 0 and u, t > 0: μ(L_h ≤ u, |Q_h^{[i]}| > t) ≤ u/t.*

*Proof.* On this event let site 0 send the mass 1/|Q_h^{[i]}| to each site of Q_h^{[i]}. By invariance the probability of the event, which is the mean mass sent, is the mean mass received at site 0. This comes only from sites of Q_h^{[−i]}, a tile with at most u sites, and each of them sends less than 1/t. ∎

**Lemma 14 (at most four types).** *Let a ≡ b mod 2, x ∈ X and h ≥ 1. The h-tiles of x have at most four different types.*

*Proof.* Number the tiles of each level by i ∈ ℤ in their order. Let f_j(i) be the number of the leftmost j-tile in the h-tile number i, so f_h(i) = i. The letters of consecutive runs alternate, so the letter of the j-tiles in the (j+1)-tile number i′ depends only on the parity of i′. The leftmost j-tile of the h-tile number i lies in the (j+1)-tile number f_{j+1}(i). So its letter l_j is a function of the parity of f_{j+1}(i); the function depends on x and j. Let s_j(i′) be the number of the leftmost j-tile of the (j+1)-tile number i′. Then f_j = s_j∘f_{j+1}, and s_j(i′+1)−s_j(i′) is a letter of A.

*Odd letters:* s_j(i′) ≡ i′ + const mod 2, so f_j(i) ≡ i + const_j for every j. So every l_j depends only on the parity of i. *Even letters:* s_j is constant mod 2, so f_j is constant mod 2 for j ≤ h−1. So l_j is the same for all i if j ≤ h−2, and l_{h−1} depends on the parity of i.

In both cases (l_{h−1},…,l₀) takes at most two values in x, and c_h takes at most two. ∎

**Lemma 15 (address masses under an invariant law).** *Let ξ be an S-invariant probability on X. (i) ξ(A_h(x)) = ξ(T_h = T_h(x))/L_h(x) ≤ 1/L_h(x) for every x ∈ X. (ii) If a ≡ b mod 2 and ξ is ergodic, then for ξ-almost every x, ξ(A_h(x)) ≥ h^{−2}/L_h(x) for all large h.*

*Proof.* (i) The combinatorial part of Lemma 12(i) holds for every point of X. So A_h(x) = {T_h = t, j_h = j} for some t and j, and this set is S^j{T_h = t, j_h = 0}. So the L_h(t) offsets of one type have equal ξ-mass.

(ii) The set of the types of all h-tiles of x is a measurable S-invariant function of x. So it is ξ-almost surely constant, and by Lemma 14 it has at most four elements. Hence T_h takes at most four values ξ-almost surely, and ξ{x : ξ(T_h = T_h(x)) < h^{−2}} ≤ 4h^{−2}. Use the Borel–Cantelli lemma and (i). ∎

This is the main point of the proof of (c): four types and equal mass on offsets. No unique ergodicity, complexity bound or frequency estimate is used.

**Lemma 16 (growth rate, site law).** *(1/h) log L_h → γ μ-almost surely, where γ = lim (1/h)E_μ log L_h is a constant with log m ≤ γ ≤ log b.*

*Proof.* This is the argument of [DL, Theorem 6.1(a)] for {1,2}, with a+b labels. Let U_h = (c_h; l_{h−1},…,l₁). L_h depends only on U_h. By the proof of Lemma 12(i), the first i entries of U_h are a function u_i(Z_h,…,Z_{h−i+1}), and u_i is an initial piece of u_{i+1}. Given U_h the offset j_h is still uniform on [0,L_h), since the two values of l₀ give the same length. Site 0 lies in the child number k_{h−1} of Q_h(0), and this child has length L_{h−1}. So L_{h−1}/L_h is the conditional probability of the observed value of k_{h−1} given U_h.

Extend Z₁, Z₂, … to a two-sided independent sequence (Z_i), on a larger probability space. The Z_i with i ≤ 0 are auxiliary and are not functions of x. Let ϑ be the shift of this sequence, J the second component of Z₀, 𝓕_i the σ-field of u_i(Z₀,…,Z_{−i+1}), and Φ_i = −log P(J = j | 𝓕_i) at the observed j = J. Then log(L_i/L_{i−1}) = Φ_i∘ϑ^i, and L₀ = 1. The 𝓕_i increase, so Φ_i converges almost surely to a finite limit Φ_∞, by Lévy's theorem. For fixed j stop at the first i with P(J = j | 𝓕_i) < e^{−t}. This gives P(J = j, sup_iΦ_i > t) ≤ e^{−t}. So P(sup_iΦ_i > t) ≤ be^{−t}, and Φ* = sup_iΦ_i is integrable. Let D_M = sup_{i≥M}|Φ_i−Φ_∞| ≤ Φ*. Then E D_M → 0. By Birkhoff's theorem for ϑ, which is ergodic, applied to Φ_∞ and D_M, limsup_h |(1/h)Σ_{i≤h}Φ_i∘ϑ^i − EΦ_∞| ≤ E D_M for every M; finitely many terms do not matter. Let M → ∞. So (1/h) log L_h → γ = EΦ_∞ almost surely, and also in mean, because EΦ_i → EΦ_∞.

Clearly L_h ≤ b^h. There are 2^{h+1} types, of mean length m^h by Lemma 12(i). Jensen's inequality for y log y gives E_μ log L_h = 2^{−h−1}Σ_t (L_h(t)/m^h) log L_h(t) ≥ h log m. ∎

The only ergodic theorem used here is the one for the independent labels, not for S. That is why γ is the same constant for almost every component.

## 9. Windows and addresses. Proof of Theorem 4(b), (c)

**Lemma 17 (decoding).** *Put M = b+1. Let x ∈ X and p ≤ s ≤ q be such that at least M h-tiles of x lie strictly between Q_h(p) and Q_h(s), and at least M strictly between Q_h(s) and Q_h(q). If y ∈ X and y = x on [p,q], then S^sy ∈ A_h(S^sx).*

*Proof.* Any M consecutive letters of a row have a sum of at least M+1: this is clear if a ≥ 2, and if a = 1, then a run has at most b letters, so there is a letter b ≥ 2 among them.

*Claim, for 0 ≤ j ≤ h:* let I be a j-tile of x between Q_j(p) and Q_j(q) with at least M j-tiles strictly between it and each of these two. Then I is a j-tile of y with the same letter. For j = 0 this is the assumption. Suppose it holds for some j < h, and let I be as in the claim for j+1, with j-tiles I₁,…,I_c. Let I₀ and I_{c+1} be the neighbouring j-tiles. The M (j+1)-tiles to the right of I lie strictly between I and Q_{j+1}(q). They contain at least M+1 j-tiles, of which I_{c+1} is the first. So at least M j-tiles lie strictly between I_{c+1} and Q_j(q). The left side is symmetric. So I₀,…,I_{c+1} are j-tiles of y with the same letters as in x. The letter of I₁,…,I_c differs from that of I₀ and I_{c+1}. So I is a (j+1)-tile of y with letter c.

The hypothesis on s passes from h to every j ≤ h, because different h-tiles contain different j-tiles. So Q_j(s) is the same tile with the same letter in x and in y for all j ≤ h, and all j-tiles of Q_{j+1}(s) are common to both. This gives all c_j and k_j. ∎

**Lemma 18 (gaps, any invariant law).** *Let ξ be S-invariant, G measurable and 1 ≤ r ≤ N. Then ξ{x ∈ G : S^jx ∉ G for all r ≤ j ≤ N} ≤ 1/(⌊N/r⌋+1).*

*Proof.* Let E be this set. The sets S^{ir}E, 0 ≤ i ≤ ⌊N/r⌋, are disjoint: if S^{ir}u = S^{i′r}u′ with u, u′ ∈ E and i < i′, then S^{(i′−i)r}u′ = u ∈ G and r ≤ (i′−i)r ≤ N, which contradicts u′ ∈ E. They have equal mass. ∎

**Lemma 19 (windows and addresses, site law).** *Let 0 < 3ε < γ. For μ-almost every x there is n₀ such that for every n ≥ n₀ there are integers h, h′, s ≥ 0 with*
- *(i) h′ ≤ log n/(γ−2ε) + 2 and A_{h′}(x) ⊆ {y ∈ X : y = x on [−n,n]};*
- *(ii) h ≥ log n/(γ+3ε) − 3, S^s{y ∈ X : y = x on [0,n−1]} ⊆ A_h(S^sx), and L_h(S^sx) ≥ e^{(γ−ε)h}.*

*Proof.* (i) Let n_h = ⌊e^{(γ−2ε)h}⌋. The event L_h ≥ e^{(γ−ε)h} depends only on T_h, and given T_h the offset is uniform. So the probability that this event holds and Q_h(0) ⊉ [−n_h,n_h] is at most 2e^{−εh}. By Lemma 16 and the Borel–Cantelli lemma, almost surely Q_h(0) ⊇ [−n_h,n_h] for all large h. Take the least h′ with n_{h′} ≥ n. Points with the same h′-address have the same pointed h′-tile, so they agree on [−n,n].

(ii) Let t_h = ⌈e^{(γ+2ε)h}⌉, N_h = ⌊e^{(γ+3ε)h}⌋, M = b+1 and

G_h = {y ∈ X : L_h(y) ≥ e^{(γ−ε)h}, and Q_h^{[i]}(y) ⊆ [−t_h,t_h] for all |i| ≤ M+1}.

*Almost surely x ∈ G_h for all large h.* By Lemma 16, e^{(γ−ε)h} ≤ L_h ≤ e^{(γ+ε)h} for large h. By Lemma 13 the probability that L_h ≤ e^{(γ+ε)h} and one of the 2M+2 neighbours has more than t_h/(2M+3) sites is at most (2M+2)(2M+3)e^{−εh}, which is summable. If all 2M+3 tiles have at most t_h/(2M+3) sites, then their union contains 0 and has at most t_h sites.

*A good site nearby.* By Lemma 18 with G = G_h, r = t_h and N = N_h, the probability that x ∈ G_h and no s with t_h ≤ s ≤ N_h has S^sx ∈ G_h is at most t_h/N_h = O(e^{−εh}). So almost surely, for all large h, there is s with t_h ≤ s ≤ N_h and S^sx ∈ G_h.

Given n, take the largest h with N_h + t_h < n. Then n ≤ N_{h+1}+t_{h+1} ≤ 3e^{(γ+3ε)(h+1)}. As γ ≥ log m ≥ log 2 and log 3/log 2 < 2, this gives the bound for h. The tiles Q_h^{[i]}(S^sx), |i| ≤ M+1, are 2M+3 consecutive h-tiles of x inside [s−t_h,s+t_h] ⊆ [0,n−1], with Q_h(s) in the middle. So at least M h-tiles lie strictly between Q_h(0) and Q_h(s), and at least M between Q_h(s) and Q_h(n−1). Use Lemma 17 with p = 0 and q = n−1. ∎

The site s depends on x and n. No almost sure statement is applied at S^sx: the bound for L_h(S^sx) is part of the definition of G_h, and Lemma 15(i), which we use there, holds at every point.

**Proof of Theorem 4(b), (c), given (a).** Let C_n = {y ∈ X : y = x on [0,n−1]} and W_n = {y ∈ X : y = x on [−n,n]}. Then A_{h′}(x) ⊆ W_n ⊆ C_n.

*(b), site law.* By invariance μ(C_n) = μ(S^sC_n) ≤ μ(A_h(S^sx)) = 1/(2(a+b)^h), and μ(W_n) ≥ 1/(2(a+b)^{h′}). So all limit points of −log μ(·)/log n, for C_n and for W_n, lie in [log(a+b)/(γ+3ε), log(a+b)/(γ−2ε)]. Let ε → 0 along a sequence. By (a), 1 < log(a+b)/log b ≤ α < log(a+b)/log m = 1+D.

*(c), one component. Change of law:* the set of x for which Lemmas 16 and 19 hold, for a sequence ε → 0, has full μ-measure. So it has full ξ-measure for π-almost every ξ, as μ = ∫ξ dπ. Fix such a ξ. By invariance and Lemma 15(i), ξ(C_n) = ξ(S^sC_n) ≤ ξ(A_h(S^sx)) ≤ 1/L_h(S^sx) ≤ e^{−(γ−ε)h}. By Lemma 15(ii) and Lemma 16, for ξ-almost every x and all large n, ξ(W_n) ≥ ξ(A_{h′}(x)) ≥ h′^{−2}e^{−(γ+ε)h′}. So all limit points of −log ξ(·)/log n lie in [(γ−ε)/(γ+3ε), (γ+ε)/(γ−2ε)]. Let ε → 0. ∎

In the same way, −(1/h) log ξ(A_h(x)) → γ for almost every component, while −(1/h) log μ(A_h(x)) → log(a+b).

## 10. The strict inequality γ > log m

Read a type from the top. Let u₀ = c_h, and let u_{j+1} be the row with run lengths u_j that starts with the letter v_{j+1} := l_{h−j−1}. Put L_j = |u_j|, and σ_j = +1 if v_j = b, σ_j = −1 if v_j = a. The length of the tile is L_h, the sum of the letters of u_{h−1}. It does not depend on v_h.

**Lemma 20.** *Let a, b be odd. For j ≥ 2, L_{j+1} = mL_j(1+σ_jρ_j) with ρ_j = δ(m+σ_{j−1}δL_{j−2})/(mL_j). Here L_j and ρ_j depend only on c_h, v₁,…,v_{j−1}.*

*Proof.* L_{j+1} is the sum of the letters of u_j, so it is mL_j + δ(#_b(u_j)−#_a(u_j)). The runs of u_j have the lengths u_{j−1}(0), u_{j−1}(1), … and the letters v_j, v̄_j, v_j, …. So #_b−#_a = σ_jΣ with Σ = Σ_i(−1)^iu_{j−1}(i). Now u_{j−1} consists of n = L_{j−2} runs, all of odd length. So the run number i starts at a position congruent to i mod 2, and it contributes (−1)^i times its letter to Σ. This letter is v_{j−1} for even i and v̄_{j−1} for odd i. All L_j are odd, by induction, so n is odd. Hence Σ = ((n+1)/2)(m+σ_{j−1}δ) − ((n−1)/2)(m−σ_{j−1}δ) = m+σ_{j−1}δn. ∎

**The type law 𝐐.** Add the two values of l₀ in Lemma 12(i): under the site law, (c_h;l_{h−1},…,l₁) = (c,v₁,…,v_{h−1}) has the mass L_h/(2m)^h. Changing v_h exchanges a and b in u_h, so the sum of L_{h+1} over the two values of v_h is 2mL_h. So these laws are consistent in h, and they define one law 𝐐 on infinite sequences (c,v₁,v₂,…). *Change of law:* for each h, the type of the h-tile of site 0 (without l₀) has the same law under μ and under 𝐐. This is an equality of laws for one h at a time. The successive tiles of one site do not form a path of 𝐐. Given c, v₁,…,v_{j−1}, the sign σ_j is ±1 with 𝐐-probability L_{j+1}(±)/(2mL_j) = (1±ρ_j)/2. Both are positive, so |ρ_j| < 1. Therefore, exactly,

E_μ log L_{j+1} − E_μ log L_j = log m + E_𝐐 g(ρ_j) for j ≥ 2,  (15)

with g as in Theorem 5. Note that g(q) = Σ_{k≥1} q^{2k}/(2k(2k−1)). So g is even, increasing in |q|, and g(q) ≥ q²/2.

**Proof of Theorem 4(a).** By Lemma 16 we must show that γ > log m. By Lemma 12(ii), E_𝐐[1/L_j] = m^{−j}. So 𝐐(L_{j−2} < 2m/δ) ≤ (2m/δ)m^{−(j−2)} → 0. If L_{j−2} ≥ 2m/δ, then |m+σ_{j−1}δL_{j−2}| ≥ δL_{j−2}/2, and L_j ≤ b²L_{j−2}. So |ρ_j| ≥ ρ_* := δ²/(2mb²) > 0. By (15), liminf_j (E_μ log L_{j+1} − E_μ log L_j) ≥ log m + ρ_*²/2. Hence γ ≥ log m + ρ_*²/2. ∎

**Proposition 21 (even letters, for comparison).** *If a < b are both even, then Theorem 4 holds with γ = log m and α = 1+D in place of the strict inequalities.*

*Proof.* The proofs of (b) and (c) use only a ≡ b mod 2 and Lemma 16. For j ≥ 2 all runs of u_{j−1} have even length. So its positions pair up inside runs, and Σ_i(−1)^iu_{j−1}(i) = 0. As in Lemma 20, L_{j+1} = mL_j. So L_h = m^{h−2}L₂, and γ = log m. ∎

So the strict inequality α < 1+D belongs to odd letters, and the exponent 1 for one component belongs to letters of equal parity.

## 11. Proof of Theorem 5

For {1,3}, Lemma 20 reads L_{j+1} = 2L_j + σ_j(2+σ_{j−1}L_{j−2}). Let r_j = L_j/L_{j−1}. *Law:* 𝐐. By E_𝐐[1/L_j] = 2^{−j} and the Borel–Cantelli lemma, L_j → ∞ 𝐐-almost surely. On such a path

r_{j+1} = 2 + σ_jσ_{j−1}/(r_jr_{j−1}) + 2σ_j/L_j.  (16)

Any four consecutive letters of a row contain a 3, so L_{j+1} ≥ L_j + 2⌊L_j/4⌋ and l₋ := liminf r_j ≥ 3/2. By (16), l₋ ≥ 2 − 1/l₋², that is (l₋−1)(l₋²−l₋−1) ≥ 0. So l₋ ≥ φ. By (16) again, limsup r_j ≤ 2+1/φ² = 4−φ. As |ρ_j| = 1/(2r_jr_{j−1}) + O(1/L_j), all limit points of |ρ_j| lie in [q₋,q₊]. By dominated convergence all limit points of E_𝐐 g(ρ_j) lie in [g(q₋),g(q₊)]. By (15) and Lemma 16, so does γ_{1,3} − log 2.

*Decimals.* q₋ = 0.08812… and q₊ = 0.19098…. From the series, g(q₋) > q₋²/2+q₋⁴/12 > 0.0038880 and g(q₊) < q₊²/2+q₊⁴/12+q₊⁶/29 < 0.0183500. With log 2 = 0.693147… we get 0.697035 < γ_{1,3} < 0.711498, and α_{1,3} = log 4/γ_{1,3}. ∎

**A sharper numerical value.** On the square [φ,4−φ]² let 𝒯f(r,s) = ((1+q)/2)f(2+2q,r) + ((1−q)/2)f(2−2q,r) with q = 1/(2rs), and let g₀(r,s) = g(1/(2rs)). By (16) and the transition probabilities of 𝐐, min 𝒯ⁿg₀ ≤ γ_{1,3} − log 2 ≤ max 𝒯ⁿg₀ for every n. `code/components.py` bounds 𝒯¹⁵g₀ by interval recursion in double precision, with a margin of 10^{−9}, and finds 0.7012540 < γ_{1,3} < 0.7012541 and 1.976878 < α_{1,3} < 1.976879. This is a floating-point computation, not a certificate. The bounds of Theorem 5 do not depend on it.

## 12. Remarks on Theorem 4

- **Linear complexity is not enough for (c).** If ξ has at most Cn words of length n, then words of mass below n^{−1−ε} have total mass at most Cn^{−ε}, and this gives only that the upper limit in (c) is at most 1. A typical point could still have windows of much larger mass. Lemmas 15(i) and 18 exclude this.
- **What linear recurrence gives.** Cassaigne and Henry [CH2, Theorem 1.36] prove that a right-infinite smooth sequence over letters of equal parity is linearly recurrent if a > 1. In a linearly recurrent subshift every word of length n has mass between 1/(Kn) and K/n (Durand; quoted from [JP, Proposition 2.5]). So for a > 1, (c) should follow from their theorem, even for every window, once it is transferred from right-infinite sequences to the components. We have not written this transfer.
- **For a = 1 it does not.** *Over {1,b}, b ≥ 3 odd, μ-almost no x has a linearly recurrent orbit closure.* Proof. Let s_j be the sign of c_j (+1 for b, −1 for 1). By the proof of Lemma 12(i), l_j has the sign s_j(−1)^{p_{j+1}}, and p_j ≡ p_{j+1}+k_j mod 2, since all runs are odd. So the product of the signs of l_j and l_{j+1} is I_j = s_js_{j+1}(−1)^{k_{j+1}}, for j ≥ 1 and every h ≥ j+2. This is a function of Z_j, Z_{j+1} and Z_{j+2}. By the proof of Lemma 14, all l_j change together from one h-tile to the next. So x determines a sequence τ ∈ A^ℕ up to exchanging the letters, and the words l₀l₁…l_{h−1} of its h-tiles are the initial words of τ and of its complement. Under μ the labels are independent. For each N, N consecutive values I_j = −1 have probability at least (a+b)^{−N−2} (let the c_j alternate and take all k_j = 0), and I_j = +1 has positive probability. Disjoint blocks of labels are independent, so almost surely both happen for infinitely many j, for every N. Hence τ contains (1b)^n for every n and is not eventually equal to (1b)^ω or (b1)^ω. The h-tiles of x whose words l₀…l_{h−1} are initial words of τ, and whose letter is l_h, are nested as h grows, each one an initial piece of the next: the leftmost h-tile of an (h+1)-tile has the letter l_h. The next tile consists of l_{h+1} such tiles, and l_{h+1} = b infinitely often, so their lengths tend to infinity. They have a right-infinite smooth limit z, all of whose factors occur in x. The first letters of the successive run-length sequences of z are τ, its *trace*. By [CH2, Theorem 1.36(ii)], z is not linearly recurrent, so x is not. ∎
- **Earlier work on {1,3}.** Jamet, Marcovici, Poirier and de la Rue [JMPR] prove that over {1,3} X is a disjoint union of uniquely ergodic subshifts X_τ, using the same parity fact as Lemma 14 (their Proposition 2.7). So the components are the laws of these subshifts. They ask whether this holds for all pairs of odd letters. (c) does not answer this. Over {1,3} every smooth sequence has linear complexity [CH2, Corollary 1.39], and for all sequences whose trace is not eventually (13)^ω it is 2n+2 for n ≥ 3 [CH2, Theorem 1.37].

## 13. Checks, and what is not proved

`check.sh` runs three programs in standard-library Python 3 and, if a C compiler is present, a short C program.

- `code/pasts.py` (Part I). Exact: the length recursion in record order and the nesting of the words W(p), on 1004 records over five alphabets; Lemma 3 for {1,3} on all sign words of length at most 13; the closed forms in Lemma 4 for b = 5. Floating point: the jumps Z(ye)/Z(y). Over {1,3}, {3,5}, {3,7} and {5,7} their maximum over all y of a given length stays at 2.38, 4.06, 5.29 and 6.03. Over {1,5} it is 5.4, 9.3, 13.3, 17.3 at lengths 2, 6, 10, 14, and over {1,7} it is 11, 40, 123, 362.
- `code/constant.py` and `code/count.c` (Part II). Exact: recursion (6) and formula (8) for small cases. Floating point: d, γ′ ≈ 0.6615 and the value 0.68598 of the formula for κ. The direct count, sampled at 120 thresholds n, compares as follows. The ranges contain the predicted value, and they shrink slowly.

| 12 thresholds, a factor of about 3.7 in n, ending at | smallest N(n)/n^d | largest N(n)/n^d |
|---|---|---|
| 3.4·10³ | 0.6571 | 0.7094 |
| 1.8·10⁵ | 0.6781 | 0.6945 |
| 9.2·10⁶ | 0.6811 | 0.6896 |
| 1.3·10⁸ | 0.6833 | 0.6883 |
| 4.8·10⁸ | 0.6842 | 0.6873 |

- `code/components.py` (Part III). Exact: Lemma 20 on 4000 cases over five alphabets; in stretches of 40 consecutive 6-tiles, at most 4 types over {1,3}, {1,5}, {3,5} and {2,4}, but 40 types over {1,2}; Lemma 17 on 33,990 marked windows over {1,3}. Floating point: the interval for γ_{1,3}.

**Not proved.**
- *Values.* No closed form and no certified decimals for d, κ or γ_{1,3}, beyond Theorem 5 and the bound d ≥ 1.0025 over {1,3} in [OC]. No rates of convergence.
- *Other odd alphabets.* For other odd alphabets we claim no limit of N(n)/n^d.
- *Local behaviour of H^d for a = 1, b ≥ 5.* Which local exponents occur is not studied.
- *Every component, every x.* Theorem 4 is about almost every component. Over {1,b} the exponent may be different at exceptional points.
- *Letters of different parity.* The recursion (2) and Lemma 14 fail there. Nothing is claimed for {1,2}, neither about R nor about the exponent of a component of Dekking's law.
- *The Kolakoski sequence.* Nothing follows for K. All starting letters are free here, and no smooth word is shown to occur in K.

**Passages added after the independent readings.** The readers of the three parts had not seen the following passages. The reader of the whole text has checked them, except part (c) of the Corollary, which that reader supplied and a further reader checked:
- Theorem 2(b), the statement on P^d in the regular case, and Lemma 10(b). They were suggested, with a proof, by the reader of Part I.
- Part (b) of the Corollary to Theorem 3, suggested by the reader of Part II, and part (c), supplied by the reader of the whole text.
- The sentence on the law of c_j in the proof of Lemma 12(iii). It corrects a slip in the earlier write-up, where this law was said to be uniform.
- The second and the third remark of Section 12. The proof in the third was suggested by the reader of Part III.

## 14. Credits

We did not find Theorems 1 to 5 in the literature. The searches were short, and no database of mathematical reviews was searched.

- **Smooth words.** The tree of words W(p) and the inequality behind part (b) of the Corollary to Theorem 3 are due to Cassaigne and Henry [CH], who extend work of Weakley. The recursion (2), the exponent d and the order of N(n) are in [OC]. The law μ is Sing's [S]; for {1,2} it goes back to Dekking. The parity fact behind Lemma 14 is known for {1,3} [JMPR].
- **Gibbs measures for products of matrices.** Feng and Lau [FL] prove the two-sided Gibbs property for norms of products of positive matrices and every real power (Theorem 1.1), for nonnegative matrices under an irreducibility condition and positive powers (Theorem 3.2), and the existence of the pressure limit for negative powers when the sum of the matrices is irreducible (Proposition 4.4). Feng and Käenmäki [FK] treat positive powers for general matrices. In Part I the power is negative, the matrices have zero entries, and for a = 1 one coordinate of the starting vector vanishes. We did not find this case. The comparison of densities in Lemma 8 is standard.
- **Renewal theorems.** The method of Part II is known in principle. Lalley [L] treats counts of this type for Hölder costs, not in a lattice, over a subshift of finite type, with a base point in the shift space; Kombrink [Ko] and Kesseböhmer and Kombrink [KK] have more general versions. We know [L] only through [Ko]. Here the starting state (2,2) is not in the attractor of T₀ and T₁, since g_e never equals 2. So a citation would need one more step: split off the first signs and compare with a point of the attractor by (10). Kesten [Ke1, Ke2] has renewal theorems for functionals of Markov chains and for products of random matrices; we have not opened these papers. Steps 4 to 9 are a compactness argument in this tradition, written out so that no hypotheses have to be matched.
- **Window masses.** Lemmas 12, 13, 16 and 17 and the ambient half of Theorem 4 follow our note on Dekking's law [DL], which treats {1,2}; the uniform law of type and offset is also in [IG, Lemma 1.6]. For {1,2} the exponent of a component is known only in terms of an unknown constant [DL, Theorem 7.2]. New here, as far as we found, are Lemmas 14 and 15 with the exponent 1 for a component, identity (15) with the strict inequality γ > log m, and Theorem 5.

## References

- [CH] J. Cassaigne, R. Henry, *The complexity of smooth words over binary alphabets*, preprint, arXiv:2603.10733v6.
- [CH2] J. Cassaigne, R. Henry, *Smooth sequences over two letters of same parity*, preprint, arXiv:2611.38850v2. Statements read, proofs not read.
- [DL] Our note *The size of windows under Dekking's law on smooth words*, [measures/dekking-law](../../measures/dekking-law/NOTE.md).
- [FK] D.-J. Feng, A. Käenmäki, *Equilibrium states of the pressure function for products of matrices*, arXiv:1009.3129. Abstract and introduction only.
- [FL] D.-J. Feng, K.-S. Lau, *The pressure function for products of non-negative matrices*, arXiv:math/0205028v1.
- [I] Y. Ishiki, *Quasi-symmetric invariant properties of Cantor metric spaces*, arXiv:1710.08190. Introduction only; it quotes G. David and S. Semmes, *Fractured fractals and broken dreams*, Proposition 15.11.
- [IG] Our note [entropy/information-gap](../../entropy/information-gap/NOTE.md).
- [JMPR] D. Jamet, I. Marcovici, L. Poirier, T. de la Rue, *Frequency of patterns in smooth sequences over the alphabet {1,3}*, arXiv:2604.11387.
- [JP] A. Julien, I. F. Putnam, *Spectral triples for subshifts*, arXiv:1411.6800v2.
- [Ke1] H. Kesten, *Random difference equations and renewal theory for products of random matrices*, Acta Math. 131 (1973). Not opened.
- [Ke2] H. Kesten, *Renewal theory for functionals of a Markov chain with general state space*, Ann. Probab. 2 (1974), 355–386. Not opened.
- [KK] M. Kesseböhmer, S. Kombrink, *A complex Ruelle–Perron–Frobenius theorem for infinite Markov shifts with applications to renewal theory*, arXiv:1604.08252. Read in part.
- [Ko] S. Kombrink, *Renewal theorems for a class of processes with dependent interarrival times and applications in geometry*, arXiv:1512.08351.
- [L] S. P. Lalley, *Renewal theorems in symbolic dynamics, with applications to geodesic flows, noneuclidean tessellations and their fractal limits*, Acta Math. 163 (1989), 1–55. Not opened.
- [OC] The companion note *Smooth words over two letters: the growth exponent exists, and over two odd letters it is larger than conjectured*, version 2, [relatives/odd-alphabet-complexity](../odd-alphabet-complexity/NOTE.md).
- [S] B. Sing, *More Kolakoski sequences*, Integers 11B (2011), A14, arXiv:1009.4061.
- [Ve] V. Vellis, *Uniformization of Cantor sets with bounded geometry*, arXiv:1609.08763. Introduction only.
