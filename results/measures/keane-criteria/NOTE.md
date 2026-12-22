# Conditional criteria for Keane's question about the Kolakoski sequence: ergodicity of Dekking's measure, and switch tests

**Author:** Johnny Paglino

**Abstract.** Keane [Ke] asked whether the letter 2 has density 1/2 in the Kolakoski sequence K = 1,2,2,1,1,2,1,2,2,1,…. We collect two groups of criteria around this question. None of them is known to hold for K, and none settles it.
(A) *Ergodicity of Dekking's measure ν_sym on the smooth hull X.* A finite-table inequality for the fair expansion of types, if it holds in the limit, implies that ν_sym is ergodic, with summable L¹ rates along tiles (Theorem 2). Separately, ν_sym is ergodic if and only if a set of positive measure of its ergodic components is *reversible* (invariant under reflection); this needs no rate and no constant (Theorem 5, Corollary 7), and the reflection can be replaced by its products with any of eight symmetries. The same identity shows that X is uniquely ergodic if and only if every invariant measure on X is reversible (Theorem 8).
(B) *Switch tests for K.* Order the copies of a fixed tile type along a row of K and count how often the hidden last phase bit changes between consecutive copies. Positive limiting switch rates at unboundedly many depths are equivalent to full support of every row limit, and imply that every smooth word is a factor of K (Theorem 11). A version in which an adversary may flip the orientation of every parent tile, scored by a minimum over signed graphs, forces density 1/2 for K if its sum over depths diverges (Theorems 12, 13). Cycle certificates of bounded length cannot prove the length-weighted version of the test (Theorem 14, Corollary 15).

**Status.** Version 1.2. These are one-way criteria and equivalences, not results on the density of K. The proofs come from several write-ups, each refereed blind by an independent referee. A second blind referee read an assembled draft of this note and checked Lemma 1, Lemma A.3, the general form of condition (2.2) and the bookkeeping in the proof of Theorem 2, and the replacement of unpublished inputs by published statements. That referee found two gaps in the draft, the missing proofs of Lemmas A.1 and A.2, and supplied both proofs; the referee also found that the draft confused the statements (Dek) and (UE) below. All repairs are applied. Text that no referee has seen is marked *[Not in the refereed version]*. No proof step depends on a computation.

**Disclosure.** This result was discovered with AI research tools, directed by the author. The proof was checked by an independent blind AI referee and all computations were rerun.

**Relation to published notes and prior art.**
- *Dekking's measure and the hull.* ν_sym is Dekking's measure [De]. We use the digit coding, the involution I, the identity IR = CRI and the facts about ν_sym's ergodic decomposition from our note [SH], and the facts about records, the Palm derivative and row limits from [FG].
- *Ergodicity criteria.* [SH, Theorem 3.5] shows that X is uniquely ergodic if and only if ν_sym is ergodic and weak*-isolated among ergodic laws. [IG] shows that if ν_sym is not ergodic, the mutual information between the first n digit levels and the ergodic component grows linearly. The criteria of §2 are different; we found them nowhere. That ergodic decompositions of reversible measures can be studied through reflection is classical; the new point is the use of (IR)² = C on the decomposition together with a zero–one law for the Palm derivative.
- *Switch tests.* [FG] gives a zero-or-one-half dichotomy for four guesses of three hidden phase bits; the tests of §3 use the order of returns instead. The anchor Lemma B.1 is known in substance: it is the tail form of the equivalence "the language of K is closed under complement ⟺ it contains every smooth word", which goes back to Dekking (we have not checked the original statement). We claim no novelty for it; Theorem 11 has stronger quantifiers (full support of every row limit). Theorems 12–14 and Corollary 15 we found nowhere.

---

## 1. Setting

### 1.1 The sequence, keys, crossing maps

**The sequence, cuts, rows.** K = K₁K₂… is the Kolakoski sequence. Cut i ≥ 0 sits just before K_{i+1}; c(i) := K_{i+1} is its *seed*. Put P(i) = K₁ + ⋯ + K_i. Run number i + 1 of K occupies the cuts [P(i), P(i+1)) and has letter 1 + (i mod 2); these cuts are the *children* of i. Put u_r = P^r(2), I_r = [u_r, u_{r+1}) (the *rows*) and N_r = |I_r|; N = 1, 2, 2, 3, 5, 8, 11, 16, 25, …. P maps I_{r−1} onto the run starts of I_r, and every descendant of a cut of K is a cut of K. Since K avoids 111, N_{j+1} ≥ (4/3)N_j − 2/3, and N_r ≥ (2/3)(4/3)^r for r ≥ 8.

**Keys and tiles** [FG, §0], [DZ, §0.2]. The *typed key of depth n* at cut i is Y = (c; b₁, …, b_n) with c = c(i) and b_j = P^{j−1}(i) mod 2; the b_j are its *phases*, listed from the source towards the terminal word. The *n-tile* of i is the cut interval [P^n(i), P^n(i+1)); its word W_n(Y) is obtained from the letter c by n alternating run expansions, the j-th starting with colour 1 + b_j; its length L_n(Y) does not depend on b_n, and Σ_Y L_n(Y) = 2·3^n over the 2^{n+1} keys. For a cut i ∈ I_{r−n} the n-tile lies in I_r, and these tiles partition I_r. We also call keys *types* and write them as strings y = (c, t₁, …, t_m) (seed, then phases). Prepending a letter a to y gives the type ay with seed a, first phase c − 1 and remaining phases t₁, …, t_m; for a type y = cy′, y′ is the type of the first child.

**Crossing maps.** g_c is the map on phase strings given by crossing one letter c: X(i+1) = g_{c(i)}X(i) for the phase strings X_m(i) = (P^j(i) mod 2)_{j<m}. It satisfies g_c(b, t) = (1 − b, g_{1+b}^c t), with the empty string fixed. Each g_c is a binary tree automorphism: bit j of the image is bit j of the argument XOR a function of the bits below j. On keys, B(c, t) = (c, g_c t) is the *next-cut map* (the key of cut i + 1 is B applied to the key of cut i, with the seed replaced by c(i + 1)).

### 1.2 The hull and invariant laws

As in [SH, §0], X ⊂ {1,2}^ℤ is the smooth hull, S the shift, C the complement, R the reflection (Rx)_n = x_{−1−n}, Δ the aligned derivative, B₁ = {x : x_{−1} ≠ x₀} the run starts. For invariant μ, Dμ = Δ_*(μ|_{B₁})/μ(B₁) is the Palm derivative, b(μ) the mean letter (b ∈ [4/3, 5/3] on X), μ(B₁) = 1/b(Dμ), and the law of Δx under ergodic μ is (y₀/b(Dμ))·Dμ [SH, §0]. ν = ν_sym is Dekking's measure: in the digits (c₀; d₀, d₁, …) of [SH, Prop. 3.1], c₀ is uniform on {1, 2} and the d_j are i.i.d. uniform on {A, B, C}; ν is S-, C- and R-invariant, Dν = ν, and the depth-n key of the origin has law L_n(Y)/(2·3^n) with uniform offset [FG, §0]. ν = ∫ ξ dρ(ξ) is its ergodic decomposition; 𝓔 is the set of ergodic invariant laws on X; e(x) ∈ 𝓔 is the component of a generic point x. A measure μ is *symmetric* if C_*μ = μ, *reversible* if R_*μ = μ.

### 1.3 Four statements, and what is known between them

- **Keane:** the letter 2 has density 1/2 in K.
- **G:** K is generic for ν, and ν is ergodic.
- **(Dek):** every smooth word is a factor of K.
- **(UE):** X is uniquely ergodic (its only invariant measure is then ν).

Dekking conjectured both (Dek) and (UE) [De]; they are different statements. Known: **(UE) ⟹ G**, because every weak limit of empirical laws of K is an invariant law on X; **G ⟹ Keane**, because ν is C-invariant; and **G ⟹ (Dek)**, because ν gives every smooth word positive mass. So (UE) ⟹ (Dek). We know no proof of the converse of any of these implications; in particular (Dek) is not known to imply (UE). Theorem 8 and Corollary 9 are about (UE), Theorem 11 is about (Dek), Theorems 12 and 13 about Keane, and Corollary 15 about G. Ergodicity of ν alone (Theorem 2, Corollary 7, Proposition 10) is not known to imply any of the four. *[Not in the refereed version: this paragraph, except the implication (UE) ⟹ (Dek).]*

### 1.4 Inputs

All are published, with proofs.

- (I1) [FG, Lemma 1.5]: an ergodic μ on X with D^nμ symmetric for all n ≥ 0 equals ν.
- (I2) [SH, Theorem 3.4, proof (a)]: D_*ρ̃ = ρ for a measure ρ̃ with dρ̃/dρ ∈ [9/10, 9/8]; so D⁻¹ of a ρ-null set of components is ρ-null.
- (I3) [FG, Lemma 1.1 and its proof]: under every invariant law on X the offset in the n-tile is uniform given the key (Lemma 1.1(a)); the probability that the origin lies within R positions of an n-tile boundary is at most 2R(3/4)^n (proof of Lemma 1.1(b)), so the nested tiles grow on both sides almost surely; the n-records determine the point almost surely, and a fixed record is recognised from a finite collar (Lemma 1.1(b)).
- (I4) [FG, §0, Lemma 1.2 and its proof, Corollary 1.7]: the set L of *row limits* (weak limits of the uniform site law of I_r, r → ∞) is compact (§0) and D(L) ⊆ L (Lemma 1.2(a)); if the site laws of rows r_j converge to μ, those of rows r_j − 1 converge to Dμ (proof of Lemma 1.2(a)); D maps the ergodic decomposition of μ ∈ L to that of Dμ with positive weights (Lemma 1.2(b)); and if every μ ∈ L has almost every component symmetric, then G holds (Corollary 1.7).
- (I5) [DZ, Lemma 0.3, Corollary 0.4(a)], [OM, Corollary 0.3]: every smooth word is a factor of a tile word W_h(c; b); hence if K contains every typed key of every depth, (Dek) holds.

### 1.5 Sampling laws

*[Not in the refereed version: this summary, which follows the referee's list.]*
- *Fair counting law*: F_n, M_n, R_{m,n} and T_{h,m,n} (§2.1) are sums over all types with equal weight, that is, ν seen from tile starts; the weights in T are proportional to tile lengths. Divided by 2·3ⁿ, sums of tile totals become averages for the site law of ν.
- *Site law of ν*: (A.2), Lemma A.3, Corollary 7 and Proposition 10; the weights Λ_m(v) of Proposition 10 are length-biased, and the masked-type laws p_d in the proof of Theorem 14 are site laws of ν. Passing from tile starts to sites uses the density (2·3^m)⁻¹ of starts of each type per site. "ρ-almost every component" refers to the ergodic decomposition of ν.
- *Site law of row r*: uniform on the N_r sites of I_r. V_d, D_r, the length version of the walk, the row limits μ ∈ L, and full support in Theorem 11 refer to it; (iv) of Theorem 11 counts switches per site of row r − 1.
- *Counts of source cuts*: s_t/c_t and m_{r,d} count the cuts of one masked type, not weighted by length.
- *Charge weights*: q_{r,d}, F_{r,d,k}, π_A and R_n use the weights w_i/W of §3.1.

---

## 2. Ergodicity of Dekking's measure

### 2.1 A finite-table criterion

For a type y of depth m let d_m(y) = #₂ − #₁ of W_m(y) and put

  F_m = Σ_y |d_m(y)| / (4·3^m)   (sum over the 2^{m+1} types of depth m).

Equivalently, F_m is half the ν-mean of |#₂ − #₁|/length over the depth-m tile containing the origin. Flipping the last phase complements the word, so d_m(u0) = −d_m(u1) for every string u of length m (seed and m − 1 phases).

*The first split*. Let B be the next-cut map on types (§1.1: it keeps the seed and flips phase j exactly when L_{j−1} of the preceding symbols is odd). It is triangular and bijective at every depth, and

  W_{n+1}(1y) = W_n(y),  W_{n+1}(2y) = W_n(y)·W_n(By).  (2.1)

In particular F_{n+1} ≤ F_n.

*Matching statistics.* Fix 1 ≤ h ≤ m < n. For a string u of length m and a bit i, let a_w(ui) be the number of constituents of type ui when W_n(w) is cut into depth-m tiles (w a depth-n type). Put

  R_{m,n}(u) = Σ_w |a_w(u1) − a_w(u0)| / (2·3^{n−m}),  T_{h,m,n} = Σ_{|x|=m−h} (L_{m−h}(x)/3^{m−h}) · max_{u begins with x} R_{m,n}(u).

R_{m,n}(u) ∈ [0, 1] is the total variation between the laws of the containing depth-n type given the two final bits of u; the weights in T sum to 1 (for h = m the empty prefix has weight 1). T_{h,m,n} is nondecreasing in h and nonincreasing in n (Lemma A.1; not used in Theorem 2).

**Lemma 1 (prefix estimate).** F_n ≤ T_{h,m,n} F_h.

*Proof.* Cutting W_n(w) into depth-m tiles and pairing u0 with u1 gives |d_n(w)| ≤ Σ_u |d_m(u1)|·|a_w(u1) − a_w(u0)|, so F_n ≤ (4·3^m)^{−1} Σ_y |d_m(y)| R_{m,n}(y_{<m}), where y_{<m} is the first m symbols of y. For a fixed prefix x of length m − h, each W_m(xy′) is the concatenation of L_{m−h}(x) depth-h tiles, and at each of these positions the type of the constituent is π_k(y′) for a permutation π_k of strings of length h + 1 (triangular bijectivity of (2.1), also when a branch is selected by the fixed prefix). So Σ_{y′} |d_m(xy′)| ≤ L_{m−h}(x)·Σ_y|d_h(y)|. Taking the maxima over u gives the claim. ∎

For a function f of a consecutive letters, |f| ≤ 1, let S_f(w) be the sum of f over windows lying wholly inside w and

  M_n(f) = Σ_y |S_f(W_n(y))| / (2·3^n)  (sum over types of depth n).

For f(w) = (w₀ − 3/2)·2, M_n(f) = 2F_n.

**Theorem 2 (a finite-table criterion for ergodicity).** Suppose that for some integer k ≥ 2 and some α ∈ (0, 1],

  limsup_{m→∞} T_{⌈αm⌉, m, km} < α/k.  (2.2)

Then Σ_n F_n < ∞, and for every cylinder function f with ν_sym(f) = 0, Σ_n M_n(f) < ∞. Consequently **ν_sym is ergodic**, with summable L¹ rates of the tile averages of all centred cylinder functions.

For α = 3/4, k = 5 this is the condition

  limsup_m T_{⌈3m/4⌉, m, 5m} < 3/20  (2.2′)

and for α = 1, k = 5 it is limsup_m max_u R_{m,5m}(u) < 1/5. The proof is in Appendix A.2.

*Remarks.* (a) Ergodicity needs less than Theorem 2 proves: by the L¹ estimate (A.2) in Appendix A.2, liminf_m M_m(f) = 0 for every centred cylinder function f already implies that ν_sym is ergodic. (b) (2.2) is a statement about the fair expansion only, not about K. Ergodicity of ν_sym does not by itself give Keane's conjecture: K must also be generic for ν_sym. (c) No finite table decides the limsup in (2.2).

### 2.2 Reversible components

Let B₂ = {x ∈ B₁ : Δx ∈ B₁} (*roots*: the cut before site 0 separates second-derivative blocks). In digits B₂ = {d₀, d₁ ∈ {A, B}}, so ν(B₂) = 4/9. For every invariant μ on X, μ(B₂) ≥ 9/25 (with equality μ(B₂) = 1/(b(Dμ)b(D²μ)) for ergodic μ), and the first return of S to B₂ is the block shift S₂, with return time at most 4.

*Root coordinates.* z ∈ B₂ ↦ (x; d, e) := (Δ²z; (Δz)₀, z₀) ∈ X × {1,2}² is a bijection (expand x from the root with first letter d, then the result with first letter e). In the block data of [SH, §1], q = x, u₁ = d and s₁ is the sign of e. Write ā = 3 − a. Then

  S₂(x; d, e) = (Sx; d̄, e) if x₀ = 2, (Sx; d̄, ē) if x₀ = 1;
  C(x; d, e) = (x; d, ē);  I₁(x; d, e) = (x; d̄, e);
  I(x; d, e) = (Cx; d, e) if d = 2, (Cx; d, ē) if d = 1;  R(x; d, e) = (Rx; d̄, ē).  (2.3)

I is the involution of [SH, Prop. 1.1] (q′ = 3 − q, u′ = u, s′ = s·t with t = 2u − 3), and I₁ complements the first derivative and keeps the first letter. The S₂ formula: skipping the letter x₀ of x skips x₀ runs of Δz, so the colour of z flips x₀ times, and the next run of Δz has colour d̄. The R formula: at a run start z₋₁ = ē and (Δz)₋₁ = d̄, and Δ(Rz) = R(Δz) on B₁.

**Lemma 3.** (a) C, I₁ and I commute with S₂, and RS₂ = S₂⁻¹R. (b) I² = I₁² = C² = R² = 1, C commutes with all four maps, I₁R = RI₁, and

  (II₁)² = C,  (IR)² = C.

(c) Under ν(·|B₂) (in the digits of [SH, Prop. 3.1]) the coordinates x, d, e are independent with laws ν, uniform, uniform; so C, I₁, I, R preserve ν(·|B₂). (d) Δ∘C = Δ and Δ∘I₁ = C∘Δ on B₁; Δ∘I = I₁∘Δ on B₂; Δ∘R = R∘Δ on B₁.

*Proof.* (a), (b) are read off (2.3): for example IR(x; d, e) = (CRx; d̄, ē) if d = 1 and (CRx; d̄, e) if d = 2, and applying IR again restores x and d and has flipped e once; II₁(x; 1, e) = (Cx; 2, e), II₁(x; 2, e) = (Cx; 1, ē). (IR)² = C is IR = CRI of [SH, Prop. 1.3]. (c) On B₂, e = c₀, d is determined by d₀ ∈ {A, B}, x₀ by d₁ ∈ {A, B}, and the digits of x are (x₀; d₂, d₃, …); the four maps are products of a ν-preserving map of x (identity, C or R) with bijections of {1,2}². (d) Cz has the runs of z and Rz the reversed runs; the other two are the definitions of I₁ and I, since in coordinates (Δy; y₀) on B₁ the derivative of (x; d, e) is (x; d). ∎

*The maps on components.* For ξ ∈ 𝓔 put ξ₂ = ξ(·|B₂); it is S₂-invariant and ergodic, and ξ is the tower over ξ₂ (Kac). For Φ in the group Γ generated by C, I₁, I, R let Φξ ∈ 𝓔 be the law with (Φξ)₂ = Φ_*ξ₂ (by Lemma 3(a), Φ_*ξ₂ is S₂-invariant and ergodic). This is an action of Γ on 𝓔; for C and R it is the push-forward. On B₁, in coordinates (y; e) = (Δz; z₀), the first return is S₁(y; e) = (Sy; ē), because colours alternate at every run; I₁ and C commute with S₁, R conjugates S₁ to S₁⁻¹, and all three preserve B₂. Hence for these three maps the B₁-induced and the B₂-induced definitions on 𝓔 coincide, which is used in the next proof.

**Lemma 4.** For every ξ ∈ 𝓔: D(Cξ) = Dξ, D(I₁ξ) = C(Dξ), D(Iξ) = I₁(Dξ), D(Rξ) = R(Dξ). The action of Γ preserves ρ-null sets.

*Proof.* (Dξ)(·|B₁) = Δ_*ξ₂. Apply Lemma 3(d) and the remark above; for instance (D(Iξ))(·|B₁) = Δ_*I_*ξ₂ = (I₁)_*Δ_*ξ₂ = (I₁)_*((Dξ)(·|B₁)). For null sets: ν(·|B₂) = ∫ ξ₂ dρ₂(ξ) with dρ₂/dρ = ξ(B₂)/ν(B₂) ∈ [81/100, 81/64]; Φ preserves ν(·|B₂), so by uniqueness of the ergodic decomposition it preserves ρ₂, hence ρ-null sets. ∎

**Theorem 5 (reversible components).** The following are equivalent: (i) ν is ergodic; (ii) Cξ = ξ for ρ-a.e. ξ; (iii) Rξ = ξ for ρ-a.e. ξ.

*Proof.* (i) ⟹ (ii), (iii): ν is C- and R-invariant. (ii) ⟹ (i): by (I2), for ρ-a.e. ξ every Dⁿξ is symmetric, so ξ = ν by (I1). (iii) ⟹ (ii): by Lemma 3(b), for every ξ ∈ 𝓔,

  Cξ = IRIRξ.  (2.4)

Let N = {ξ : Rξ ≠ ξ}. If ρ(N) = 0 then ρ(I⁻¹N) = 0 (Lemma 4), so for ρ-a.e. ξ both Rξ = ξ and R(Iξ) = Iξ, and (2.4) gives Cξ = IRIξ = IIξ = ξ. ∎

Pointwise: if an ergodic ξ on X and its image Iξ are both reversible, then ξ is symmetric.

**Theorem 6 (zero–one law).** If 𝒜 ⊂ 𝓔 is Borel and D(𝒜) ⊆ 𝒜, then ρ(𝒜) ∈ {0, 1}.

*Proof.* Let A = e⁻¹(𝒜), an S-invariant set with ν(A) = ρ(𝒜). For ξ ∈ 𝓔 the law of Δx under ξ is absolutely continuous with respect to the ergodic law Dξ ([SH, §0]), so e(Δx) = Dξ for ξ-a.e. x; hence e(Δx) = D(e(x)) for ν-a.e. x, and A ⊆ Δ⁻¹A mod ν. Let ν′ = (x₀/1.5)·ν, the law of Δx under ν; ν′ ~ ν. Under ν′ the digits are independent, d_j uniform and c₀ with weights (1/3, 2/3) (the density depends on c₀ only). Δ maps the digits (c₀; d₀, d₁, …) to (c₁; d₁, d₂, …) with c₁ a function of d₀, so Δ_*ν′ = ν′. From A ⊆ Δ⁻¹A and ν′(Δ⁻¹A) = ν′(A), A = Δ⁻¹A mod ν′, hence A = Δ⁻ⁿA mod ν′ for every n, so 1_A is mod ν′ a function of (d_{n−1}, d_n, …) for every n. Kolmogorov's zero–one law gives ν′(A) ∈ {0, 1}. ∎

So (𝓔, D) is a factor of the exact endomorphism (X, ν′, Δ). The atom dichotomy of [SH, Theorem 3.3] also follows. Let ρ′ be the law of the component of a point drawn from ν′; it is equivalent to ρ and D-invariant. Suppose ρ′ has atoms, and let F be the finite set of atoms of largest mass m. If ξ ∈ F then ρ′{Dξ} = ρ′(D⁻¹{Dξ}) ≥ m, so Dξ ∈ F, and D⁻¹{Dξ} contains no second point of F. So D permutes F, and D^kξ = ξ for some k ≥ 1. The proof of Theorem 6 with Δ^k in place of Δ gives ρ′{ξ} ∈ {0, 1}, hence ρ′{ξ} = 1 and ν = ξ is ergodic. *[This argument was added in version 1.2 and checked by a separate reader.]* The set of symmetric components is not mapped into itself by D (D erases C).

**Corollary 7 (positive mass suffices).** ρ{ξ : Rξ = ξ} is 0 or 1, and it is 1 exactly when ν is ergodic. Hence

  **ν_sym is ergodic ⟺ with positive ν_sym-probability a point of X is statistically reversible** (every finite word has the same frequency in it as its mirror image).

More generally, if ρ{ξ : Rhξ = ξ} > 0 for some h ∈ ⟨C, I₁, I⟩, then ν is ergodic; for h = C: a positive mass of components invariant under complemented reflection suffices.

*Proof.* Fix(R) is closed and D(Fix R) ⊆ Fix R by Lemma 4; apply Theorems 6 and 5. For h a word in C, I₁, I, Lemma 4 gives D(Rhξ) = Rh′Dξ with h′ obtained by replacing I, I₁, C by I₁, C, 1; after three steps D³(Rhξ) = RD³ξ, so Fix(Rh) ⊆ D⁻³Fix(R), and D⁻¹ preserves ρ-null sets (I2). The middle display restates ρ{Rξ = ξ} > 0 through the ergodic theorem: x is statistically reversible iff e(x) is reversible. ∎

Conversely, if ν is not ergodic, every element of the coset R·⟨C, I₁, I⟩ acts on (𝓔, ρ) without fixed points up to a null set, and ν-typical points carry a shift-invariant measurable "arrow of time": a Borel Ω = ±1 with Ω∘S = Ω and Ω∘R = −Ω almost surely. We do not use this. *[Not in the refereed version:* for the second statement fix a Borel linear order on 𝓔 and put Ω(x) = 1 if e(x) < R e(x) and −1 otherwise.*]*

**Theorem 8 (unique ergodicity as universal reversibility).** X is uniquely ergodic if and only if every S-invariant probability on X is reversible.

*Proof.* If X is uniquely ergodic its only invariant measure is ν, which is reversible. Conversely, let every ergodic ξ on X be reversible. Then Iξ ∈ 𝓔 is reversible too, so Cξ = ξ by (2.4). Every ergodic measure on X is therefore symmetric; applied to every Dⁿξ this gives ξ = ν by (I1). ∎

**Corollary 9 (combinatorial form).** X is uniquely ergodic if and only if, for every finite word w,

  max{ |N_w(u) − N_{w^rev}(u)| : u a smooth word of length N } = o(N),

where N_w(u) counts occurrences of w in u.

*Proof.* If the bound holds, the ergodic theorem at a generic point of an ergodic μ gives μ[w] = μ[w^rev], and Theorem 8 applies. If X is uniquely ergodic, frequencies converge uniformly to ν[w] = ν[w^rev]. ∎

For |w| = 4 the condition is statement (iii) of [SH, Theorem 1.6] (all invariant measures have zero four-letter current), which [SH] shows equivalent to universal letter balance.

### 2.3 The mirror-tile form

For x ∈ X let y_m(x) be the type of the depth-m tile containing the origin. Let ρ_t := JB be the mirror map on types, where J complements every phase bit and keeps the seed: W(ρ_t y) is the mirror image of W(y) (Lemma A.2). Put Λ_m(v) = L_m(v)/(2·3^m) and

  T^R_{m,n} = Σ_v Λ_m(v)·TV(k_{m,n}(v, ·), k_{m,n}(ρ_t v, ·)) = (4·3ⁿ)⁻¹ Σ_v L_m(v) Σ_w |a_w(v) − a_w(ρ_t v)|,

where k_{m,n}(v, w) = a_w(v)/3^{n−m} is the ν-law of y_n given y_m = v (a_w(v) counts constituents of type v in W_n(w)).

**Proposition 10 (mirror pairs).** T^R_{m,n} is nonincreasing in n and nondecreasing in m (m ≤ n). The limit T^R_m = lim_n T^R_{m,n} exists, and T^R_m increases to ρ{ξ : Rξ ≠ ξ} ∈ {0, 1} as m → ∞. Hence ν_sym is ergodic if and only if

  sup_m inf_n T^R_{m,n} < 1.  (2.5)

Any constant below 1 will do; there is no rate. The proof is in Appendix A.4. No finite table proves (2.5).

---

## 3. Switch tests

### 3.1 Switches and the parent graph

Fix a terminal row r and an *age* d ≤ r. The d-tiles of I_r come from the cuts i ∈ I_{r−d}. The *masked type* of i is its key with the last phase hidden: t = (c(i); b₁, …, b_{d−1}). It determines the (d−1)-tile of i in I_{r−1}, and the hidden bit b_d decides which of the two complementary expansions is the d-tile in I_r. Put z_i = (−1)^{P^{d−1}(i)} (the hidden bit as a sign). For each occupied masked type t, list its copies i ∈ I_{r−d} in increasing order; let c_t be their number and s_t the number of sign changes of z along the list. Put

  m_{r,d} = min_{t occupied} s_t/c_t,  m*_d = liminf_{r→∞} m_{r,d}.

*Charge weights.* For a copy i of t let ℓ_i = L_d(t) be the d-tile length, x_t the signed mean (#2 − #1)/ℓ of the tile with last phase 0, and y_i = z_i x_t its true signed mean. Put w_i = ℓ_i x_t², W = Σ_i w_i = N_r V_d, where V_d = N_r⁻¹ Σ_i ℓ_i y_i² is the *squared mean energy* of the d-tiles of I_r. V_d is nonincreasing in d (conditional averaging). Let D_r be the largest absolute value of #2 − #1 over initial segments of I_r, divided by N_r. Cauchy's inequality on the complete d-tiles of an initial segment plus one partial tile of length ≤ 2^d gives

  D_r ≤ √V_d + 2^d/N_r.  (3.1)

If D_r → 0 then K has density 1/2 (sum the complete rows and the last partial row). The *charge switch fraction* is q_{r,d} = W⁻¹ Σ w_i 1{z_i ≠ z_j} over consecutive copies i, j of the same masked type.

*The parent graph.* Fix k ≥ 1 with d + k ≤ r. The vertices are the individual (d+k)-tiles A of I_r (*parents*), that is the cuts of I_{r−d−k}; the d-children of A are the cuts of I_{r−d} descending from it. Let a_A be the sign (−1)^{P^{d+k−1}(·)} of the left cut of the preceding-row interval of A, and σ_i = z_i a_{A(i)} (the sign of the offset of the (d−1)-tile of i inside that interval; it depends only on the lengths of the earlier (d−1)-tiles in the parent). For each pair of consecutive copies i, j of a masked type draw an edge between A(i) and A(j), with weight w_i = w_j and sign τ = σ_iσ_j; loops and parallel edges are kept. Put

  F_{r,d,k} = min_{g_A = ±1} W⁻¹ Σ_edges w_i 1{g_A ≠ τ g_B}  (F = 0 if W = 0).  (3.2)

A negative loop costs its full weight. F uses only the order, the masked types and the internal offsets; the actual starting parities of the parents are hidden from it. F is nondecreasing in k, and F_{r,d,r−d} = q_{r,d}.

*The signed walk*. Let M_A = Σ_{i∈A} w_i and π_A = M_A/W (drop parents of zero mass). From A choose a child i with probability w_i/M_A, then its preceding or following same-type return with probability ½ each, and move along that edge, keeping its sign; a missing neighbour is a positive hold. Let T_{AB} be the positive minus the negative transition probability, and

  η_n(A) = 1 − Σ_B |(T^n)_{AB}|,  R_n = Σ_A π_A η_n(A).

So η_n(A) is twice the common mass of opposite-sign routes of length n from A with the same destination. In the *length version* replace w_i by ℓ_i throughout (so W = N_r and π_A = |A|/N_r); it uses no letter discrepancy at all.

### 3.2 Statements

**Theorem 11 (positive switch rates).** The following are equivalent:
- (i) m*_d > 0 for arbitrarily large d;
- (ii) every row limit μ ∈ L has full smooth support (every smooth word has positive μ-mass);
- (iii) m*_d > 0 for every d;
- (iv) for arbitrarily large h, with t_h = (2; 1, …, 1) (h ones) and d = h + 1, liminf_r s_{t_h}/N_{r−1} > 0.

Each of them implies (Dek). The normalisation by N_{r−1} in (iv) matters: a ratio for one rare type does not give intensity.

**Theorem 12 (switches after independent parent flips).** For every finite row,

  F_{r,d,k} ≤ q_{r,d},  V_{d+k} ≤ (1 − F_{r,d,k}/2)·V_d.  (3.3)

Let H_r = ⌊r/4⌋ and let B_r be the largest sum of F_{r,d,k} over disjoint integer intervals [d, d+k) ⊆ [1, H_r) (k may vary). Then

  D_r ≤ 2^{H_r}/N_r + exp(−B_r/4).  (3.4)

Consequently, for fixed k,

  lim_{r→∞} Σ_{1≤d≤H_r−k} F_{r,d,k} = ∞  ⟹  K has density 1/2,  (3.5)

and in particular Σ_d liminf_r F_{r,d,k} = ∞ suffices. (The hypothesis of (3.5) is a limit, equivalently a liminf, in r; "a bound c/d" means F_{r,d,k} ≥ c/d for all d ≤ H_r − k and all large r, or liminf_r F_{r,d,k} ≥ c/d for every d.)

The minimum over parent signs matters. In a periodic finite hierarchy (M copies of 2121 expanded six times, d = 4, k = 2) every return switches, q = (M − 1)/M, yet every edge sign is + and F = 0. So a lower bound on q alone does not give (3.5).

*Computable lower bounds*. Any fractional packing of negative cycles bounds W·F from below. For the signed walk (with either choice of weights, F defined with the same weights), F ≥ R_n/(2n), and F ≥ [1 − (1 − R_n)^{1/n}]/2 for even n (Appendix B.2). Consequently, for fixed k, Σ_d (liminf_r R_{n_d})/n_d = ∞ (walk length n_d at age d) implies that K has density 1/2.

**Theorem 13 (adding the cost of orientation changes).** Fix k ≥ 1 and put H = H_r. For each age j ∈ [1, H] and masked type t at age j choose one spin p_{j,t} = ±1. For an individual j-tile A of type t with true last sign z_A put s_A = z_A p_{j,t}. At age d (child age d, parent age d + k), a child i in parent A pays the *vertical cost* w_i·1{s_i ≠ s_A}; two adjacent parents A, B pay the *boundary cost*

  ρ(A, B)·min(M_A, M_B)·1{s_A ≠ s_B},  M_A = Σ_{i∈A} w_i,

where, with m = min(|A|, |B|) and |·| the terminal length, s = ⌊log₂ m⌋, u = ⌊log₂ max(|A|, |B|)⌋ − s, and h the index of this appearance of the same physical boundary within bucket s, counted over the tested ages in increasing d, ρ = 2^{−2u}/[h(h+1)]. Divide both costs at age d by W = N_rV_d (zero if W = 0), and let Z_r be the minimum over all spin choices of the total over 1 ≤ d ≤ H − k (the same spins at shared ages). Then

  ½ Σ_{d≤H−k} F_{r,d,k} ≤ Z_r,  [D_r − 2^H/N_r]_+² · Z_r ≤ 3k + 500.  (3.6)

So Z_r → ∞ implies that K has density 1/2, and Z_r is at least as strong a test as the plain sum in (3.5). Minimising separately at each depth also satisfies both inequalities. In the periodic hierarchy above, the depth-4 summand of Z is bounded below by a positive constant per pair of consecutive periods while F = 0; this is a comparison at one depth (d = 4, k = 2) and says nothing about divergence of Z on such controls.

**Theorem 14 (bounded cycles have a finite budget).** Let R^len_{r,d,k}(n) be R_n for the length version of the signed walk. If K is generic for ν, then for fixed k and fixed n

  Σ_{d≥1} limsup_{r→∞} R^len_{r,d,k}(n) < ∞,

and the same holds with n replaced by any bounded sequence (n_d).

**Corollary 15.** For 0 < α < 1 and walk lengths n_d ≥ 1 let J_{r,d}(α) = min{Σ_A π_A u_A η_{n_d}(A) : 0 ≤ u_A ≤ 1, Σ_A π_A u_A = α} in the length version of the walk. The *length test*

  Σ_{d≥1} liminf_r J_{r,d}(α)/n_d = ∞ for every rational α ∈ (0, 1)  (3.7)

implies G (K generic for ν_sym and ν_sym ergodic), hence density 1/2 for K. But (3.7) can never hold with bounded walk lengths n_d.

So a proof of (3.7) must use walks whose length grows with the depth. The proofs are in Appendix B.

---

## Appendix A. Proofs for Section 2

Throughout, λ = 3/2.

### A.1 Monotonicity of T

**Lemma A.1.** T_{h,m,n} is nondecreasing in h and nonincreasing in n.

*Proof.* *In h.* For a string x of length j (seed and j − 1 phases; for j = 0 the empty string, of weight 1), Σ_b L_{j+1}(xb) = 3L_j(x), because the two expansions of a word and of its complement have total length Σ(c + (3 − c)) (for j = 0, L₁(1) + L₁(2) = 3). So the weights L_{m−h}(x)/3^{m−h} of the one-symbol extensions of x sum to the weight of x, and a maximum over a smaller set of u is not larger. *In n.* By (2.1), a_{1y}(v) = a_y(v) and a_{2y}(v) = a_y(v) + a_{By}(v). Since B is a bijection, Σ_{w of depth n+1} |a_w(u1) − a_w(u0)| ≤ 3 Σ_{w of depth n} |a_w(u1) − a_w(u0)|, so R_{m,n+1}(u) ≤ R_{m,n}(u). ∎

### A.2 Proof of Theorem 2

*Step 1: Σ F_n < ∞.* Fix q with limsup_m T_{⌈αm⌉,m,km} < q < α/k and m₀ with T_{⌈αm⌉,m,km} ≤ q for m ≥ m₀. Lemma 1 with h = ⌈αm⌉, n = km and monotonicity of F give Σ_{i=0}^{k−1} F_{km+i} ≤ kF_{km} ≤ kq F_{⌈αm⌉}. Since F is nonincreasing and #{m ≥ 1 : ⌈αm⌉ ≤ j} ≤ j/α for every j, summation by parts gives Σ_{m=1}^{M} F_{⌈αm⌉} ≤ α⁻¹ Σ_{j=1}^{⌈αM⌉} F_j. With S_N = Σ_{n≤N} F_n and N = kM + k − 1 ≥ ⌈αM⌉,

  S_N − S_{km₀−1} ≤ (kq/α)·S_N,

and kq/α < 1, so S_N is bounded.

*Step 2: odd cylinder functions.* Let f depend on a consecutive letters, ‖f‖ ≤ 1, and f∘C = −f. Then S_f(W_m(u0)) = −S_f(W_m(u1)). The proof of Lemma 1 goes through with S_f in place of d, with an additive error: when W_n(w) is cut into depth-m tiles, at most a − 1 windows cross each join, and there are at most 2^{m+1}3^{n−m} joins in all, so after normalisation

  M_n(f) ≤ T_{h,m,n} M_h(f) + C_a‖f‖(λ^{−m} + λ^{−h}).

Also M_{j+1}(f) ≤ M_j(f) + C_a‖f‖λ^{−j} by (2.1). So M′_j = M_j(f) + C″_a‖f‖λ^{−j} is nonincreasing, and M_{km+i} ≤ M′_{km} for 0 ≤ i < k. Step 1 applied to M′ (the added series is finite) gives Σ_n M_n(f) ≤ C′_a‖f‖, with C′_a depending on a and on the rate in (2.2) only.

*Step 3: centred cylinder functions.* Let f be a function of a letters with ν(f) = 0, where ν = ν_sym is the limit of the averages ν_n f = (2·3ⁿ)⁻¹ Σ_y S_f(W_n(y)) (|ν_{n+1}f − ν_nf| ≤ C_a‖f‖λ^{−n} by (2.1); the limit is the shift-invariant law obtained by sampling positions in the whole fair population, which is ν_sym, because under ν_sym the depth-n type of the origin has law L_n(y)/(2·3ⁿ) with uniform offset). For an infinite parent word y with first letter y₀, let E_ε y be its alternating expansion with first colour ε and put

  (ℛf)(y) = (2λ)⁻¹ Σ_{ε=1,2} Σ_{i=0}^{y₀−1} f(S^i E_ε y).

ℛf depends on at most a parent letters and ℛf = ℛf_e, where f_o = (f − f∘C)/2 and f_e = f − f_o. Since f_e is complement-even, Σ_{windows in E_ε w} f_e = λ·S_{ℛf}(w) up to the windows meeting the a − 1 last parent runs. W_n(c; b₁, …, b_n) is an expansion of W_{n−1}(c; b₁, …, b_{n−1}), the depth-n types cover the depth-(n−1) types twice, and 2λ/3 = 1, so

  M_n(f) ≤ M_n(f_o) + M_{n−1}(ℛf) + C_a‖f‖λ^{−n}  (n ≥ 1).  (A.1)

Iterates of ℛ average f over the sites descended from y₀ after j fair lifts, divided by λ^j: moving the start to an intermediate descendant only permutes the remaining fair phases (triangularity), after one lift there are y₀ letters of fair colour, and at each of them the remaining phases have uniform conditional law. Omitting the windows that leave the depth-(j−1) tiles costs O_a(λ^{−j}). Hence, uniformly in y,

  ℛ^j f(y) = (y₀/λ)·ν(f) + O_a(‖f‖λ^{−j}),  j ≥ 1.

**This is where ν(f) = 0 is used**: it makes ‖ℛ^j f‖ = O_a(‖f‖λ^{−j}) summable. Iterating (A.1) n times,

  M_n(f) ≤ Σ_{j=0}^{n−1} M_{n−j}((ℛ^j f)_o) + M₀(ℛ^n f) + Σ_{j<n} C_a‖ℛ^j f‖λ^{−(n−j)}.

Summing over n with Step 2 applied to the odd functions (ℛ^j f)_o (all functions of a letters) gives Σ_n M_n(f) ≤ C Σ_j ‖ℛ^j f‖ + C Σ_n nλ^{−n} < ∞.

*Step 4: ergodicity.* A window of H consecutive sites in a much larger tile consists of whole depth-m tiles, at most a − 1 windows across each join, and two end pieces of length ≤ 2^m. Averaging over the position of the window under ν, each whole tile is counted at most H times, and tile starts of type y have density (2·3^m)⁻¹ per site, so

  E_ν |H⁻¹ Σ_{i<H} f∘S^i| ≤ M_m(f) + C_a‖f‖(λ^{−m} + 2^m/H).  (A.2)

Let H → ∞ and then m → ∞ (along any sequence with M_m(f) → 0): E_ν[f | 𝓘] = 0 for every centred cylinder function f, so E_ν[g | 𝓘] = ν(g) for every cylinder g and, by approximation, every invariant set has measure 0 or 1. ∎

Remark (a) after Theorem 2 is (A.2) with liminf in place of lim.

### A.3 The reversal identity

**Lemma A.2.** (JB)² = 1, and W(JBy) = W(y)^rev for every type y. Moreover the list of depth-m constituents of W_n(JBy) is the reversed list of the images under JB of the depth-m constituents of W_n(y).

*Proof.* *J g_c J = g_c^{−1}*, by induction on the length: J g_c J(b, t) = (1 − b, J g_{2−b}^c J t) = (1 − b, g_{2−b}^{−c} t) = g_c^{−1}(b, t). Hence (JB)² = 1, that is, BJB = J. *Reversal*, by induction on the depth. Let y′ be the type of the first child of y; the second child, if the seed is 2, is By′. If the seed is 1, the first child of JBy is JBy′, and W(y)^rev = W(y′)^rev = W(JBy′) = W(JBy). If the seed is 2, the first child of JBy is JB²y′ and the second is BJB²y′ = JBy′, so W(JBy) = W(JB²y′)W(JBy′) = W(By′)^rev W(y′)^rev = (W(y′)W(By′))^rev = W(y)^rev. *[Not in the refereed version:* in both cases the children of JBy are the images under JB of the children of y, in reversed order; iterating n − m times gives the last statement.*]* ∎

### A.4 Proof of Proposition 10

Under ν the digits are independent, and y_{m+1} is 1y_m, 2y_m or 2B⁻¹y_m according as d_m = A, B or C [SH, Prop. 3.1]. So (y_m)_m is a Markov chain with ν(y_n = w | y_m = v) = a_w(v)/3^{n−m} = k_{m,n}(v, w), and (y_m, offset) is uniform on its 2·3^m values and a function of (c₀; d₀, …, d_{m−1}). Put 𝒢_m = σ(y_m, d_m, d_{m+1}, …) and let 𝓘 be the σ-field of S-invariant Borel sets.

**Lemma A.3.** ∩_m 𝒢_m = 𝓘 mod ν.

*Proof.* By (I3) the digits determine x ν-a.s. Points with the same (y_m, d_m, d_{m+1}, …) differ only in the position of the origin inside the depth-m tile, that is, by a shift S^j; so every A ∈ 𝓘 is 𝒢_m-measurable mod ν, for every m. Conversely, if A ∈ ∩𝒢_m write 1_A = φ_m(y_m, d_{≥m}) ν-a.s. If x and Sx lie in the same depth-m tile they have the same (y_m, d_{≥m}). Since ν is S-invariant, ν(A Δ S⁻¹A) ≤ ν(the origin is the last site of its depth-m tile) ≤ 2(3/4)^m by (I3). Letting m → ∞, A is invariant mod ν. ∎

*Proof of Proposition 10.* Monotonicity in n: k_{m,n+1}(v, ·) = k_{m,n}(v, ·)·k_{n,n+1}, and total variation does not increase under a common kernel. Monotonicity in m: since L_n∘ρ_t = L_n and a_w(ρ_t v) = a_{ρ_t w}(v) (Lemma A.2), T^R_{m,n} = E_{w∼Λ_n} TV(π^w_m, π^{ρ_t w}_m), where π^w_m is the law of the depth-m constituent at a uniform site of W_n(w). For m ≤ m′ the depth-m constituent at a site is the same function of the depth-m′ constituent and the uniform position inside it for both w and ρ_t w, so the total variation can only decrease from m′ to m.

By the Markov property, TV(k_{m,n}(v, ·), k_{m,n}(v′, ·)) is the total variation between ν(· | y_m = v) and ν(· | y_m = v′) on 𝒢_n. On decreasing σ-fields it decreases to the total variation on the intersection (reverse martingale convergence for dP/d(P+Q)), which is 𝓘 by Lemma A.3. On 𝓘 the density of ν(· | y_m = v) with respect to ν is ξ ↦ ξ(y_m = v)/Λ_m(v), and ξ(y_m = ρ_t v) = (Rξ)(y_m = v). Summing over v with weights Λ_m(v),

  T^R_m = ∫ ½ Σ_v |ξ(y_m = v) − (Rξ)(y_m = v)| dρ(ξ) = ∫ TV(ξ|_{𝒞_m}, Rξ|_{𝒞_m}) dρ(ξ),

where 𝒞_m is the σ-field of the depth-m digit cylinders (the offset is uniform given the type under every invariant law, (I3)). By (I3) the digits determine the point under every invariant law (the probability of a depth-m boundary within r of the origin is at most 2r(3/4)^m), so 𝒞_m increases to the Borel field ξ-a.s. and the integrand increases to 1 if Rξ ≠ ξ and is 0 otherwise. Corollary 7 gives ρ{Rξ ≠ ξ} ∈ {0, 1}, equal to 0 exactly when ν is ergodic. Since inf_n T^R_{m,n} = T^R_m, (2.5) holds iff T^R_m = 0 for all m iff ν is ergodic. ∎

---

## Appendix B. Proofs for Section 3

Inputs: (I3), (I4), (I5), and the facts that every μ ∈ L is an invariant law on X, that a word of positive μ-mass for some μ ∈ L occurs in K, and that ν gives positive mass to every typed key (so the word of a key's tile, together with a recognition collar as in (I3), is a smooth word).

### B.1 Theorem 11

**Lemma B.1 (anchor; known in substance, see the introduction).** (Dek) holds if and only if the key (2; 1, …, 1, 0) (h ones) occurs at a cut of K for unboundedly many h.

*Proof.* P(1) = 1 and c(1) = 2, so cut 1 has key (2; 1, 1, …) and its h-tile is [1, u_h), with word K[1, u_h) := K₂ ⋯ K_{u_h}. A cut with key (2; 1^h, 0) has the same h-tile word, starting at a cut of the other parity. Hence, for unboundedly many h, every factor of the tail K₂K₃⋯ (being a factor of K[1, u_h) for large h) occurs starting at cuts of both parities. A word starting at cut j is expanded by self-reading into its alternating expansion with first colour 1 + (j mod 2), starting at P(j) ≥ j; so both alternating expansions of every tail factor are tail factors. Starting from the letters and inducting on the depth, every tile word W_h(c; b) is a factor of K, and (I5) gives (Dek). Conversely, under (Dek) the tile word of (2; 1^h, 0) with a collar, extended to the left beyond the recognition radius, is a smooth word, hence a factor of K, and local recognition shows that the key occurs. ∎

*Proof of Theorem 11.* **Not (ii) ⟹ m*_d = 0 for every d ≥ H (some H).** Suppose μ ∈ L does not have full smooth support. By (I5) some typed key has zero start intensity under μ; let H be the least height of such a key (u, b), with u its masked prefix. H ≥ 1, since both letters have positive mass under every invariant law on X. By minimality u has positive start intensity under every law of L, in particular under Dμ ∈ L (I4). Fix d ≥ H. Partition the u-starts of the preceding row by the containing (d−1)-tile type t and offset; no u-tile straddles a (d−1)-tile boundary (nesting, (I3)). Choose a cell of positive Dμ-intensity. Every copy of t contains u at that offset, and the final phase of that u-subtile is the hidden bit of t plus a parity fixed by the offset. So exactly one lift (t, β*) contains (u, b) there, and it has zero μ-intensity. Along rows r_j with uniform site law → μ, the preceding rows converge to Dμ (I4), so c_t/N_{r_j−1} has a positive liminf while the number of copies of the lift β* divided by N_{r_j} tends to 0. Since every switch involves a copy of each lift and each copy is in at most two switches, s_t ≤ 2 min(c_{t,0}, c_{t,1}), so s_t/c_t → 0 and m*_d = 0. This proves (i) ⟹ (ii).

**(ii) ⟹ (iii), (iv).** Fix d and a masked type t. Both lifts of t are keys, and their tiles with collars are smooth words (positive ν-mass); by (ii) they have positive mass under every μ ∈ L, so both lifts occur in K. Hence somewhere in K two consecutive copies of t have opposite lifts. A smooth window word covering both tiles, with collars for every intermediate cut, fixes all records inside it by local recognition; so each occurrence certifies a switched consecutive pair. By (ii) this word has positive mass under every μ ∈ L, and by compactness of L and continuity of cylinder masses the minimum δ_t over L is positive. Distinct occurrences in row r give distinct switched edges, so s_t ≥ δ_t N_r − o(N_r) while c_t ≤ N_r. As there are finitely many t, m*_d > 0. The same count gives (iv).

(iii) ⟹ (i) is trivial. **(iv) ⟹ (ii):** a switch for t_h means that both lifts of (2; 1^h) occur; the lift of cut 1 has hidden bit 1, so (2; 1^h, 0) occurs, for unboundedly many h, and Lemma B.1 gives (Dek). Every smooth word w is then a factor of K[1, u_h) for large h. Every copy of t_h in I_{r−1} spells K[1, u_h), the copies are disjoint, and there are at least s_{t_h}/2 of them; so the frequency of w in row r − 1 is at least c > 0 for all large r, and w has positive mass under every row limit. Finally (ii) implies (Dek) because a word of positive mass under a row limit occurs in K. ∎

### B.2 Theorem 12 and the walk bounds

*F ≤ q:* take g_A = a_A; then the sign condition for an edge reads z_i = z_j, since z_i = a_{A(i)}σ_i. *V_{d+k} ≤ (1 − F/2)V_d:* let b_A be the true mean of A and g_A = a_A·sign(b_A) (sign(0) = 1). If an edge (i, j) is violated then z_i·sign(b_A) ≠ z_j·sign(b_B); since z_i y_i = x_t = z_j y_j, at least one endpoint, say i, has y_i ≠ 0 of sign opposite to b_{A(i)}, and then ℓ_i(y_i − b_A)² ≥ ℓ_i y_i² = w_i. Negative loops are covered by the same argument. Each child is incident to at most two edges, so WF ≤ 2Σ_i ℓ_i(y_i − b_{A(i)})² = 2N_r(V_d − V_{d+k}) (conditional averaging). This holds even if all children of a parent have zero charge.

*(3.4):* V is nonincreasing in d and V₁ ≤ 1; along a packing of disjoint [d, d+k) ⊂ [1, H), multiplying (3.3) gives V_H ≤ ∏(1 − F/2) ≤ e^{−B_r/2}, and (3.1) with d = H gives (3.4). *(3.5):* for fixed k, the intervals [d, d+k) with d in one residue class mod k are disjoint, and the best class carries at least 1/k of the sum; so B_r → ∞. Also 2^{H_r}/N_r → 0 because N_r ≥ (2/3)(4/3)^r and 2^{1/4} < 4/3. Hence D_r → 0; summing the complete rows and the last partial row, K has density 1/2. The quantifier statement follows because liminf_r Σ_{d≤D} F ≥ Σ_{d≤D} liminf_r F for each D.

*Monotonicity in k, and k = r − d:* signs g′ on the larger parents A′ induce signs g_A = g′_{A′}·(−1)^{offset of A in A′} on the smaller ones with the same violated edges; for k = r − d there is one parent.

*Walk bounds.* T is reversible for π (each half-edge carries π-mass w_i/(2W)) and dominated entrywise by a stochastic matrix, so its spectrum lies in [−1, 1]. For real f,

  Σ_A π_A η_n(A) f_A² ≤ ⟨f, (I − T^n)f⟩_π ≤ n⟨f, (I − T)f⟩_π,  ⟨f, (I − T)f⟩_π = Σ_edges w_i(f_A − τf_B)²/(2W).  (B.1)

The first inequality is 2|f_Af_B| ≤ f_A² + f_B² with π_A|(T^n)_{AB}| = π_B|(T^n)_{BA}|; the second is 1 − x^n ≤ n(1 − x) on [−1, 1]. For f = g the minimising signs of (3.2), (B.1) gives R_n ≤ 2nF. For even n, Jensen on the spectral measure gives (1 − 2F)^n = ⟨g, Tg⟩^n ≤ ⟨g, T^n g⟩ ≤ 1 − R_n. The consequence for the density of K follows from R_n ≤ 2nF and (3.5) applied depth by depth.

### B.3 Theorem 13

The conjugation by a_A in §3.1 is used with a_A = z_A for the parents: the sign of the preceding-row left cut of a (d+k)-tile is its true last sign.

*First inequality.* Use g_A = p_{d+k, t(A)} in (3.2). With a_A = z_A, an edge (i, j) is violated only if s_i ≠ s_{A(i)} or s_j ≠ s_{A(j)}, because p_{d,t} is common to the two copies of t. Each child pays its vertical cost for at most two edges.

*Second inequality.* Take p_{j,t} = sign(x_{j,t}) (sign(0) = 1), which respects the identifications at shared ages. If s_i ≠ s_A, either the child has zero charge or y_i lies on the wrong side of the parent mean b_A (possibly b_A = 0); so the vertical cost is at most ℓ_i(y_i − b_A)², and at age d the vertical costs sum to at most N_r(V_d − V_{d+k}). If s_A ≠ s_B, let S be the shorter parent and m = |S|. The means have opposite signs or one vanishes, so m(b_A − b_B)² ≥ |S|b_S², and the unscaled boundary cost is at most min(M_A, M_B) ≤ M_S ≤ m(b_A − b_B)² + (M_S − |S|b_S²); the second term is the variance loss inside S, paid at most twice per age. So the vertical costs and these variance losses together cost at most 3k·N_r after summing over d (each loss telescopes over k consecutive ages).

It remains to bound Σ ρ·m(b_A − b_B)² over the boundaries. On the terminal row with counting measure let ψ_{AB} = √m(1_A/|A| − 1_B/|B|) and let f be the ±1 letter field; then ⟨f, ψ_{AB}⟩² = m(b_A − b_B)². Fix u, and keep at most one appearance per physical boundary and scale s. At a given s the kept boundaries are at least 2^s apart (in the finer of the two nested partitions both boundaries occur, and the tile at the finer boundary toward the other has length ≥ 2^s). Each ψ has zero sum, support radius < 2^{s+u+1}, sup norm ≤ 2^{−s/2} and ℓ¹ norm ≤ 2√2·2^{s/2}. For ψ at scale s and φ at scale t, |⟨ψ, φ⟩| ≤ 2√2·2^{−|s−t|/2}; if t < s, the support of φ must contain one of the three endpoints of ψ's intervals in its interior (ψ is constant on A, on B and outside A ∪ B, and φ has zero sum), which allows at most 12·2^u centres; if t ≥ s the supports must meet, which allows at most 9·2^u centres. The absolute Gram row sums are therefore at most 2√2·2^u(12Σ_{j≥1}2^{−j/2} + 9Σ_{j≥0}2^{−j/2}) < 250·2^u. So the Gram matrix has norm < 250·2^u and Σ⟨f, ψ⟩² < 250·2^u·‖f‖² = 250·2^u·N_r. Average over the selections, taking appearance h with probability 1/[h(h+1)] (and nothing with the remaining probability), and sum with the factors 2^{−2u}: the total is at most 500N_r.

Dividing by W = N_rV_d at each age and using V_d ≥ [D_r − 2^H/N_r]_+² for d ≤ H (from (3.1)) gives the second inequality of (3.6). Minimising separately at each depth gives a smaller score satisfying both inequalities. ∎

*Periodic illustration* (one depth). In the periodic hierarchy (d = 4, k = 2) the eight masked types per period are distinct and the preceding-row period, 27, is odd, so every return switches, while relative offsets repeat and F = 0. The four parent masses in a period are 10/9, 1/3, 1, 14/45. A zero-cost assignment for the vertical links and for (3.2) would force s to be constant across all parents and all positive children, which is impossible across a switched pair; since the pattern repeats up to complementation and ρ is bounded below at a fixed number of tested levels, the depth-4 summand of Z is at least a fixed positive amount per pair of consecutive periods.

### B.4 Theorem 14 and Corollary 15

*Proof of Theorem 14.* Fix d and put h = d − 1. If η_n(A) > 0, two walks of length n from A with the same end and opposite signs give a closed walk at A of length ≤ 2n with negative sign product (positive holds can be removed). At a return edge the masked type, hence the phase prefix of length h, is the same at both ends. Inside a parent with at most 2^k children, moving between children is a word of length ≤ 2^k − 1 in the crossing maps g₁, g₂ and their inverses, and its change of the next bit is the parity of the intervening preceding-row length. Start at any child of A, move internally to the first departure, replace each return by the identity on phase strings, move internally from each arrival to the next departure, and finally back to the starting child. The resulting word v has length ≤ (2n + 2)(2^k − 1); it fixes the first h bits and flips bit h (counting from 0), because the g_c are binary tree automorphisms whose XOR increment in bit h does not depend on bit h, and the XOR around the walk is the product of the edge signs. The initial and final internal moves make this hold for *every* child of A, so all of A's length mass is covered.

For a fixed word v and an infinite phase string x, let E_d(v) be the event that v fixes the first d − 1 bits of x and changes bit d. For fixed v these events are disjoint in d. Under ν_sym the law of the masked type of the depth-d tile at a site is p_d(c, x) = ℓ_d(c, x)/3^d, and these laws are the marginals of one probability on a seed and an infinite phase string (the two next lengths sum to 3ℓ_d, since the two words to expand are complements). Under genericity of K for ν, the depth-d masked-type site law on whole rows tends to p_d (subtract prefixes; N_r is comparable to u_r). For fixed d only finitely many words of length ≤ (2n + 2)(2^k − 1) exist, and the whole length mass with η_n > 0 is at most the p_d-mass of the union of the E_d(v). Take limsup_r and sum over d: each word is charged at most 1. Since η_n ≤ 1, this bounds Σ_d limsup_r R^len_{r,d,k}(n). The same holds for bounded n_d. ∎

*Proof of Corollary 15.* Let f be a bounded local odd observable, |f| ≤ 1, set to zero at sites whose reading window crosses a j-tile boundary. For d ≥ j its average on a d-tile of masked type t is z_i x_t for some x_t (flipping the last phase complements the tile and preserves the lower boundaries). Let V^f_d be the length-weighted mean of the squared d-tile averages, and b_A the parent averages. With f_A = a_A b_A in (B.1), (f_A − τf_B)² = (z_ib_A − z_jb_B)² ≤ 2[(b_A − y_i)² + (b_B − y_j)²] since z_iy_i = z_jy_j, and each child is incident to at most two edges, so

  Σ_A π_A η_n(A) b_A² ≤ 2n(V^f_d − V^f_{d+k}).  (B.2)

Let μ ∈ L be the limit along rows r_l. If lim_d lim_l V^f_d(r_l) > α (the limits exist by monotonicity in d and compactness; pass to a subsequence), then for each fixed d, V^f_{d+k} > α for large l, and u_A = (α/V^f_{d+k})b_A² is admissible in J(α), so J_{r_l,d}(α) ≤ Σ π η_{n_d} b². Dividing (B.2) by n_d and summing over d ≤ D gives Σ_{d≤D} J_{r_l,d}(α)/n_d ≤ 2k, so Σ_d liminf_r J_{r,d}(α)/n_d ≤ 2k, contradicting (3.7). Hence the limiting energy is 0. Nested tiles grow on both sides almost surely (I3), so by the ergodic theorem the limiting energy is ∫(ξ f)² dρ_μ(ξ) over the ergodic decomposition ρ_μ of μ. Letting j → ∞ (vanishing boundary intensity) and using a countable family of cylinder functions, almost every component of every μ ∈ L is symmetric. (I4) gives G. The second assertion is Theorem 14: under G, J_{r,d}(α) ≤ R^len_{r,d,k}(n_d), and bounded n_d make Σ_d limsup_r J/n_d finite. ∎

---

## References

Published notes (Johnny Paglino, kolakoski-results):
- [DZ] "A zero-one law for opposite-parity repeats, and Dekking's conjecture", results/structure/dekking-zero-one/NOTE.md. Lemma 0.3, Corollary 0.4.
- [FG] "Four guesses for three phase bits: a zero-or-one-half dichotomy for the Kolakoski sequence", results/density/four-guess-dichotomy/NOTE.md. §0, Lemmas 1.1, 1.2, 1.5, Corollary 1.7.
- [IG] "An information gap for the symmetric Kolakoski-type measure, and the exact rate of reverse branch entropy", results/entropy/information-gap/NOTE.md.
- [OM] "If the Kolakoski sequence misses a phase type, every ergodic law or its derivative has a parity marker", results/structure/omission-markers/NOTE.md. Corollary 0.3.
- [SH] "The smooth Kolakoski hull: a discrepancy–irreversibility involution, an exact discrepancy transfer, and the invariant measures", results/structure/smooth-hull/NOTE.md. §0, Propositions 1.1, 1.3, 3.1, Theorems 1.6, 3.3–3.5.

Literature:
- [De] F. M. Dekking, What is the long range order in the Kolakoski sequence?, Report 95-100, TU Delft, 1995; in: The Mathematics of Long-Range Aperiodic Order, NATO ASI Ser. C 489, Kluwer, 1997, 115–125.
- [Ke] M. Keane, Ergodic theory and subshifts of finite type, in: Ergodic Theory, Symbolic Dynamics and Hyperbolic Spaces (T. Bedford, M. Keane, C. Series, eds.), Oxford Univ. Press, 1991, 35–70.
