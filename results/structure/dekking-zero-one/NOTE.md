# A zero-one law for opposite-parity repeats, and Dekking's conjecture

**Author:** Johnny Paglino

**Abstract.** Let X be the two-sided smooth hull over {1, 2} (the full Kolakoski shift) and Δ the pointed run-length derivative. Expand a single letter 2 repeatedly, choosing at each level which colour the new runs start with, and follow a path of descendants. Score a level when the centred block of radius M around the path occurs elsewhere in the same row at a position of the opposite parity, and count adjacent pairs of scored levels. Let Γ be the best density of such pairs that can be guaranteed against every choice of colours, in the limit of large radius. It was known in unpublished form that Γ > 0 would prove Dekking's conjecture that the Kolakoski sequence K contains every smooth word. We prove:

1. **Zero-one law (Theorem 1).** Γ is 0 or 1. Γ = 1 holds exactly when the only probability measure on the space of subshifts of X that is invariant under Y ↦ ΔY is the point mass at X (alternative I); equivalently, every Δ-invariant probability on X is carried by points with dense orbit. Otherwise a single infinite colour string defeats every radius at once.
2. **Where this sits.** Alternative I is implied by Dekking's minimality conjecture for X and implies Dekking's conjecture, and also that every Δ-periodic two-sided smooth word contains every smooth word. *It is a priori stronger than Dekking's conjecture*: no reverse implication is known (Corollary 1.1).
3. **One marker per scale (Theorem 2).** An explicit sequence of smooth words U_h, with no optimisation over paths, satisfies Γ = lim_h d(U_h), where d(U) is the worst-case fraction of expansion levels containing U. So it suffices for Dekking's conjecture to show, for arbitrarily large h, that U_h occurs in at least half the rows of every long enough expansion of a 2. A version with a Parikh-type rank, and an exact finite-graph form, are also given.
4. **Small radii (Theorem 3).** For radius M ≤ 4 the guaranteed score is at least n − 84 at height n ≥ 84 (computer-assisted: two exact graph identities).
5. **A second criterion (Theorem 4).** Let F_n(R) be the largest number of visits to one n-bit phase made by a smooth word of length at most R. If liminf_n log₂F_n(2ⁿ)/n < ½, then Dekking's conjecture holds. The proof uses the same minimising histories as Theorem 1.

Version 2 adds §9, *Complexity and periodic obstructions*:

6. **A complexity gap (Theorem 5).** Under alternative II some minimal subshift of X has, together with all its derivatives, at most s^{1.9884+o(1)} factors of length s (at most s^{1.8549+o(1)} with a published letter-frequency bound), while X has at least s^{2.515}. Hence alternative I is equivalent to a finite test with no prescribed word: for arbitrarily large s, every long enough stack of derivatives has at least half of its rows with s² distinct factors of length s.
7. **A complexity criterion (Theorem 6).** Let κ_min(n) be the least number of depth-n typed keys of a point of X, and p_min(ℓ) the least number of length-ℓ factors of a point of X. If κ_min(n) > 2^{(½+δ)n} for infinitely many n, Dekking's conjecture holds. This hypothesis follows from that of Theorem 4, and from limsup log p_min(ℓ)/log ℓ > θ* = 1.85513…; and limsup log p_min(ℓ)/log ℓ > 1.85487 already implies alternative I (both thresholds use a published letter-frequency bound).
8. **Periodic obstructions (Theorem 7, Propositions 9.1–9.3).** X contains a linearly recurrent point if and only if a finite cyclic graph condition holds, if and only if X has a proper linearly recurrent Δ-periodic subshift; each would give alternative II and an unbalanced invariant measure. Δ is topologically mixing on X. If every shift-invariant probability on X has mean letter 3/2, then X has no proper minimal Δ-periodic subshift at all; and a minimal Δ-periodic cycle is linearly recurrent if and only if it has no free step, if and only if it has linear complexity.
9. **A minimality criterion (Theorem 8).** X is minimal if and only if no minimal subshift of X has a continuous eigenvalue −1.

None of these settles Dekking's conjecture, and we do not know whether Γ is 0 or 1.

**Status.** Every theorem is proved here. Theorems 1–3, Corollary 1.1 and Proposition 6.1 were refereed blind by one independent referee, and Propositions 2.1–2.2 by two; the minimising-history lemma (§3) and Theorem 4 were refereed blind twice (once in an earlier form, once in the form used here); no step was found wrong and no gap was found. All referee repairs are applied, in particular: the passage from positive mass to full mass by ergodicity (§4.1, §4.4); the scope of the uniform forcing statement (§3, (v)); the up-front statement that alternative I is stronger than Dekking's conjecture (abstract and Corollary 1.1); Dekking's exact convention for finite derivatives (§0.1); the trimming loss and margins in §7. The tile-embedding lemma (Lemma 0.3), which earlier versions of this argument used as an unproved input, is proved here; the proof was written and checked by the second referee of Theorem 4. The two descriptions of the minimising history (for X in Theorem 1, for K's hull in Theorem 4) come from two refereed write-ups of one argument; joining text is marked. Text added for readability that no referee saw is marked *[Not in the refereed version]*. `check.sh` reruns the computations.

**Status of version 2 (§9).** Theorem 5, Theorem 7, Propositions 9.1–9.3 and the proof of Theorem 8 given here come from one write-up, refereed blind once; Theorem 6, its computation (Appendix C) and a second proof of Theorem 8 come from an independent write-up, refereed blind once. No step was found wrong and no gap was found in a stated result. Repairs applied: the order of quantifiers, the single fixed history and the backward genericity in Lemma 9.5; the margin induction for the markers in §9.7; the output bits included in the graph count J(C₀); the order of the hypotheses in Theorem 6 (Theorem 4's hypothesis ⟹ (P) ⟸ (C), not "(C) is weaker"); the inputs of the second proof of Theorem 8 named exactly; and, on a referee's recommendation, the band form of Theorem 5(b), which upgrades the conclusion of Theorem 6 to alternative I. The two write-ups overlap in Theorem 8 and in Theorem 5(b) ⊇ Theorem 6; both are credited.

**Disclosure.** Developed with the assistance of AI research tools; all proofs were checked by independent blind review and all computations rerun.

**Prior art.**
- *Dekking's conjectures.* Dekking conjectured that every smooth (C^∞) word occurs in K [De95], and, for the full Kolakoski shift X, that it is minimal and uniquely ergodic: "Dekking conjectured that the spaces X and Σ are strictly ergodic; namely, minimal and uniquely ergodic" [MWW, p. 1]. Mitchell, Walton and Whittaker call minimality "a crucial barrier" and note that even topological transitivity of X is open; they prove that X is chain mixing [MWW, p. 1–2, Theorem A]. Cassaigne and Henry conjecture that over mixed alphabets every smooth sequence contains every smooth word [CH, Conjecture 1.16]; this implies minimality of X. Henry's thesis states the same conjecture and says of it: "Nothing is known about this conjecture" [He, p. 89, Conjecture 7.0.1]; the thesis does not consider the two-sided hull or its minimality. Cassaigne and Henry also show that if K is uniformly recurrent and omits a smooth word then K is linearly recurrent and morphic [CH, Theorem 1.40(ii)].
- *Same-parity alphabets.* There the analogue of alternative II holds, so the zero-one law is decided by the parity of the alphabet. Over {1, 3}, the smooth sequence E((13)^ω) is fixed by D² [He, Prop. 6.1.12], uniformly recurrent [He, Cor. 8.1.4] and misses the smooth word 33 [He, Ex. 7.1.7], so its orbit closure is a proper minimal subshift Y with Δ²Y ⊆ Y; every smooth sequence over a same-parity alphabet is uniformly recurrent [He, Theorem 8.1.5]. Jamet, Marcovici, Poirier and de la Rue split the {1, 3} smooth hull into subshifts X_τ indexed by the type sequence of the derivatives [JMPR, Definition 2.11, Proposition 2.14]; a constant τ gives a proper subshift mapped into itself by the derivative.
- *Lifting both parities.* The step "a word that occurs at both parities in the derivative gives both the word and its complement upstairs" (used in §4.3 and §4.4) is, for one-sided smooth sequences, Henry's Lemma 8.2.2(iii), with a bounded-gap version in Lemma 8.2.2(v) [He, p. 111].
- *Minimality of S-adic systems.* X carries an S-adic-type structure: the derivative is conjugate to a shift on codings by staggered substitutions [MWW, Prop. 3.1]. For S-adic words, minimality is equivalent to a weak primitivity of the directive sequence [BD, Theorem 5.2]. Alternative I is a density version of such a primitivity condition, required against every directive sequence (Remark 1.2); we know no S-adic result of this measure-theoretic kind.
- *Smooth words and their factors.* L(X) is the set of smooth words [MWW, Lemma 2.3], [CH, Theorem 1.30] (one-sided). The proof of the tile-embedding lemma (Lemma 0.3) is the usual induction on height used there; we found the tile form (a factor of an expansion of one letter, for prescribed colours) stated nowhere.
- *Own earlier work.* The rank and the key-forcing lemma are from our note [OM]. The opposite-parity score, Γ and its finite-height form (§2) are from the author's unpublished work and are proved here in full.
- *Complexity and recurrence (§9).* The factor complexity of smooth words is Ω(n^{2.7095}) and O(n^{2.7095+0.00023}) [CH, Thm 1.31, Cor. 1.38]; Theorem 5(a) is a weaker self-contained bound. The band (9.0) is from the letter-frequency bound [CH, Prop. 5.1]. Cassaigne and Henry prove that if K is uniformly recurrent and omits a smooth word, then K is linearly recurrent and morphic [CH, Thm 1.40(ii)]; Theorem 7 and Proposition 9.3 are statements of this kind for arbitrary points and minimal subshifts of X. Over same-parity alphabets the Δ-periodic smooth sequences are linearly recurrent and every smooth sequence has linear complexity [He, Cor. 8.1.4, Thm 8.1.6]; the {1, 3} contrast in Remark 9.1 is from Henry's thesis. The proof of Theorem 8 is the two-sided form of Henry's induction on word length with the both-parity lifting [He, Lemma 8.2.2, proof of Thm 8.1.5]. Mitchell, Walton and Whittaker prove chain mixing of (X, S) [MWW, Theorem A]; we found no statement about mixing of Δ.
- **New, to our knowledge:** Theorem 1 and Corollary 1.1, Theorem 2, Theorem 3, Theorem 4 and Proposition 6.1; in version 2, Theorems 5–8 and Propositions 9.1–9.3 (for version 2 we rechecked our reading notes on [CH], [He], [MWW] and [JMPR]; no new search was run). Searches: arXiv API (all fields "kolakoski", newest 60; "smooth words"; S-adic minimality), the full texts of [MWW] v2, [CH] v6, [JMPR], [He], [BD], and our reading notes on the sources in the references.

---

## 0. Setting

### 0.1 Words, smooth words, the hull

Words are over {1, 2}; C is the complement 1 ↔ 2. For a finite word w with run lengths r₁, …, r_m (all at most 2) the **finite derivative** D(w) is defined by Dekking's convention: D(ε) = ε; if m = 1 then D(w) = 2 when r₁ = 2 and D(w) = ε when r₁ = 1; if m ≥ 2 then D(w) = (r₁, …, r_m) with r₁ deleted if r₁ = 1 and r_m deleted if r_m = 1. A word is **smooth** if D^k(w) is defined (all runs of length at most 2) for every k. (Deleting both boundary runs regardless of their length gives a strictly larger class, 20 words of length 6 instead of 18, for which Dekking's conjecture is false.) Factors of K are smooth [De95]. **Dekking's conjecture** is that every smooth word is a factor of K.

X is the set of x ∈ {1, 2}^ℤ all of whose finite factors are smooth (the two-sided smooth hull, or full Kolakoski shift); L(X) is the set of smooth words [MWW, Lemma 2.3]. S is the left shift. Every point of X has runs of length 1 or 2 and contains both letters. X_K ⊆ X is the set of points all of whose factors occur in K; L(X_K) ⊆ L(K) [OM, §0].

The **pointed derivative** Δx is the sequence of run lengths of x, with the run containing position 0 given index 0. Δ maps X into X and X_K into X_K, is uniformly continuous (Δx on [−r, r] depends on x on [−2r−3, 2r+3)), and maps the S-orbit of x onto the S-orbit of Δx.

**Expansions.** For z ∈ X and b ∈ {0, 1}, E_b z places runs of lengths z_k (k ∈ ℤ) consecutively with alternating colours, the run for z₀ starting at 0 with colour 1 + b. For finite words, E_a(v) (a ∈ {1, 2}) is the word with runs of lengths v₁, v₂, … and letters a, 3 − a, a, ….

**Lemma 0.1 (lifts).** For z, z′ ∈ X: Δz′ = z if and only if z′ = S^s E_b z for some b ∈ {0, 1} and 0 ≤ s < z₀. If CY = Y for a subshift Y, both E₀z and E₁z = C E₀z lie in Y whenever one does. Also E_b z ∈ X for z ∈ X, so ΔX = X.

*Proof.* The origin of S^s E_b z lies in the run for z₀, at offset s. Conversely shift z′ to the start of the run containing 0. The finite derivative of a factor of E_b z is a factor of z, so it is smooth. ∎

### 0.2 Tile words and the tile-embedding lemma

For a letter c and bits b = b₁…b_h put W₀(c) = c and W_h(c; b₁…b_h) = E_{1+b_h}(W_{h−1}(c; b₁…b_{h−1})) (the **tile word**). If the run of K with index i + 1 has length c = K_{i+1}, then K[P^h(i), P^h(i+1)) = W_h(c; i, P(i), …, P^{h−1}(i) mod 2), where P(i) = K₁ + … + K_i; the pair (c; b) is the **typed key** of depth h at cut i [OM, §0].

*Concatenation rule.* E_a(xvy) = E_a(x)·E_{a′}(v)·E_{a″}(y), where a′ is a flipped |x| times and a″ is a′ flipped |v| times. If x ≠ ε the last letter of E_a(x) is 3 − a′; if v ≠ ε the first letter of E_{a″}(y) is opposite to the last letter of E_{a′}(v).

**Lemma 0.2 (interior re-embedding).** If v is a factor of a tile word W_h(c; b), then for some a ∈ {0,1}^h the tile word W_{h+4}(2; 0000a) can be written x·W_h(c; b)·y with x, y nonempty.

*Proof.* W₄(2; 0000) = 12211 =: U. Let q = 1 if c = 2 and q = 3 if c = 1, so U[q] = c with 0 < q < 4. Put V₀ = U, I₀ = [q, q+1). Given V_{j−1}[s, e) = W_{j−1}(c; b₁…b_{j−1}) with s ≥ 1 and e < |V_{j−1}|, choose a_j ≡ b_j + s (mod 2) and V_j = E_{1+a_j}(V_{j−1}). By the concatenation rule the block expands starting with colour 1 + b_j, so to W_j(c; b₁…b_j), and the expansions of the nonempty words on either side are nonempty. After h steps V_h = W_{h+4}(2; 0000a₁…a_h). ∎

**Lemma 0.3 (tile embedding).** Every smooth word w is a factor of a tile word W_h(c; b) with h ≥ 4.

*Proof.* Induction on |w|; w = ε is trivial. If D(w) = ε and w ≠ ε, then w ∈ {1, 2, 12, 21}, each a factor of 12211 = W₄(2; 0000). Otherwise v := D(w) is smooth and |v| < |w| (|D(w)| ≤ m ≤ |w|, and m = |w| forces r₁ = 1 to be deleted). By induction and Lemma 0.2 there is a tile word T = W_h(c; b) = xvy with x, y nonempty. Let α be the first run of w if m ≥ 2 and it has length 1, and α = ε otherwise; β likewise at the end. The runs of w between α and β have lengths v and alternate; let γ be the letter of the first. So w = α·E_γ(v)·β, where α, if present, is the letter 3 − γ and β, if present, is opposite to the last letter of E_γ(v). Choose b′ with 1 + b′ flipped |x| times equal to γ. Then E_{1+b′}(T) = E(x)·E_γ(v)·E(y) = W_{h+1}(c; b, b′), with E(x) nonempty ending in 3 − γ and E(y) nonempty beginning with the letter opposite to the end of E_γ(v). So w is a factor of W_{h+1}(c; b, b′). ∎

**Corollary 0.4.** (a) *If K contains every typed key of every depth, then Dekking's conjecture holds.* (b) For every smooth w there is h₀ such that for every h ≥ h₀, w is a factor of W_h(2; b) for some b.

*Proof.* (a) If some smooth w is not in L(K), take W_h(c; b) ∋ w by Lemma 0.3; if (c; b) occurred at a cut i of K, the tile K[P^h(i), P^h(i+1)) would contain w. (b) By Lemma 0.3 and Lemma 0.2, w is a factor of some W_{h₀}(2; b). W_k(2; 1^k) begins with the letter 2 for every k (2 → 22 → 2211 → …), so W_{h₀}(2; b) is a prefix of W_{k+h₀}(2; 1^k b). ∎

### 0.3 Phases, rank and key forcing

For an h-bit string (β, t) (first bit β) and a letter c put g_c(β, t) = (1 − β, g_{1+β}^c t), with the empty string fixed, and g_W = g_{W_{l−1}} ∘ … ∘ g_{W₀} for a word W [OM, §1]. On two bits,

  g_W(β, τ) = (β + d₁ + d₂, τ + d₁) mod 2, where (d₁, d₂) = (#1, #2 in W) mod 2, (0.1)

and (d₁, d₂) ↦ (d₁ + d₂, d₁) is invertible on F₂².

*Phases along lifts.* A **first-child path** is a sequence z_j ∈ X with z_{j+1} = E_{b_{j+1}} z_j; its **phase string** at cut 0 is (b₁, …, b_n). Recentring at a cut m (following the start of the run expanding the letter after the cut) gives a first-child path from S^m z₀; its phase string is the **phase at cut m**. Then the phase at cut m is g_{z₀[0,m)} applied to the phase at cut 0. (By recentring it suffices to take m = 1, and induct on n: if c = z₀[0] and b = b₁, the run expanding z₀[0] is [0, c) with colour 1 + b, so the next run starts at c with colour 2 − b, the first bit becomes 1 − b, and the remaining bits are the phase at cut c of (z₁, …, z_n), which by induction is g_{1+b}^c(b₂, …, b_n); this is g_c(b, (b₂, …, b_n)).) The letter c = z₀[m] with phase b at cut m expands after h levels to the tile word W_h(c; b). For an arbitrary chain of lifts the same holds after shifting the lifts to run starts (Lemma 0.1).

**Rank** [OM, §2]. B₀ is the set of words containing both letters; V ∈ B_{s+1} if V contains two pairs of occurrences of equal factors, each repeated factor in B_s, whose return vectors (#1, #2 between the two starts) mod 2 are linearly independent. The two pairs may repeat different factors. r(V) is the largest s with V ∈ B_s (−1 if V is unmixed); it is monotone under containment. For a subshift Y put r(Y) = sup{r(V) : V ∈ L(Y)} ∈ {0, 1, …, ∞}.

**Lemma 0.5 (key forcing)** [OM, proof of Lemma 2.1]. If r(V) ≥ 2^h − 1, then for every entering phase t ∈ {0,1}^h and every key (c; s) of depth h there is a position p of V with V[p] = c and g_{V[0,p)} t = s. In particular (§0.3, phases along lifts) if V occurs in a point y and y has h levels of lifts, every tile word W_h(c; s) occurs in the h-th lift. Consequently, if K misses a typed key of depth h, every factor of K has rank at most 2^h − 2 [OM, Lemma 2.1].

(The proof in [OM] shows D(V) = ∅ for V ∈ B_{2^h−1}, where D(V) is the set of initial strings t, arbitrary, for which the key occurs nowhere in V.)

### 0.4 The space of subshifts

For a closed set Z ⊆ X with ΔZ ⊆ Z (we use Z = X and Z = X_K) let 𝒮_Z be the set of subshifts (nonempty closed S-invariant sets) Y ⊆ Z, with the Hausdorff metric: d_H(Y, Y′) < 2^{−l} iff L_{2l+1}(Y) = L_{2l+1}(Y′). 𝒮_Z is compact. **T(Y) = ΔY** maps 𝒮_Z continuously into itself (L_{2r+1}(ΔY) is a function of L_{4r+7}(Y)), and so does Ψ(Y, z) = (ΔY, Δz) on the closed set 𝒮*_Z = {(Y, z) : z ∈ Y}. TX = X by Lemma 0.1. A **stationary subshift law** is a T-invariant Borel probability on 𝒮_Z. Membership of a fixed word in L(Y) is clopen in Y. O(z), the orbit closure of z, is a Borel map with O(Δz) = T O(z). The function

  f(Y) = Σ_{s≥1} 4^{−s} p_Y(s), p_Y(s) = number of factors of length s,

is continuous and strictly increasing under strict inclusion. *Free steps.* In a sequence with ΔY_{i+1} = Y_i, step i is **free** if C Y_{i+1} = Y_{i+1}; by Lemma 0.1, step i is free if and only if both E₀z, E₁z lie in Y_{i+1} for every z ∈ Y_i.

(Proofs. Compactness: for each l there are finitely many possible L_l(Y); a diagonal subsequence has eventually constant L_l for every l, and the limit language is factorial and extendable, hence the language of a subshift of Z (König). Continuity of T and Ψ follows from the collar bound for Δ. O is Borel because "u occurs in z" is open, and O(Δz) = T O(z) because Δ is continuous and maps orbits onto orbits. p_Y(s) is locally constant and p_Y(s) ≤ 2^s, so f is continuous; subshifts are determined by their languages, so f is strictly monotone.)

---

## 1. Statements

### 1.1 The score and Γ

Fix a binary string t = t₀t₁… . Put W₀ = 2 and W_{j+1} = E_{1+t_j}(W_j), so W_j = W_j(2; t₀…t_{j−1}); number positions from 0, and let P_j(i) = Σ_{a<i} W_j[a]. The children of position i of W_j fill [P_j(i), P_j(i+1)) in W_{j+1}. A **path** starts at i₀ = 0 and takes any child: P_j(i_j) ≤ i_{j+1} < P_j(i_j + 1). At radius M ≥ 1, e_j = 1 if the block W_j[i_j − M, i_j + M] fits in W_j and equals W_j[p − M, p + M] for some p of the opposite parity (also fitting); otherwise e_j = 0. Put

  S_M = Σ_{j=0}^{n−2} e_j e_{j+1},
  C_M(n) = min_t max_{paths} S_M,  A_M(n) = min_t max_{paths ending at a 2 in W_n} S_M (n ≥ 2),
  Γ = lim_{M→∞} limsup_{n} C_M(n)/n.

The maximising player sees all of t[0, n) before choosing the path. By Proposition 2.1, Γ = inf_M sup_{H≥2} A_M(H)/H, so Γ > 0 holds if and only if

  **(F)** there is δ > 0 such that for every M there is H ≥ 2 for which every H-bit string has a path ending at a 2 with S_M ≥ δH.

### 1.2 Results

**Theorem 1 (zero-one law).** Exactly one of the following holds.

- **I.** δ_X is the only stationary subshift law on 𝒮_X. Then for every M, uniformly over all strings t, every path through position 3 of W₇ has S_M = n − o_M(n); a terminal 2 can be ensured by starting the path at an interior 2 of W_d for a fixed large d. In particular Γ = 1.
- **II.** Some stationary subshift law gives positive mass to proper subshifts. Then there is one infinite string t with

  lim_{M→∞} limsup_n max_{paths in t[0, n)} S_M/n = 0. (1.1)

  In particular Γ = 0. The string comes from a generic history of an ergodic minimising law (§3) and does not depend on M or n.

Hence Γ ∈ {0, 1}, (F) is equivalent to alternative I, and (F) with δ fixed to any value in (0, 1) is equivalent to (F).

**Corollary 1.1 (where alternative I sits).** Write N for "no proper subshift Y ⊊ X has ΔY ⊆ Y". Then

  X minimal ⟹ I ⟺ I′ ⟺ Γ = 1 ⟺ (F) ⟹ N ⟹ Dekking's conjecture,

where **I′** says that every Δ-invariant Borel probability on X is carried by points with dense S-orbit. Moreover I implies that every two-sided smooth word x with Δ^p x = x for some p ≥ 1 has dense orbit (contains every smooth word), and that X is topologically transitive. No reverse implication of the last two arrows, or of the first, is known. So the route through Γ cannot prove Dekking's conjecture without proving the stronger statement I. Over {1, 3} the analogue of II holds (Prior art).

**Remark 1.2.** *[Not in the refereed version.]* For comparison, X is minimal if and only if for every smooth U there is h₀ such that U is a factor of every tile word W_h(c; b) with h ≥ h₀. (If some W_h(c; b) omit U for infinitely many h, centred limits of these tiles, whose lengths grow, give a point of X omitting U; conversely every point of X is a concatenation of tiles of its h-th derivative.) Alternative I asks only that U occur in a fraction 1 − o(1) of the rows W_j(t), for every t (Theorem 2, (4.2)).

**Theorem 2 (one marker per scale).** For a finite word U let

  d(U) = lim_n min_t n^{−1}·#{0 ≤ j < n : U is a factor of W_j(t)}.

(a) There is an explicit sequence of smooth words U_h (§5.2) with Γ = lim_h d(U_h). Consequently (F), and so alternative I, is equivalent to: for arbitrarily large h there is a finite H = H(h) ≥ 2 such that every H-bit string t gives

  #{0 ≤ j < H : U_h is a factor of W_j(t)} ≥ H/2. (1.2)

The fraction ½ can be replaced by any fixed number in (0, 1).
(b) With D_s(n) = min_t n^{−1}·#{0 ≤ j < n : r(W_j(t)) ≥ s}, Γ = lim_{s→∞} lim_n D_s(n).

**Theorem 3 (radius at most four).** For 1 ≤ M ≤ 4 and n ≥ 84, n − 84 ≤ A_M(n) ≤ n − 1. The path can be taken on letters 2 from level 82 on.

So (F) holds with H = 168 and δ = ½ simultaneously for M ≤ 4; the proof (§7) is computer-assisted and independent of Theorems 1 and 2.

**Theorem 4 (a second criterion).** For n, R ≥ 1 let

  F_n(R) = max #{p ∈ {0, …, |W|} : g_{W[0,p)} y = t},

over smooth words W with |W| ≤ R and y, t ∈ {0,1}^n (visits to the phase t, both ends counted). If

  liminf_{n→∞} log₂ F_n(2ⁿ)/n < ½,

then Dekking's conjecture holds. More precisely, if the ranks of factors of K are bounded, then F_n(R) ≥ (⌊R⌋ + 1)·2^{−qn−o(n)} for all n, R, with q ≤ ½ and o(n) independent of R.

F_n(R) is a quantity of the finite smooth language alone. The o(n) term is ineffective, so no finite computation of F_n can verify the hypothesis, and we do not know whether the hypothesis can ever hold.

**Remark 1.3 (not proved here).** Unpublished work of the author indicates that the hypothesis of Theorem 4 would also imply that Dekking's measure ν_sym on X (see [SH, §0]) is ergodic: if ν_sym were not ergodic, a smooth word of length at most 2ⁿ would visit some n-bit phase more than 2^{0.59n} times for all large n. The argument uses results that are not published, and we do not rely on it. It indicates that Theorem 4's hypothesis is at least as hard as ergodicity of ν_sym.

---

## 2. The finite-height form

### 2.1 Endpoints, concatenation, limits

**Proposition 2.1.** (a) For n ≥ 2, C_{M+2}(n) ≤ A_M(n) ≤ C_M(n). (b) For n, m ≥ 2, A_M(n + m) ≥ A_M(n) + A_M(m). (c) a_M := lim_n A_M(n)/n = sup_{H≥2} A_M(H)/H exists, and

  Γ = lim_M limsup_n C_M(n)/n = lim_M liminf_n C_M(n)/n = inf_M sup_{H≥2} A_M(H)/H. (2.1)

*Proof.* At n ≥ 2, W_n contains a 2 (|W₁| = 2, lengths never decrease, and adjacent parents emit opposite colours), so the maximum defining A_M(n) is not empty.
(a) Take a path of maximal score at radius M + 2. Within distance 2 of its endpoint there is a 2 (no 111). Move there and trace ancestors: the parent map is 1-Lipschitz, so the central site moves by d_j with |d_j| ≤ 2 on each row. Move each witness p to p + d_j; the new radius-M blocks are sub-blocks of the old matching blocks, both fit, and the parity difference is unchanged. All scored pairs survive. The right inequality is restriction.
(b) Fix t. Take a path through the first n levels ending at a 2 with score ≥ A_M(n). Its descendants form an m-level expansion of one 2 with some m-bit string (the global bit flipped by the parity of the left boundary). Append a path for that string ending at a 2 with score ≥ A_M(m). Witnesses translate, and the uncounted pair (n−1, n) is nonnegative.
(c) Fix H ≥ 2, write n = kH + r with 2 ≤ r ≤ H + 1; (b) gives A_M(n) ≥ kA_M(H) for large n, hence (Fekete) the limit equals the supremum. For M ≥ 3, (a) gives a_M ≤ liminf C_M(n)/n ≤ limsup C_M(n)/n ≤ a_{M−2}; a_M is nonincreasing in M (larger radii remove witnesses), and squeezing gives (2.1). ∎

So (F) is the statement Γ > 0: given 0 < δ < Γ use (c) for each M; conversely (F) gives a_M ≥ δ for unbounded M and monotonicity extends it to all M.

### 2.2 Two return vectors in one row

For a row W, a centre i and R ≥ 1, let T_R(W, i) be the set of vectors (p − i mod 2, P(p) − P(i) mod 2) over all p (allowing p = i) with W[p−R, p+R] = W[i−R, i+R], both fitting. Put b_R(W, i) = 1 if T_R contains (0, 1) and at least one of (1, 0), (1, 1), else 0.

**Proposition 2.2.** Along every path, for 0 ≤ j ≤ n − 2 and M ≥ 5,

  b_{M+1}(W_j, i_j) ≤ e_j(M)·e_{j+1}(M) ≤ b_{⌊(M−3)/2⌋}(W_j, i_j),

and Γ = inf_R sup_{H≥2} A^b_R(H)/H, where A^b_R is the terminal-2 minimax of Σ_{j≤H−2} b_R(W_j, i_j).

*Proof.* Left: the odd-displacement witness gives e_j(M) = 1. A (0, 1) witness p has the same run colour as i_j (equal parity), so the two parent neighbourhoods expand to identical words; copy the child offset u = i_{j+1} − P_j(i_j) to P_j(p) + u. Its parity is opposite (odd P-difference), and each of the M + 1 parent letters on either side gives at least one matching child letter, so e_{j+1}(M) = 1. Right: the equal child blocks at radius M determine the central run, its offset, and r = ⌊(M−3)/2⌋ complete runs on each side (radius 1 + 2r + 1 suffices); so the parents carry equal radius-r blocks. Their runs have equal colour, so p − i_j is even, and equal offsets with opposite child parity make P_j(p) − P_j(i_j) odd: a (0, 1) witness. The parent hit gives the odd-displacement witness. The minimax statement follows by monotonicity of max and min. ∎

The integers 1 and 2 enter through (0.1): the return vector between two starts is (d₁ + d₂, d₁), an invertible image of the letter counts.

### 2.3 A certificate checker

`code/single_double_verify.py` checks a finite assertion A_M(H)/H ≥ a/b from a JSON certificate: integer fields `radius`, `height`, `numerator`, `denominator`, and a list `witnesses` of records with `bits` (a prefix of length s, 2 ≤ s ≤ H, H − s ≠ 1), `end` (index of a terminal 2 in W_s) and `matches` (s integers; −1 makes no claim, p ≥ 0 proposes a matching centre at that level). For each record it rebuilds the rows and parent indices, traces the path from the endpoint, checks every claimed match (opposite parity, both blocks fit, equal blocks), and requires b·score ≥ a·H. If H − s ≥ 2 the terminal 2 has a descendant 2 at every later level (2 → aa, then both colours), so the path extends without losing hits; s = H − 1 is excluded since 2 can lift to 11. The sorted prefixes must be prefix-free and their classes must have total mass 2^H, so every H-bit string is covered. Acceptance therefore proves the assertion; conversely every true assertion has a certificate (full strings and optimal paths).

*Convention.* The checker scores only the pairs (j, j+1) with j ≤ s − 2 inside each record and ignores the pair (s − 1, s), which A_M(H) would also count when s ≤ H − 2. This makes it sound but conservative; certificate producers must not rely on that pair.

`check.sh` runs the checker on the example certificate `code/example_certificate_M2_H16.json`, which proves A₂(16) ≥ 5 (12,100 records). This example is weaker than Theorem 3 and is included to show the format.

---

## 3. Minimising histories

This section gives the construction shared by Theorems 1, 2 and 4. Let Z = X or Z = X_K, and let π be an ergodic T-invariant probability on 𝒮_Z that minimises ∫f dμ over all T-invariant μ on 𝒮_Z (one exists: the invariant laws form a nonempty compact convex set, the minimisers form a closed face, and an extreme point of it is ergodic). Assume

  **(R)** r(Y) < ∞ for π-almost every Y.

*[Not in the refereed version: the two refereed write-ups treat Z = X_K under bounded rank of K's factors, and Z = X with (R) from (4.1) below; the steps are the same and are given once here.]*

**Lemma 3.1.** There is q ∈ [0, ½] such that for π̂-almost every two-sided history (Y_i)_{i∈ℤ} (ΔY_{i+1} = Y_i, each Y_i distributed as π; π̂ the natural extension) the following hold.

- (i) *Dense orbits.* For every Ψ-invariant probability λ on 𝒮*_Z with first marginal π, z has dense orbit in Y for λ-a.e. (Y, z); such λ exist. Every Y_i is language-transitive and r(Y_i) < ∞.
- (ii) *Free density.* #{0 ≤ i < n : i free} = qn + o(n), and the same for −h ≤ i < 0.
- (iii) *No two consecutive free steps*; hence q ≤ ½.
- (iv) *Lifting.* At a free step both E₀z and E₁z of every z ∈ Y_i lie in Y_{i+1}; at every step at least one does.
- (v) *Uniform local forcing.* A **path** of length n is (z₀, …, z_n) with z_j ∈ Y_j and Δz_{j+1} = z_j (second children allowed). For every ε > 0 there are M, n₀ such that for every n ≥ n₀ and every path of length n starting in Y₀,

  #{0 ≤ j < n : j not free and C·B_M(z_{j+1}) ∈ L(Y_{j+1})} ≤ εn,

  where B_M(z) = z[−M, M]. Such j are **violations at radius M**. (The statement concerns levels 0, …, n from Y₀; uniformity over other windows of levels is not claimed.)
- (vi) *Counting.* Let Φ_n be the set of phase strings of first-child paths of length n starting in Y₀. Then 2^{f_n} ≤ |Φ_n| ≤ 2^{qn+o(n)}, where f_n counts free steps in [0, n). The phase at every cut of z₀, for a first-child path from z₀, lies in Φ_n.

*Proof.* **(i).** Choose s(Y) ∈ Y continuously (fix coordinates 0, 1, −1, 2, … in turn, taking the least letter that keeps the fixed word in L(Y)); average Ψ^k_* of (id, s)_*π and take a weak-* limit to get some λ. For any such λ, Θ(Y, z) = (O(z), z) commutes with Ψ, so the law of O(z) is T-invariant; since O(z) ⊆ Y and f is strictly monotone, ∫f(O(z)) dλ ≤ ∫f dπ with strict inequality if λ{O(z) ≠ Y} > 0, which minimality excludes. Language-transitive subshifts form a G_δ set of full π-measure, and (R) is a π-full event; impose both at every index (countably many conditions).
**(ii).** N = {Y : CY ≠ Y} is open. Fix a countable dense family {φ_r} ⊆ C(𝒮_Z) and take the history generic for all φ_r and for 1_N in both time directions (Birkhoff for the ergodic natural extension and its inverse). Put q = π(CY = Y). In particular n^{−1}Σ_{j=1}^n δ_{Y_j} → π weak-*.
**(iv)** is Lemma 0.1 with ΔY_{i+1} = Y_i.
**(iii).** Suppose i and i+1 are free. By (i) s := r(Y_i) is finite and ≥ 0 (words of length ≥ 3 in L(Y_i) are mixed); fix U ∈ L(Y_i) of rank s in a point y at position a ≥ 0. The four first-child lifts x_e = E_{e₂}E_{e₁}y, e ∈ {0,1}², lie in Y_{i+2} by (iv), and the 2-bit phase at cut a is g_{y[0,a)}e, so the four phases are distinct. Choose L so that x_e[−L, L] determines Δ²x_e on [a − 2, a + |U| + 2) and the run colours fixing the phase at cut a (L = 4(a + |U|) + 20 suffices). By language-transitivity of Y_{i+2}, one point ξ ∈ Y_{i+2} contains all four blocks. Then η = Δ²ξ ∈ Y_i contains four occurrences of U whose 2-bit phases along the lifts (η, Δξ, ξ) are the four distinct values (shifting the lifts to run starts makes this a first-child path, so the phase update holds at every cut). By (0.1) the phase differences are invertible images of the return vectors; three distinct nonzero differences give two independent return vectors, so a factor of η has rank s + 1, a contradiction. Hence f_{n+2} − f_n ≤ 1 and q ≤ ½.
**(v).** Suppose not: for some ε and M_k = k there are paths (z^k_j) of lengths n_k ≥ k with more than εn_k violations at radius M_k. Put λ_k = n_k^{−1}Σ_{j=1}^{n_k} δ_{(Y_j, z^k_j)} and E_m = {(Y, z) : C·B_m(z) ∈ L(Y)} (clopen). Then λ_k(N ∩ E_{M_k}) > ε. Pass to a weak-* limit λ. Since Δz^k_{j} = z^k_{j−1}, Ψ_*λ_k − λ_k has mass ≤ 2/n_k, so λ is Ψ-invariant; its first marginal is lim n_k^{−1}Σδ_{Y_j} = π, so by (i) z is dense in Y λ-a.s. Since E_m^c ⊆ N (if CY = Y then C·B_m(z) ∈ L(Y)) and E_{M_k} ⊆ E_m for M_k ≥ m, λ_k(E_m^c) ≤ λ_k(N) − ε → 1 − q − ε, where λ_k(N) → π(N) by genericity (N is open, so this is not a weak-* statement). E_m^c is clopen, so λ(E_m^c) ≤ 1 − q − ε for every fixed m, and λ(⋃_m E_m^c) ≤ 1 − q − ε. But if z is dense and CY ≠ Y, some u ∈ L(Y) has Cu ∉ L(Y), and u lies in some B_m(z); so N ⊆ ⋃_m E_m^c λ-a.s., and λ(⋃_m E_m^c) = 1 − q. Contradiction. (The radius is fixed before the limit in k, then sent to infinity.)
**(vi).** B_M(E_b z) is a function of (B_M(z), b), and B_M(E_1 z) = C·B_M(E_0 z); so a first-child path is determined by B_M(z₀) and its bits, and the prefixes of block sequences form a forest in which each node has one or two children (a **fork**). A fork at a non-free step i is a violation at i on every path through the node, whichever branch it takes (both children are realised blocks of Y_{i+1}). Give each root mass 1 and split mass equally at each fork: leaves have mass ≥ 2^{−f_n−εn} by (v), so |Φ_n| ≤ 2^{2M+1}·2^{f_n+εn}, and letting ε → 0 gives |Φ_n| ≤ 2^{qn+o(n)}. Taking both children at free steps gives 2^{f_n} leaves with distinct phase strings. Recentring at cut m gives a first-child path from S^m z₀ ∈ Y₀, whose phase string is the phase at cut m. ∎

---

## 4. Proof of Theorem 1 and Corollary 1.1

### 4.1 Ranks are finite off the full hull

**Lemma 4.1.** Let π be an ergodic stationary subshift law on 𝒮_X with π ≠ δ_X. Then π(Y = X) = 0 and r(Y) < ∞ for π-a.e. Y. (4.1)

*Proof.* A = {Y = X} satisfies A ⊆ T^{−1}A (TX = X), and π(T^{−1}A) = π(A), so A is invariant mod π and π(A) ∈ {0, 1}; π ≠ δ_X gives π(A) = 0. Suppose r(Y) = ∞ with positive probability. By recurrence in the natural extension, almost every history with r(Y₀) = ∞ has r(Y_{−h}) = ∞ for infinitely many h. For such h, Y_{−h} contains a word V of rank ≥ 2^h − 1 in some point; lift that point h times inside the history (surjectivity of Δ: Y₀ → Y_{−h}); by Lemma 0.5 every tile word W_h(2; b) occurs in Y₀. By Corollary 0.4(b) every smooth word occurs in Y₀, so Y₀ = X, which has probability zero. ∎

### 4.2 A variational formula

For a word U let b_U(n) = min_t #{0 ≤ j < n : U is a factor of W_j(t)}. Then

  d(U) = lim_n b_U(n)/n = sup_{n≥2} b_U(n)/n = min_{π stationary on 𝒮_X} π{Y : U ∈ L(Y)}. (4.2)

*Proof.* Restarting at a 2 of W_n gives b_U(n + m) ≥ b_U(n) + b_U(m) for n, m ≥ 2, so the limit exists and equals the supremum (as in Proposition 2.1(c)). *(≤)* For a stationary history, choose a 2 in a point of Y₀ and lift it n times inside the history: each W_j is a factor of Y_j, so b_U(n) ≤ Σ_{j<n} 1[U ∈ L(Y_j)]; take expectations. *(≥)* Take strings t^{(n)} attaining b_U(n). Embed the starting 2 in a two-sided smooth point, lift the whole point with the chosen colours at the tile, and recentre along a descendant path through site 3 of W₇. Margins diverge uniformly: |W₃| ≥ 3, |W_{j+1}| ≥ |W_j| + ⌊|W_j|/3⌋ for j ≥ 3, so |W₇| ≥ 8, and a margin of length v grows to at least v + ⌊v/3⌋. The centred points satisfy Δx_{j+1} = x_j. A weak-* limit μ of n^{−1}Σ_{j<n}δ_{x_j} is Δ-invariant, and O_*μ is stationary. "U occurs in x[−L, L]" is clopen and, except for boundedly many rows, implies U ∈ W_j; so (O_*μ){U ∈ L(Y)} ≤ d(U). The minimum is attained since π ↦ π{U ∈ L(Y)} is continuous. ∎

### 4.3 Alternative I

Under I, (4.2) gives d(U) = 1 for every smooth U, uniformly in t; a finite list of words occurs simultaneously on all but o(n) levels, and also on long translated windows of levels (restart at a 2). Fix M. For each smooth block U of length 2M + 1, embed U in a two-sided smooth point, form both expansions E₀ and E₁, and keep a finite collar containing at least one full run on each side of the expanded U: finitely many smooth test words. If all of them occur in W_{j+1}, reading the runs back exhibits U in W_j twice, through runs of opposite colours; since W_{j+1} is the alternating expansion of W_j, opposite colours mean opposite index parity in W_j (compare [He, Lemma 8.2.2(iii)]). So every centre with a fitting block in W_j is a hit. Only o_M(n) levels fail, each failure removes at most two scored pairs, and a path through site 3 of W₇ has fitting blocks after a bounded number of levels. So S_M = n − o_M(n) for every such path and every t. For a terminal 2: start at an interior 2 of W_d for d large (every three adjacent letters contain a 2); each such 2 has a descendant 2 at every depth at least two later. Hence Γ = 1.

### 4.4 Alternative II

Suppose a stationary law gives mass to proper subshifts. Then min ∫f < f(X); let π be an ergodic minimiser (§3, Z = X). π ≠ δ_X, so (R) holds by Lemma 4.1, and Lemma 3.1 applies. Take a history as in Lemma 3.1, mark a 2 in a point z₀ ∈ Y₀, and choose an infinite sequence of lifts (iv) of the whole point, centred at the first child of the marked tile; this fixes one infinite string t, and the descendants of the marked 2 are the rows W_j(t). Every path in W_j(t) is realised by recentring, as a path (z_j) with Δz_{j+1} = z_j from Y₀.

If e_j = 1 at radius M, the centred block B of z_j occurs again in W_j at opposite parity, so the two copies expand with opposite colours in z_{j+1}: ψ(B, 0) and ψ(B, 1) = C·ψ(B, 0) both lie in L(Y_{j+1}), where ψ(B, b) is the expansion of B starting with colour 1 + b. B_{M−1}(z_{j+1}) is a sub-block of one of them (also for a second child), so its complement lies in L(Y_{j+1}). If j is not free, this is a violation at radius M − 1. By (iii) every scored pair (j, j+1) has a non-free member, and each violation lies in at most two pairs, so S_M ≤ 2·#violations at radius M − 1 ≤ 2εn for M − 1 ≥ M(ε) and n ≥ n₀, on every path. This proves (1.1).

### 4.5 Proof of Corollary 1.1

*Minimality ⇒ I:* a minimal X has no proper subshift. *I ⟺ Γ = 1 ⟺ (F)* is Theorem 1 with Proposition 2.1. *I ⇒ I′:* if μ is Δ-invariant on X then O_*μ is stationary, so O_*μ = δ_X. *I′ ⇒ I:* under II, project a Ψ-invariant pair law with first marginal π (§3 (i)) to z; it is Δ-invariant and carried by points with O(z) = Y ≠ X. *I ⇒ N:* if Y ⊊ X with ΔY ⊆ Y, Cesàro averages of δ_{T^kY} have a stationary limit carried by the closed set of subshifts of Y. *N ⇒ Dekking:* X_K satisfies ΔX_K ⊆ X_K; if X_K = X then every smooth word lies in L(X_K) ⊆ L(K). *Δ-periodic points:* if Δ^p x = x and Y = O(x) were proper, then T^pY = Y and every T^iY is proper, and the average of δ_{T^iY}, 0 ≤ i < p, is a stationary law on proper subshifts. *Transitivity:* under I′, any Δ-invariant probability on X (one exists) gives a point with dense orbit.

Every step of §4.4 uses only ergodicity and minimality of π; failure of Dekking's conjecture gives II directly through X_K, which also re-proves the implication "Γ > 0 ⇒ Dekking" without passing through the bounded rank of K.

---

## 5. Proof of Theorem 2

### 5.1 Few allowed phase strings

Work under II with π and a random history from π̂. Let B_h be the set Φ_h of Lemma 3.1(vi): the length-h phase strings of first-child paths from points of Y₀. By (vi),

  |B_h| ≤ 2^{qh+o(h)} almost surely, (5.1)

and, by stationarity of π̂, the same holds in distribution for B_h^{(i)}, the set for the window of levels starting at i.

### 5.2 The markers U_h

Let τ be the concatenation, for lengths 1, 2, 3, …, of all binary strings of that length in lexicographic order (0, 1, 00, 01, 10, 11, 000, …). Put U₀ = 2 with that letter marked. Given U_j with mark at position i, expand the whole of U_j starting with colour 1 + (τ_j ⊕ (i mod 2)), so that the run of the mark has colour 1 + τ_j; pad each end with one letter opposite to the adjacent run; mark the first child of the old mark. Lengths: 1, 4, 8, 14, 23, 36, 55, 84, 129, ….

The U_j are smooth: the pads are exterior singletons, so the finite derivative of U_{j+1} is exactly U_j, and every internal run is complete in any occurrence. So an occurrence of U_{j+1} reads back through all levels with its first-child offsets intact, and d(U_{j+1}) ≤ d(U_j). If U_k ∈ L(Y_k) in a stationary history, decoding forces τ[i, i+h) ∈ B_h^{(i)} for every 0 ≤ i ≤ k − h (the bits are the colours on the chain of first children of the marked letter; the ambient starting colour of the padded word may differ).

*Proof of Theorem 2(a).* Under I, d(U_k) = 1 for all k by (4.2). Under II put p_k = π{U_k ∈ L(Y)}, fix q < β < 1, let G_h = {|B_h| ≤ 2^{βh}} and η_h = Pr(G_h^c) → 0 by (5.1). For k ≥ Σ_{i=1}^h i·2^i every h-string v occurs in τ[0, k) at some position i(v); by decoding and stationarity Pr(v ∈ B_h) ≥ p_k, so Pr(v ∈ B_h, G_h) ≥ p_k − η_h. Summing over v,

  2^h(p_k − η_h) ≤ E[1_{G_h}|B_h|] ≤ 2^{βh}, so d(U_k) ≤ p_k ≤ η_h + 2^{−(1−β)h}.

(Only probabilities after translation are compared; the events need not hold on one realisation.) Hence lim d(U_k) is 1 under I and 0 under II, which is Γ by Theorem 1. For (1.2): if (1.2) holds then d(U_h) ≥ ½ by (4.2) (d is a supremum), so lim d(U_h) ≥ ½ by monotonicity and Γ = 1; conversely Γ = 1 gives d(U_h) = 1. More generally any fixed τ with limsup_h h^{−1}log₂(number of distinct h-blocks) > ½ works. ∎

### 5.3 The rank form

*Proof of Theorem 2(b).* For fixed s, nD_s(n) is superadditive (restart and monotonicity of rank), so lim_n D_s(n) exists. Under II it is at most π{r(Y) ≥ s} (restrict a history to one marked 2), which tends to 0 by (4.1). Under I, X has a point of dense orbit (Corollary 1.1); if the ranks of smooth words were bounded, the four collared lifts of a word of maximal rank would occur in that point (every step from X is free), contradicting maximality as in §3 (iii). So for every s there is a smooth V_s with r(V_s) ≥ s, and d(V_s) = 1 gives lim_n D_s(n) = 1. ∎

---

## 6. A finite-graph formulation

For a word U and m ≥ 1 consider stacks of bi-infinite rows x₀, …, x_{m−1} with Δx_{i+1} = x_i (x₀ arbitrary in {1,2}^ℤ, each higher row a full expansion of the one below with some colour and offset). Let L_U(m) be the largest number of rows of such a stack omitting U.

**Proposition 6.1.** 1 − d(U) = lim_m L_U(m)/m = inf_m L_U(m)/m.

*Proof.* Cutting a stack gives subadditivity. For a stationary law choose a point in the last row of a history and take derivatives; omission by the subshift implies omission by the point, so L_U(m)/m ≥ 1 − d(U) by (4.2). Conversely take maximising stacks and empirical measures of their pointed rows. All but r initial rows admit r derivatives with runs at most 2 (a closed condition), so limits live on X; Δ is continuous there and telescoping gives Δ-invariance; omission of U is closed, so the limit gives it at least the limiting fraction; push forward by O and use (4.2). ∎

"L_U(m) ≤ b" is a graph-emptiness statement: start from a one-state full graph or from the automaton of words omitting U, pull back through one expansion (§7.1), intersect with the avoidance automaton at each row constrained to omit U, and trim; a nonempty trimmed finite graph has a bi-infinite walk. So it suffices for Dekking's conjecture to find, for arbitrarily large k, one m with L_{U_k}(m) ≤ m/2. If Γ = 0, then for every ε, all large k and every m some stack omits U_k on at least (1 − ε)m rows; no single finite stack settles that alternative. The certificate of §7 concerns two short words only and does not propagate to the sequence U_k by this argument.

---

## 7. Proof of Theorem 3

### 7.1 Two graph identities

In a finite row V, give the cut i the tag (i, P(i)) mod 2, where P(i) is the sum of the first i letters; crossing a letter a changes the tag by (1, a mod 2).

  Every smooth word V of length ≥ 2²⁰ contains 1122 and 2122 starting at each of the four tags; the same holds for 2211 and 2212. (7.1)

Fix u ∈ {1122, 2122}. G₀ has vertices (tag, k), k the length of the longest suffix read that is a proper prefix of u (0 ≤ k < 4); letters update both, and the completion of u whose tag increment equals that across u (that is, an occurrence starting at tag 0) is forbidden. A word omitting u at a given tag labels a path in G₀ after translating that tag to 0. The **pullback** B(G) has vertices (v, b), b ∈ {0, 1}, and an edge labelled a ∈ {1, 2} from (v, b) to (δ^a_{1+b}(v), 1 − b) when the a transitions on the letter 1 + b exist: it reads a whole run of length a. **Trimming** repeatedly deletes a vertex with no incoming or no outgoing edge. G_{r+1} = trim B(G_r). `code/prove_parity.py` computes the vertex counts:

| r | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---|---|---|---|---|---|---|---|---|---|
| 1122 | 16 | 16 | 20 | 30 | 54 | 92 | 122 | 128 | 78 | 0 |
| 2122 | 16 | 16 | 19 | 26 | 39 | 45 | 8 | 0 | 0 | 0 |

It recomputes every transition and deletion and checks the whole vectors, including emptiness. It enumerates no strings or rows.

### 7.2 Why the identities apply to finite rows

If a smooth word of length L_r labels a path in G_r, its finite derivative (length ≥ (L_r − 2)/2) labels a path in B(G_r), reading only complete runs. Each trimming deletion is a source or a sink, which cannot be an interior vertex of the surviving central subpath; discarding one edge at an end per deletion, at most N edges are lost in total for a graph of N vertices (at most N at each end is a safe over-estimate). The table bounds N ≤ 256 before each trim, so a surviving smooth subword has length L_{r+1} ≥ L_r/2 − 513. From L₀ ≥ 2²⁰, L_r ≥ 2^{20−r} − 1026 through r = 9, and the paths are long enough before every trim (before the last, length ≥ 1534 > 512). A positive length contradicts G₉ = ∅. This proves (7.1) for 1122 and 2122. Reversal preserves smoothness and maps the tag of an occurrence by an affine bijection ((|V| − i − |u|, P(|V|) − P(i) − Σu) mod 2), so the reversed patterns follow.

### 7.3 Transport through a 22

Let i be the left 2 of an interior 22 in a parent row V; the four letters ending there are a122 with a ∈ {1, 2} (no 222). Take another copy of a122 whose start has the same index parity and opposite P-parity. Then the two runs expanding the selected 2 have identical colours and opposite start parities. Margins: to the left, a = 1 forces a preceding 2 (no 111), giving four matching child letters; a = 2 gives three plus one letter of forced colour. To the right: a 2, a forced 1 (no 222), then a letter of forced colour. So there are four matching child letters on each side of the selected run, and either child offset gives a radius-4 hit. For a right 2 use 221a. Six letters of exterior margin in the parent suffice.

For j ≥ 3, L = |W_j| ≥ 3 and |W_{j+1}| ≥ L + ⌊L/3⌋ ≥ 6L/5; |W₆| ≥ 6 and (6/5)⁴ > 2, so |W₈₂| ≥ 3·2²⁰. For j ≥ 82 remove six letters at each end of W_j and apply (7.1) to the rest (a common translation of tags is harmless): every required twin exists, with the six-letter margin needed for the twin to fit. In W₈₂ choose a 22 with at least twelve letters of margin on each side (possible by (7.1) after deleting twelve letters at each end); this margin is kept by the path. Exactly one member of a 22 emits a 22 at the next expansion; choose it, trace its ancestors to the seed, and at each later level choose the member of the new 22 that emits a 22 next (either member at the last level). At every level from 82 on the twin with flipped P-bit exists, so e_j = 1 at radius 4 (and every smaller radius) for j = 83, …, n − 1, and the path ends on a 2. That is n − 84 scored pairs. The upper bound n − 1 counts all pairs. ∎

The constant 84 comes from the crude length bound 2²⁰ and is not optimal.

---

## 8. Proof of Theorem 4

Suppose the ranks of factors of K are bounded. Then every subshift Y ⊆ X_K has r(Y) bounded by the same constant, so (R) holds for every law on 𝒮_{X_K}. Take an ergodic minimiser π on 𝒮_{X_K} (§3, Z = X_K; X_K ∈ 𝒮_{X_K} and TX_K ⊆ X_K, so invariant laws exist) and a history as in Lemma 3.1. Fix n, R and pick z₀ ∈ Y₀ and a first-child path of length n from it. W = z₀[0, ⌊R⌋) lies in L(Y₀) ⊆ L(K), so it is smooth, and by Lemma 3.1(vi) its ⌊R⌋ + 1 cut phases lie in Φ_n. By pigeonhole some phase is visited at least (⌊R⌋ + 1)/|Φ_n| ≥ (⌊R⌋ + 1)·2^{−qn−o(n)} times, with o(n) independent of R. At R = 2ⁿ, log₂F_n(2ⁿ) ≥ (1 − q)n − o(n) ≥ n/2 − o(n).

So if liminf_n log₂F_n(2ⁿ)/n < ½, the ranks of factors of K are unbounded. By Lemma 0.5, K then contains every typed key of every depth, and by Corollary 0.4(a) Dekking's conjecture holds. ∎

The proof uses only the upper bound in Lemma 3.1(vi) and q ≤ ½. In words: if, for infinitely many n and a fixed δ > 0, every smooth word of length 2ⁿ visits every n-bit phase fewer than 2^{(½−δ)n} times, then K contains every smooth word.

---

## 9. Complexity and periodic obstructions

*[New in version 2.]* This section adds three kinds of information about alternative II and about minimality of X: a gap in factor complexity (Theorems 5 and 6), constraints on linearly recurrent and Δ-periodic subshifts (Theorem 7, Propositions 9.1–9.3), and an exact criterion for minimality of X (Theorem 8). The results come from two independent write-ups, each refereed blind once. Where they overlap, both are credited: Theorem 5(b) contains the main step of Theorem 6, and Theorem 8 was proved in both, by different arguments; the shorter proof is given.

### 9.0 Notation

- For a subshift Y, p_Y(s) is the number of factors of length s, and p_x(s) = p_{O(x)}(s) for a point x. The **upper** and **lower complexity exponents** are ē(Y) = limsup_s log p_Y(s)/log s and e̲(Y) = liminf_s log p_Y(s)/log s.
- A subshift is **spatially minimal** if it is minimal for S. If Y is spatially minimal, so is TY: every point of TY is Δx with x ∈ Y, and O(Δx) = T O(x) = TY (§0.4).
- A point or subshift is **linearly recurrent (LR)** if there is an integer C ≥ 1 such that for every ℓ ≥ 1, every factor of length Cℓ contains every factor of length ℓ. An LR subshift is minimal and has p(s) ≤ (C + 1)s.
- A subshift Z is **T-periodic** if T^pZ = Z for some p ≥ 1. Its **cycle** is Y_i = T^{p−i}Z (indices mod p), so that ΔY_{i+1} = Y_i; step i is **free** if CY_{i+1} = Y_{i+1}, as in §0.4.
- **Keys of a point.** For x ∈ X and n ≥ 0, K_n(x) is the set of typed keys (c; t) where c is the letter at a cut m of Δⁿx and t ∈ {0,1}ⁿ is the phase at cut m along the chain Δⁿx, …, Δx, x, shifted to run starts (§0.3). The tile W_n(c; t) occurs in x at the image of the cut, which we call an **n-start** of x. Shifting x does not change K_n(x). Put κ_min(n) = min_{x∈X} |K_n(x)| and p_min(ℓ) = min_{x∈X} p_x(ℓ).
- For a spatially invariant probability μ on X, b(μ) = ∫ x₀ dμ is its **mean letter**; μ is **balanced** if b(μ) = 3/2. **Uniform balance** means that every spatially invariant probability on X is balanced.
- **Input (9.0) (band).** There are constants c, C > 0 such that |W_n(c′; t)| ≤ C·1.50008ⁿ for every letter c′ and t ∈ {0,1}ⁿ, and |W_n(2; t)| ≥ c·1.49992ⁿ. This follows from Cassaigne and Henry's bound on the letter frequencies of long smooth words [CH, Prop. 5.1] (preprint; it quotes two machine computations), as in §9.2 below, since the alternating expansion of v has length |v| + #₂(v). It is used only in Theorem 6 and in the second bound of Theorem 5(b).

### 9.1 Statements

**Theorem 5 (a quadratic complexity gap).**
(a) e̲(X) ≥ 1 + log 2/log(79/50) > 2.515.
(b) If alternative II holds, there is a spatially minimal subshift Z ⊆ X such that for every j ≥ 0

  ē(T^jZ) ≤ 1 + log 2/(2 log(71/50)) < 1.98836. (9.1)

With Input (9.0) the bound becomes 1 + log 2/(2 log 1.49992) < 1.85487.
(c) Call an **m-stack** any sequence of bi-infinite binary rows x₀, …, x_{m−1} with Δx_{i+1} = x_i (the row x_{m−1} is otherwise arbitrary), and say that a row **passes at size s** if it has at least s² distinct factors of length s. Let B_s(m) be the least number of passing rows in an m-stack. Then b_s = lim_m B_s(m)/m exists and

  b_s = min {π{Y : p_Y(s) ≥ s²} : π a stationary subshift law on 𝒮_X}. (9.2)

Under I, b_s = 1 for all large s; under II, b_s → 0. Hence alternative I is equivalent to

  for arbitrarily large s there is m such that every m-stack has at least m/2 rows passing at size s, (9.3)

and ½ may be replaced by any fixed number in (0, 1).

So (9.3) decides between I and II with no prescribed word, no parity test and no choice of path. Its failure at fixed (s, m) is a finite question: it says that for some choice of more than m/2 levels, and of at most s² − 1 allowed words of length s at each, the corresponding finite-memory constraints, pulled back through the stack and trimmed as in §6 and §7.1, leave a nonempty system. We do not propose an efficient way to decide it. By (b), excluding even one spatially minimal subshift of X with upper exponent at most 1.98836 (or 1.85487, given Input (9.0)) would prove I; we do not claim this sufficient condition is necessary. Part (a) is a self-contained bound; Cassaigne and Henry prove the sharper p_X(s) = Ω(s^{2.7095}) [CH, Thm 1.31, Cor. 1.38].

**Theorem 6 (a complexity criterion).** Put θ* = (½ + log₂ 1.50008)/log₂ 1.49992 = 1.85513…, and consider

  (P) limsup_n log₂ κ_min(n)/n > ½;  (C) limsup_ℓ log p_min(ℓ)/log ℓ > θ*.

Assume Input (9.0). Then the hypothesis of Theorem 4 implies (P), (C) implies (P), and (P) implies Dekking's conjecture. Moreover, by Theorem 5(b), limsup_ℓ log p_min(ℓ)/log ℓ > 1.85487 implies alternative I; in particular (C) implies I.

The order of the hypotheses is: Theorem 4's hypothesis ⟹ (P) ⟸ (C). We do not know whether Theorem 4's hypothesis implies (C): the comparison through key counts loses the width of the band (9.0). (P) and (C) bound the number of distinct objects (keys, factors), not multiplicities, and need no window. We know of no unconditional lower bound beyond p_min(ℓ) ≥ ℓ + 1, which holds because X has no periodic point (Lemma 9.3(a)).


**Theorem 7 (linearly recurrent smooth sequences).** Consider the finite condition:

  there is a cycle of p ≥ 1 nonempty finite directed graphs G₀, …, G_{p−1} (G_p = G₀) in which every vertex lies on a two-sided infinite path, every vertex v carries a label a(v) ∈ {1, 2} and a bit e(v) ∈ {0, 1}, bits alternate along every edge, every vertex v of G_i is assigned a path of a(v) consecutive vertices of G_{i+1} (its **children**), all with label 1 + e(v), and for every edge u → v of G_i the last child of u and the first child of v form an edge of G_{i+1}. (9.4)

The following are equivalent.
(i) X contains an LR point.
(ii) For some C₀ and arbitrarily large n there is x ∈ X with |K_h(x)| ≤ C₀ for all 0 ≤ h ≤ n.
(iii) A cycle (9.4) exists.
(iv) There is a spatially minimal LR subshift Z ⊊ X with T^pZ = Z for some p ≥ 1.

Each implies alternative II, the failure of N (there is a proper subshift Y ⊊ X with ΔY ⊆ Y), and the existence of a spatially invariant probability on X that is not balanced. Moreover, if X contains no LR point, then every x ∈ X has max_{h≤n} |K_h(x)| ≥ c·log n/log log n for all large n.

Condition (9.4) involves finite integer data and local checks only. No assertion that every proper T-periodic subshift is LR is needed; see Proposition 9.3.

**Proposition 9.1 (Δ is topologically mixing on X).** For nonempty open sets U, V ⊆ X there is n₀ such that U ∩ Δ^{−n}V ≠ ∅ for all n ≥ n₀. Consequently a closed set F ≠ X with Δ^pF ⊆ F for some p ≥ 1 has empty interior, and a finite union of such sets is not X.

Mitchell, Walton and Whittaker prove that (X, S) is chain mixing [MWW, Theorem A]; Proposition 9.1 concerns the derivative, not the shift.

**Proposition 9.2 (integer transfer).** Let Z ⊊ X be spatially minimal and T-periodic, with cycle Y₀, …, Y_{p−1} and f free steps. Then f < p, and there are spatially invariant probabilities μ_i on Y_i such that

  2^f·∏_{i=0}^{p−1} b(μ_i) (9.5)

is an eigenvalue of a product of p nonnegative integer matrices. Hence some μ_i is not balanced; the output of a free step is balanced, so the bias sits after a step that is not free. In particular, **uniform balance excludes every proper spatially minimal T-periodic subshift of X**, with or without free steps.

**Proposition 9.3 (minimal periodic cycles).** Let Z ⊊ X be spatially minimal and T-periodic, with cycle Y₀, …, Y_{p−1} and f free steps. Then for every i

  p_{Y_i}(s) ≥ c·s^{1 + (f/p)·log 2/log(79/50)}, (9.6)

and the following are equivalent: there are no free steps; one (equivalently every) Y_i is LR; one (equivalently every) Y_i has p(s) = O(s). A proper spatially minimal subshift with TZ = Z is LR.

So a minimal periodic obstruction is either LR (then Theorem 7 and Proposition 9.2 apply) or has a free step and superlinear complexity. We do not exclude cycles mixing free and determined steps.

**Theorem 8 (a criterion for minimality).** X is minimal if and only if no spatially minimal subshift Z ⊆ X carries a continuous function β: Z → {0, 1} with β∘S = 1 − β (equivalently, a continuous eigenfunction for the eigenvalue −1).

*Remark 9.1 (the alphabet {1, 3}).* Over {1, 3} the analogue of Proposition 9.2 is false. The smooth sequence E((13)^ω) is fixed by the square of the derivative [He, Prop. 6.1.12], is linearly recurrent [He, Cor. 8.1.4] and misses the smooth word 33 [He, Ex. 7.1.7], so its orbit closure is a proper LR Δ²-periodic subshift; every smooth sequence over {a, a + 2} has linear complexity [He, Thm 8.1.6(ii)]. The integer obstruction (9.5), and the bias argument of Theorem 7, disappear there because the mean letter of a balanced law is the integer 2 rather than the non-integer 3/2. Henry also shows that over same-parity alphabets every smooth sequence whose derivatives are eventually periodic is linearly recurrent [He, Cor. 8.1.4], the analogue of the LR conclusion of Proposition 9.3, and his parity lemma [He, Lemma 8.2.7] pins the words x₀x̄₀ of a smooth sequence to one parity, consistent with the analogue of Theorem 8, both of whose sides fail over {1, 3}. These are consistency checks only: the arguments above use that the run values are 1 and 2 (Appendix A). (Credit for the {1, 3} facts: R. Henry's thesis [He].)

### 9.2 Lengths of expansions

**Lemma 9.2 (growth).** Let r₀ = 2/3 and r_{k+1} = ½ + r_k/(4(2 − r_k)²). For each k there is C_k such that every smooth word u has #₁(u), #₂(u) ≤ r_k|u| + C_k. In particular r₁ = 19/32 and r₂ = 0.57506… < 29/50. With a = 71/50 and b = 79/50 there is C such that a|v| − C ≤ |E_γ(v)| ≤ b|v| + C for every smooth v and letter γ; every tile word W_n(2; t) has length at least c·aⁿ; and every n-fold expansion of a word of bounded length, with a bounded number of letters added at each step, has length O(bⁿ).

*Proof.* r₀ works because smooth words have no 111 or 222. Suppose r works. Let u be smooth, v = D(u) and w = D(v) (§0.1); both are smooth. Since |u| ≥ Σv = |v| + #₂(v) ≥ (2 − r)|v| − O(1), we get |v| ≤ |u|/(2 − r) + O(1), and likewise |w| ≤ |v|/(2 − r) + O(1). Runs of u alternate in colour, so #₂(u) − #₁(u) = ±Σ_i (−1)^i v_i + O(1). Write v_i = 1 + 1[v_i = 2]: the alternating sum of the constant part is O(1), and two adjacent 2s of v (a run of length 2 of v) cancel, so |Σ(−1)^i v_i| ≤ s₂ + O(1), where s₂ is the number of runs of length 1 of the letter 2 in v. Writing v_i = 2 − 1[v_i = 1] gives |Σ(−1)^i v_i| ≤ s₁ + O(1) in the same way. So |#₂(u) − #₁(u)| ≤ ½(s₁ + s₂) + O(1) = ½·#₁(w) + O(1) ≤ ½·r|w| + O(1) ≤ ½·r|u|/(2 − r)² + O(1), and #_c(u) ≤ |u|/2 + r|u|/(4(2 − r)²) + O(1). The constants grow at each step, but only finitely many steps are used. The numbers are exact arithmetic.

With r = 29/50, |E_γ(v)| = |v| + #₂(v) lies between (2 − r)|v| − C and (1 + r)|v| + C. For tiles of a 2: |W₃(2; t)| ≥ 3 and |W_{j+1}| ≥ |W_j| + ⌊|W_j|/3⌋ for j ≥ 3 (every three adjacent letters contain a 2), so the length passes 2C/(a − 1) after boundedly many steps, after which L′ ≥ aL − C iterates to L ≥ c·aⁿ. The upper bound iterates L′ ≤ bL + C′. ∎

Input (9.0) is the same computation with the frequency bound of [CH, Prop. 5.1] in place of r = 29/50.

### 9.3 Branching pasts and selectors

A **past** of a subshift Y is a left-infinite word y(−∞, −1] of a point y ∈ Y; it is **branching** if it is the past of points y, y′ ∈ Y with y₀ = 1 and y′₀ = 2.

**Lemma 9.3.** (a) Every nonempty subshift Y ⊆ X has a branching past, and X has no periodic point.
(b) If P is a branching past of X and γ ∈ {1, 2}, let P^γ be the expansion of P into alternating runs in which the run after P has colour γ, followed by one letter γ. Then P^γ is a branching past of X, and (P, γ) ↦ P^γ is injective. If the suffixes of length l distinguish two pasts, the suffixes of length bl + C distinguish their lifts.
(c) e̲(X) ≥ 1 + log 2/log b, which is Theorem 5(a).

*Proof.* (a) A periodic x ∈ X would have a periodic derivative with a smaller period (the number of runs in a period; not every run has length 1, since …111… ∉ X), which is impossible by descent. If Y had no branching past, then by compactness some L would make the last L letters of a past determine the next letter (otherwise limits of pasts agreeing on longer and longer suffixes, with different next letters, give a branching past, since Y is closed). Then the right half of every point is determined by a finite deterministic rule on L-blocks, so it is eventually periodic, and a limit of its shifts is a periodic point of Y ⊆ X.
(b) If the next letter of P is 1, the run after P is γ and the next letter of P^γ is 3 − γ; if it is 2, the next letter is γ. Both continuations of P occur in X, and the lifts of points of X lie in X (Lemma 0.1), so both continuations of P^γ occur. From P^γ one reads γ at its end and decodes the complete runs before it, which gives back P. The distinguishing length grows as stated by Lemma 9.2, with one extra letter to certify the last boundary.
(c) From one branching past of X, h lifts with both colours give 2ʰ branching pasts pairwise distinguished by suffixes of length C₁bʰ. For binary words p(s + 1) − p(s) is the number of right-special words of length s, so p_X(s + 1) − p_X(s) ≥ 2ʰ for s ≥ C₁bʰ. Summing over [s/2, s), with h as large as permitted there, gives p_X(s) ≥ c·s^{1 + log 2/log b}. ∎

**Lemma 9.4 (selectors).** Let Y, Y′ ⊆ X be spatially minimal with ΔY′ = Y and CY′ ≠ Y′. Then there is a continuous β: Y → {0, 1} with β∘S = 1 − β such that, for z ∈ Y and e ∈ {0, 1}, E_e z ∈ Y′ if and only if e = β(z). Points of Y with the same past have the same value of β.

*Proof.* Every z ∈ Y has a lift in Y′ (Lemma 0.1). If both E₀z and E₁z = CE₀z lay in Y′, then Y′ ∩ CY′ would be a nonempty closed invariant subset of the minimal sets Y′ and CY′, so Y′ = CY′. Hence the closed sets {z : E₀z ∈ Y′} and {z : E₁z ∈ Y′} partition Y, and β is continuous. Since S^{z₀}E_e z = E_{1−e}(Sz), β(Sz) = 1 − β(z). If z, z′ have the same past, S^{−N}z and S^{−N}z′ agree on a window around 0 that grows with N, so β(S^{−N}z) = β(S^{−N}z′) for large N, and β(z) = β(z′). ∎

Consequently, in a sequence of spatially minimal subshifts with ΔY_{i+1} = Y_i, a branching past P of Y_i has the branching lift P^γ in Y_{i+1} for γ = 1 + β_i(P) at a step that is not free, and for both γ at a free step. This proves (9.6): around a cycle with f free steps, kp lifts give 2^{kf} branching pasts of Y_i distinguished at length C·b^{kp}, and the summation of Lemma 9.3(c) applies.

### 9.4 Counting from the past to the present

Assume II, and let (Y_i)_{i∈ℤ} be a history as in Lemma 3.1 for the ergodic minimiser on 𝒮_X (§4.4), with free density q ≤ ½; it is typical for π̂, generic in both time directions. Lemmas 9.5 and 9.6 are statements about this one fixed history. Let Φ⁻_h be the set of phase strings (b_{−h+1}, …, b₀) of first-child paths z_{−h}, …, z₀ with z_j ∈ Y_j and z_{j+1} = E_{b_{j+1}} z_j, started at an arbitrary point of Y_{−h} and using arbitrary allowed colours.

**Lemma 9.5.** |Φ⁻_h| = 2^{qh + o(h)} as h → ∞.

*Proof.* The lower bound: at a free step both colours are allowed along every path. For the upper bound, first the analogue of Lemma 3.1(v) with a moving bottom row: *for every ε > 0 there are R and h₀ such that for every h ≥ h₀ and every path (z_{−h}, …, z₀) with z_j ∈ Y_j and Δz_{j+1} = z_j, at most εh indices −h ≤ j < 0 are violations at radius R.* The quantifiers are in this order (ε, then R, then all large h), and the statement concerns the one fixed history. The proof is that of Lemma 3.1(v), with the averages λ_k = n_k^{−1}Σ_{j=−n_k}^{−1} δ_{(Y_j, z^k_j)} taken over [−n_k, 0): their first marginals converge to π, and λ_k(N) → π(N), by genericity in the backward direction (Lemma 3.1(ii); this uses the two-sided natural extension). Ψ-invariance of the limit follows by telescoping, z is dense in Y almost surely by Lemma 3.1(i), and the contradiction is the same.

Then count as in Lemma 3.1(vi): the radius-R window of z_j and the bit determine the radius-R window of z_{j+1}, so the window sequences form a forest with at most 2^{2R+1} roots, which forks only at free steps or at violations. The number of free steps in [−h, 0) is qh + o(h) by Lemma 3.1(ii). Splitting mass at forks gives |Φ⁻_h| ≤ 2^{2R+1}·2^{qh + εh + o(h)}; let ε → 0. ∎

**Lemma 9.6.** p_{Y₀}(s) ≤ 128·s·Σ_{j=1}^{h(s)} |Φ⁻_j| ≤ s^{1 + q·log 2/log a + o(1)}, where h(s) = log_a s + O(1) and a = 71/50.

*Proof.* Take an occurrence of a factor of length s > 6 in a point y ∈ Y₀, and project its interval back along Δy ∈ Y_{−1}, Δ²y ∈ Y_{−2}, …: at depth j it meets the sites of Δ^jy whose j-tiles meet the interval. Let j be the first depth at which it meets at most six sites; j ≥ 1. If the interval meets at least seven sites at depth j′, it contains the j′-tiles of a complete triple of consecutive sites, which contains a 2; so c·a^{j′} ≤ s, and j ≤ h(s). At depth j − 1 the interval met at least seven sites, and a site has at most two children, so at depth j it meets at least four, hence has at least three internal j-boundaries. Record the 4–6 letters at depth j (at most 112 < 128 words), the phase string at the first of them, which lies in Φ⁻_j (recentre, §0.3), and the position in the occurrence of the first internal j-boundary (at most s values, however long the first tile is). The letters and the phase determine the concatenated j-tiles, and the position then determines the factor. The second inequality is Lemma 9.5. ∎

*Proof of Theorem 5(b).* π̂-almost every history is typical in the sense above, and so are its shifts by every integer (countably many conditions, by stationarity). So Lemmas 9.5–9.6 hold with Y₀ replaced by any Y_k, so ē(Y_{−j}) ≤ 1 + q·log 2/log a for every j. Take any spatially minimal Z ⊆ Y₀. Then T^jZ ⊆ T^jY₀ = Y_{−j} is spatially minimal, and q ≤ ½ gives (9.1): 1 + log 2/(2 log 1.42) = 1.988355… For the minimising history itself the exponent is at most 1 + q·log 2/log a. With Input (9.0), Lemma 9.6 holds with a = 1.49992 (for every a′ < 1.49992, which suffices), giving 1 + log 2/(2 log 1.49992) = 1.854868… ∎

### 9.5 Finite stacks: proof of Theorem 5(c)

*Superadditivity.* Cutting an (m + m′)-stack into its first m rows and its last m′ rows gives an m-stack and an m′-stack, since the last row of a stack is arbitrary. So B_s(m + m′) ≥ B_s(m) + B_s(m′), and b_s = lim B_s(m)/m = sup_m B_s(m)/m.

*(9.2), ≤.* Let π be stationary with natural extension (Y_i). Take x_{m−1} ∈ Y_{m−1} and x_i = Δ^{m−1−i}x_{m−1} ∈ Y_i. Factors of x_i lie in L(Y_i), so B_s(m) ≤ #{i < m : p_{Y_i}(s) ≥ s²}; take expectations.

*(9.2), ≥.* Take stacks of heights m_k → ∞ attaining B_s(m_k), pointed so that Δx_{i+1} = x_i, and let λ_k be their empirical row laws. A factor of length ℓ of x_i is smooth once i ≥ ℓ (its iterated derivatives are factors of the rows below, and |D(w)| < |w|), so every limit μ of λ_k is carried by X. It is Δ-invariant by telescoping (Δ is continuous on rows with runs at most 2). Passing is an open property of a point, so μ{pass} ≤ liminf λ_k{pass} = b_s. Then O_*μ is stationary (§4.5) and p_{O(x)} = p_x, so (O_*μ){p_Y(s) ≥ s²} ≤ b_s. The minimum is attained because {Y : p_Y(s) ≥ s²} is clopen.

*Under I,* b_s = 1[p_X(s) ≥ s²] = 1 for large s, by Theorem 5(a). *Under II,* take the ergodic minimiser π: b_s ≤ π{p_Y(s) ≥ s²} → 0 by Lemma 9.6 (p_{Y₀}(s) ≤ s^{1.99} for large s, for π̂-almost every history) and dominated convergence. So (9.3) with any fixed threshold θ ∈ (0, 1), which says b_s ≥ θ for arbitrarily large s, holds under I and fails under II. ∎

### 9.6 Keys and factors: proof of Theorem 6

**Lemma 9.7.** Assume Input (9.0), with constants c, C. For x ∈ X, n ≥ 1 and ℓ ≤ c·1.49992ⁿ,

  p_x(ℓ) ≤ 8·Σ_{κ∈K_n(x)} |W_n(κ)| ≤ 8C·1.50008ⁿ·|K_n(x)|.

*Proof.* An occurrence of a factor of length ℓ starts inside the n-tile of some cut m of Δⁿx. Record the key at m, the offset in its tile, and the letters at the cuts m + 1, m + 2, m + 3 (eight possibilities). The keys at those cuts follow from the phase update g (§0.3), and one of the three letters is a 2, so their tiles cover at least c·1.49992ⁿ ≥ ℓ letters after the tile of m. So the record determines the factor. ∎

*Proof of Theorem 6.* *Theorem 4's hypothesis ⟹ (P).* For any x ∈ X, a window of 2ⁿ cuts of Δⁿx is a smooth word W of length 2ⁿ, and its 2ⁿ + 1 cut phases visit each phase at most F_n(2ⁿ) times, so x has at least 2ⁿ/F_n(2ⁿ) distinct n-keys. If F_n(2ⁿ) ≤ 2^{(½−δ)n} for infinitely many n, then κ_min(n) ≥ 2^{(½+δ)n} for those n.

*(C) ⟹ (P).* Choose n with c·1.49992^{n−1} < ℓ ≤ c·1.49992ⁿ. Lemma 9.7 at a point attaining κ_min(n) gives κ_min(n) ≥ p_min(ℓ)/(8C·1.50008ⁿ). If p_min(ℓ) ≥ ℓ^{θ*+δ}, then since ℓ^{θ*} ≥ c′·2^{n/2}·1.50008ⁿ, κ_min(n) ≥ 2^{(½ + δ·log₂1.49992)n − O(1)}.

*(P) ⟹ Dekking.* Suppose Dekking's conjecture fails. Then K misses a typed key (Corollary 0.4(a)), the ranks of factors of K are bounded (Lemma 0.5), and §8 gives a history (Y_i) in 𝒮_{X_K} as in Lemma 3.1, with q ≤ ½. For x ∈ Y_n the chain Δⁿx, …, x, shifted to run starts, is a first-child path of length n from a point of Y₀ inside the history, so by Lemma 3.1(vi) every phase at a cut of Δⁿx lies in Φ_n. Keys are (letter, phase), so κ_min(n) ≤ |K_n(x)| ≤ 2|Φ_n| ≤ 2^{n/2 + o(n)} for every n, and (P) fails.

*The exponent 1.85487.* Under II, Theorem 5(b) with Input (9.0) gives a spatially minimal Z with p_Z(ℓ) ≤ ℓ^{1.85487 + o(1)}, and p_min(ℓ) ≤ p_Z(ℓ). Since 1.85487 < θ*, (C) implies I. ∎

(The refereed version of Theorem 6 obtained "(C) ⟹ Dekking" through (P); the observation that Theorem 5(b) with the band gives the stronger conclusion I, at a lower threshold, is the referee's.)

### 9.7 Proof of Theorem 7 and Proposition 9.1

*(i) ⟹ (ii): padded markers.* Let x be LR with constant C. Fix h. For an h-start of x with source letter at cut m of Δ^hx, build markers μ₀, …, μ_h: μ₀ is the letter at m; μ_{k+1} is the expansion of μ_k in the next row, with one more letter of the actual row appended at each end. The appended letters are singleton exterior runs, so D(μ_{k+1}) = μ_k and every run of μ_{k+1} other than the end letters is complete. By induction, any occurrence of μ_h in any point y ∈ X certifies an h-start of y at the marked offset, with the same key (the colours are read from the letters of the markers).

*Margins.* Claim: μ_k lies inside the k-tiles of the seven letters of Δ^hx at cuts m − 3, …, m + 3, with at least three letters of the current row to spare on each side. For k = 0 the margins are the three neighbours. If a margin has at least three letters, its expansion has at least four (three adjacent letters of a smooth word contain a 2), and the appended pad uses one, leaving at least three. So each marker lies in seven consecutive h-tiles.

*Count.* Let l be the shortest marker length among h-starts of x. Every interval of length Cl contains a shortest marker, hence an h-start, so every h-tile has length at most Cl + 1 and every marker at most 7(Cl + 1). One interval I of length 7C(Cl + 1) contains every factor of x of that length, hence every marker, so every key of x is certified at an h-start in I. Seven consecutive h-tiles span at least l letters (they contain the marker of the middle one), so I contains at most 7(7C(Cl + 1)/l + 2) ≤ 7(7C(C + 1) + 2) h-starts. So |K_h(x)| is bounded independently of h.

*(ii) ⟹ (iii): graphs.* Take a witness x for n. For 1 ≤ k ≤ n let Γ_k have vertex set K_k(x) (the decorations "letter and remaining phase string down to x" of the sites of Δ^kx), with the letter as label, the first phase bit as output bit, and an edge κ → κ′ when κ, κ′ are the keys at two adjacent cuts. A site with key (c; β t) has c children in Δ^{k−1}x, with letter 1 + β and keys (1 + β; t) and, if c = 2, (1 + β; g_{1+β}t), by the phase update g_c(β t) = (1 − β, g_{1+β}^c t). So the children are determined by the key, bits alternate along edges, every edge is realised by an adjacent pair whose children are adjacent, and every vertex lies on a two-sided path (the rows are bi-infinite). The successor of a key is determined by the next letter, so each vertex has at most two successors. Hence the number of isomorphism types of such graphs with at most C₀ vertices, with labels, bits and edges, is at most J(C₀) = Σ_{r=1}^{C₀} [4(r + 1)²]^r. If n > J(C₀), two of Γ_n, …, Γ₁ are isomorphic, say Γ_k ≅ Γ_{k′} with k > k′, by an isomorphism preserving labels, bits and edges. Then G_i = Γ_{k−i} (0 ≤ i < k − k′), with the children map from Γ_{k′+1} composed with the isomorphism Γ_{k′} → Γ_k, is a cycle (9.4). Conversely, without an LR point no such cycle exists, so max_{h≤n}|K_h(x)| > C₀ whenever n > J(C₀) = exp(O(C₀ log C₀)), which gives the bound c·log n/log log n.

*(iii) ⟹ (iv): a substitution.* Composing the children maps around the cycle gives a nonerasing substitution σ on the vertices of G₀ that maps paths to paths. The labels along σⁿ(v) spell a tile word W_{pn}(a(v); t), so they are smooth. Some vertex has label 2: along a two-sided path of G_{p−1} the bits alternate, so the children (vertices of G₀) carry both labels. The labels along any path have no three equal in a row, so a vertex whose image ever has length at least 2 grows without bound (a tile word of length 2 reaches length 3 within two steps, and then |W_{j+1}| ≥ |W_j| + ⌊|W_j|/3⌋); a vertex with bounded images stays a single vertex of label 1 at every step. Call such vertices B; σ maps B into B letter by letter, and at most two B's are adjacent in any image. Every growing vertex has a growing vertex in its image. Take a terminal strongly connected class of growing vertices for the relation "occurs in the image", pass to a power τ = σ^r and to one cyclic class A, so that the incidence matrix of τ on A is primitive, τ maps A into words over A ∪ B, and |τⁿ(a)| → ∞ for a ∈ A. Let l_n and L_n be the least and largest |τⁿ(a)|, a ∈ A. Primitivity gives j with l_{n+j} ≥ L_n, and l_{n+j} ≤ D·l_n with D the largest length of a τ^j-image, so L_n ≤ D·l_n.

Let W be the set of factors of the words τⁿ(a), a ∈ A. For a length s choose n least with l_n ≥ s; then L_n = O(s). A word u ∈ W of length s lies in τⁿ(v) for a word v ∈ W of length at most 8 (a shortest covering interval meets at most two A-letters, since a complete interior A-image is already longer than s, and at most two B's lie in each gap or end), and by primitivity all such v occur in τ^t(a) for one fixed t and every a ∈ A. So u occurs in every τ^{n+t}(a), which has length O(s), and these images cover every interval of length C′·s in high iterates (between them lie at most two B's). Hence the subshift defined by W is minimal and LR. Its letter projection Z is minimal, LR, and contained in X (its words are factors of tile words). Since τ is pr lifts with marked first children, every z ∈ Z is Δ^{pr} of a point of Z, so Z ⊆ T^{pr}Z, and T^{pr}Z = Z by minimality of T^{pr}Z. Z ≠ X because p_Z(s) = O(s) while p_X is superlinear (Theorem 5(a)). (iv) ⟹ (i) is immediate.

*Consequences.* Let Z be as in (iv), with T^{p′}Z = Z. Each T^iZ is proper (T^iZ = X would give Z = T^{p′−i}X = X), so the uniform law on T^iZ, 0 ≤ i < p′, is a stationary subshift law on proper subshifts: alternative II. The union of the T^iZ is a subshift Y with ΔY ⊆ Y, and Y ≠ X by Proposition 9.1, since each T^iZ is closed with Δ^{p′}T^iZ = T^iZ. For the bias: if every spatially invariant probability on X were balanced, then by the usual empirical-measure argument |#₂(u) − #₁(u)| = o(|u|) uniformly over smooth u, so each of the pr lifts that make up τ would multiply long lengths by 3/2 + o(1), and |τⁿ(a)|^{1/n} → (3/2)^{pr}. But |τⁿ(a)| is comparable to the number of A-letters in τⁿ(a) (at most 2·#A + 2 letters of B), whose growth rate is the Perron root of a primitive integer matrix, an algebraic integer; (3/2)^{pr} is rational and not an integer. So some spatially invariant probability on X is not balanced. (Proposition 9.2 gives the same conclusion.) ∎

*Proof of Proposition 9.1.* Let U, V be nonempty open; we may take U = {x : x[−r, r] = u} for a smooth u and V a neighbourhood of a point y. Let y′ = E₁y, so Δy′ = y and the run of y′ at 0 is a 2. By Corollary 0.4(b) there is h₀ such that for every h ≥ h₀, u is a factor of some W_h(2; t). Lift y′ h times with the colours t at the tile of its letter at 0 (Lemma 0.1), and recentre at the centre of an occurrence of u inside that tile. The resulting point x lies in U, and since the origin lies in the h-tile of the letter at 0 of y′, Δ^hx = y′ and Δ^{h+1}x = y ∈ V. So U ∩ Δ^{−n}V ≠ ∅ for every n ≥ h₀ + 1. If F is closed, Δ^pF ⊆ F and F contains a nonempty open U, then for every nonempty open V and every large multiple n of p some x ∈ U has Δⁿx ∈ F ∩ V; so F is dense and F = X. A finite union of closed sets with empty interior has empty interior. ∎

### 9.8 Proofs of Propositions 9.2 and 9.3

*Lifting laws.* Let Y_i, Y_{i+1} be consecutive members of the cycle and μ a spatially invariant probability on Y_i. Put w(z, e) = 1[e = β_i(z)] at a step that is not free (Lemma 9.4) and w(z, e) = ½ at a free step, and define

  (L_iμ)(φ) = b(μ)^{−1} ∫ Σ_{e∈{0,1}} w(z, e) Σ_{s=0}^{z₀−1} φ(S^s E_e z) dμ(z).

This is a probability on Y_{i+1} (the inner sums have total weight z₀). It is spatially invariant: since S^{z₀}E_e z = E_{1−e}(Sz) and w(Sz, 1 − e) = w(z, e), the difference (L_iμ)(φ∘S) − (L_iμ)(φ) equals b(μ)^{−1}∫(ψ∘S − ψ) dμ = 0 with ψ(z) = Σ_e w(z, e)φ(E_e z). At a free step L_iμ is C-invariant, hence balanced.

*Window matrices.* Fix R at least the radius of every selector β_i (they are continuous, so each depends on a finite window). Let 𝒲_i be the set of words of length 2R + 1 in L(Y_i). For w ∈ 𝒲_i and an allowed bit e (the value of β_i on w, or both bits at a free step), expand w with the central run coloured 1 + e; each of the w₀ children of the centre has a window of radius R inside this expansion, because the R letters on each side expand to at least R letters. Let M_i[w, w′] count the pairs (e, child) whose window is w′. For μ on Y_i let v(μ)_w = μ{z[−R, R] = w}; then

  v(L_iμ) = v(μ)·M_i/(2^{free_i}·b(μ)), with b(μ) = Σ_w v(μ)_w·w₀,

where free_i ∈ {0, 1} marks a free step. The sets K_i of vectors v(μ), μ spatially invariant on Y_i, are nonempty compact convex, and v ↦ vM_i/(2^{free_i}⟨v, w₀⟩) maps K_i continuously into K_{i+1}. By Brouwer's theorem the composition around the cycle has a fixed point v₀ ∈ K₀. With v_{i+1} the successive images and b_i = ⟨v_i, w₀⟩ = b(μ_i) for laws μ_i realising them,

  v₀·M₀M₁⋯M_{p−1} = 2^f·∏ b_i·v₀,

so 2^f∏b_i is an eigenvalue of a nonnegative integer matrix, hence an algebraic integer.

*Proof of Proposition 9.2.* If every step were free, every lift would be allowed, so Y₀ would contain every tile word W_h(2; t) with h ≡ 0 (mod p), hence every smooth word (Corollary 0.4(b)), and Y₀ = X; so f < p. If every b_i were 3/2, then 2^f∏b_i = 3^p/2^{p−f} would be a rational non-integer algebraic integer, which is impossible. The outputs of free steps are balanced (above). Each μ_i is a spatially invariant probability on X. ∎

*Proof of Proposition 9.3.* (9.6) was proved in §9.3, so a free step gives superlinear complexity in every member. If there are no free steps, take one radius R exceeding every selector radius by at least one. Let the vertices of G_i be the words of length 2R + 1 in L(Y_i) with their central letter as label, the selector value as bit, and the words of length 2R + 2 as edges; send each vertex to the windows of radius R centred on its children, which the parent window and the bit determine. Bits alternate along edges (β_i∘S = 1 − β_i), edges concatenate because each is realised by an adjacent pair in a point of Y_i and its lift in Y_{i+1}, and every vertex lies on a two-sided path. This is a cycle (9.4). Every iterated image of a vertex occurs in the language of the target member (realise the vertex in a point and lift it through the cycle), so the minimal LR subshift built from it in §9.7 is contained in Y₀, and equals Y₀ by minimality. So Y₀ (and likewise each member) is LR, hence p(s) = O(s), which in turn forces f = 0 by (9.6). If TZ = Z (p = 1) and the step were free, Z would contain every lift of every point, hence every tile word, and Z = X; so a proper spatially minimal Z with TZ = Z has no free step and is LR. ∎

This is the analogue, for an arbitrary minimal subshift of X, of the statement of Cassaigne and Henry that a uniformly recurrent K omitting a smooth word is linearly recurrent [CH, Thm 1.40(ii)].

### 9.9 Proof of Theorem 8

Call a smooth word **avoidable** if some point of X omits it. X is minimal if and only if no smooth word is avoidable, because L(X) is the set of smooth words.

**Lemma 9.8.** Let u be smooth with v = D(u) ≠ ε (§0.1), and let γ be the colour of the first run of u that D keeps. For x ∈ X with x = S^sE_b(Δx), u occurs in x if and only if v occurs in Δx at some position j with 1 + (b + j mod 2) = γ. Consequently, if v is unavoidable, then u is avoidable if and only if some spatially minimal Z ⊆ X has the property that in every point of Z all occurrences of v lie at positions of one parity.

*Proof.* In an occurrence of u, every run that D keeps is a complete run of x: interior runs are bounded by other letters, and a kept exterior run has length 2. So the kept runs are consecutive runs of x with lengths v, the first of colour γ. Conversely, if v occurs in Δx at position j and run j of x has colour γ, the runs j, …, j + |v| − 1 of x spell the kept part of u, and a deleted exterior singleton of u is the adjacent letter of the neighbouring run, which has the opposite colour. Run j of E_b(Δx) has colour 1 + (b + j mod 2).
If x omits u, let Z be a spatially minimal subset of O(Δx) = T O(x). Every z ∈ Z is Δx′ for some x′ ∈ O(x), and x′ omits u; if v occurred in z at positions of both parities, one of them would have the colour γ in x′. Conversely, given such a Z, take z ∈ Z: v occurs in z (it is unavoidable), all at one parity, and for the bit b that gives those positions the colour other than γ, E_bz ∈ X omits u. ∎

The same lifting of both-parity occurrences is, for one-sided smooth sequences, Henry's Lemma 8.2.2 [He], and the induction below is the two-sided form of his induction on word length in the proof of Theorem 8.1.5 [He].

*Proof of Theorem 8.* Suppose X is minimal and β: X → {0, 1} is continuous with β∘S = 1 − β; then β depends on a window of radius r. For any word w of length 2r + 1, all occurrences of w in a point x have positions of one parity (β(S^jx) = β(x) + j mod 2 takes the value fixed by w). Take a point z containing w, the two lifts E₀z and E₁z = CE₀z, and in E₀z a factor U covering the expansion of that occurrence of w with one complete run on each side; then CU covers the corresponding part of E₁z. By minimality U and CU occur in one point x. Reading complete runs back, w occurs in Δx at two run indices whose runs in x have opposite colours, that is, at positions of opposite parity, which contradicts the parity of w in Δx ∈ X.

Conversely, suppose X is not minimal and let u be a shortest avoidable word. The words with D(u) = ε are 1, 2, 12 and 21, which every point of X contains; so v = D(u) ≠ ε, and |v| < |u| (§0.2, proof of Lemma 0.3), so v is unavoidable. Lemma 9.8 gives a spatially minimal Z in which v occurs in every point at positions of one parity. As Z is minimal, v occurs in each point of Z with gaps bounded by some G, so the parity β(z) of the positions of v in z is determined by z[0, G + |v|) and is continuous, and β∘S = 1 − β. ∎

The second write-up proves the same equivalence differently: through the rank, using the step D(V) = ∅ of the proof of [OM, Lemma 2.1] for arbitrary words, Steps 1, 2 and 4 of the proof of [OM, Theorem C] for spatially minimal Y ⊆ X with bounded rank on L(ΔY), and the tile-embedding Lemma 0.3. Neither proof bounds the length at which parity pins must disappear. A shortest avoidable word u = a′Wb′ of length at least 3 has a bispecial interior W, since a′W and Wb′ occur in the avoiding minimal system together with their other extensions; this reduces the induction to the first parity pin, which is the open step.


---

## Appendix A. Where the integers 1 and 2 enter

The run bound gives the distance-two endpoint move (§2.1), the one- or two-letter runs read by the pullback (§7.1), the four-letter margins (§7.3) and the singleton pads that make U_h read back exactly (§5.2). The invertible map (d₁, d₂) ↦ (d₁ + d₂, d₁) of (0.1) drives q ≤ ½ (§3 (iii)), key forcing and Proposition 2.2. Over {1, 3} the corresponding map is (d₁ + d₂, d₁ + d₂), which is not invertible, and there alternative II holds (Prior art).

In §9 *(version 2)*: the growth estimate (Lemma 9.2) uses that v_i differs from 1 by a zero-one indicator and that equal adjacent pairs cancel; the projection count (Lemma 9.6) and the substitution of §9.7 use that a site has at most two children; the markers of §9.7 and Lemma 9.8 use that only an exterior singleton run can be incomplete; Theorem 5(b) uses q ≤ ½, hence the invertible map (0.1); and Proposition 9.2 and the bias in Theorem 7 use that complementary runs have total length 3 and that the balanced mean 3/2 is not an integer. Over {1, 3} the balanced mean is the integer 2 and this obstruction disappears (Remark 9.1).

## Appendix B. Computation: avoidance pullbacks of short words

*[Not in the refereed version as a claim: the referee of Theorems 1–3 ran this scan, with an extra graph-minimisation step, and reported it as uncertified; it is rerun here without minimisation. No theorem above depends on it.]*

`code/avoidance_scan.py` applies the procedure of §7.1 without tags: G₀ is the automaton of words omitting u anywhere, and G_{r+1} = trim B(G_r). For every smooth word u of length at most 26 (3,810 words) and for the markers U₀, …, U₈ (|U₈| = 129), the graph becomes empty; the largest number of steps is 18 for words of length ≤ 26 and 24 for U₈, and the largest graph has 7,592 and 338,544 vertices respectively (`expected/avoidance_scan.expected`). By the argument of §7.2 (which does not use the tags), emptiness means that every long enough smooth word contains u, hence every point of X contains u. So, *[not in the refereed version]*, **every subshift of X contains every smooth word of length at most 26, and the markers U₀, …, U₈**; in particular d(U_h) = 1 for h ≤ 8. A proper subshift Y with ΔY ⊆ Y, or a stationary law on proper subshifts, would have to omit only longer words. This says nothing about the limit h → ∞, which is all that Theorem 2 sees. The referee's scan also found the tagged version (u at all four tags) empty for all smooth words of length ≤ 17; that would extend Theorem 3 to every path and M ≤ 8, but it is not rerun here and we make no claim.

## Appendix C. Computation: phase-visit counts

*[Version 2. The program and its outputs come from the write-up of Theorem 6; its referee reran it, matched the stored output byte for byte, and confirmed the values of F_n(2ⁿ) below with an independent program. No theorem depends on it.]*

`code/dnr2.cpp` enumerates all smooth words W of length R (34, 142, 782, 4302, 27706 and 176138 words for R = 8, 16, …, 256) and all entering phases y ∈ {0,1}ⁿ, and computes the quantity F_n(R) of Theorem 4 (the largest number of visits to one phase among the R + 1 cut phases g_{W[0,p)}y; F_n is nondecreasing in R because smooth words extend to the right, so length exactly R suffices). It also prints the least number D_n(R) of distinct phases at the R departure cuts, and a witness for each value.

  n:         3   4   5   6   7   8
  F_n(2ⁿ):   3   3   4   5   7   9
  2^{n/2}:  2.8  4  5.7   8  11.3  16

So F_n(2ⁿ) = 3, 4, 5, 7, 9 for n = 4, …, 8 (and F₃(8) = 3).

`check.sh` reruns n = 3, …, 7 (about two seconds; `expected/phase_visits.expected`); `check.sh --full` adds n = 8 (about a minute on four cores; `expected/phase_visits_n8.expected`). The values lie below 2^{n/2}, but the o(n) term in Theorem 4 is ineffective, so no finite computation bears on its hypothesis; the table is test data.

## References

- [BD] V. Berthé, V. Delecroix, *Beyond substitutive dynamical systems: S-adic expansions*, RIMS Kôkyûroku Bessatsu B46 (2014), 81–123; arXiv:1309.3960. Definition 5.1, Theorem 5.2.
- [CH] J. Cassaigne, R. Henry, *The complexity of smooth words over binary alphabets*, arXiv:2603.10733 (preprint, v6). Conjecture 1.16, Theorem 1.30, Theorem 1.31, Corollary 1.38, Theorem 1.40, Proposition 5.1.
- [De95] F. M. Dekking, *What is the long range order in the Kolakoski sequence?*, Report 95-100, TU Delft, 1995; in *The Mathematics of Long-Range Aperiodic Order* (R. V. Moody, ed.), NATO ASI Ser. C 489, Kluwer, 1997, 115–125.
- [He] R. Henry, *Complexité et minimalité pour les substitutions et les mots lisses*, PhD thesis, Aix-Marseille Université, 2026; HAL tel-05785290. Prop. 6.1.12, Conjecture 7.0.1 (p. 89), Ex. 7.1.7, Cor. 8.1.4 (p. 110), Theorem 8.1.5 and its proof, Theorem 8.1.6 (p. 110), Lemma 8.2.2 (p. 111), Lemma 8.2.7 (p. 113).
- [JMPR] D. Jamet, I. Marcovici, L. Poirier, T. de la Rue, *Frequency of patterns in smooth sequences over the alphabet {1, 3}*, arXiv:2604.11387 (preprint). Definition 2.11, Proposition 2.14.
- [MWW] A. C. Mitchell, J. J. Walton, M. F. Whittaker, *Self-similarity and chain mixing of the full Kolakoski shift*, arXiv:2611.06878 (preprint, v2). p. 1–2, Theorem A, Lemma 2.3, Proposition 3.1.
- [OM] J. Paglino, *If the Kolakoski sequence misses a phase type, every ergodic law has a parity marker*, kolakoski-results, results/structure/omission-markers. §§0–2, Lemma 2.1, Theorem C (proof, Steps 1, 2 and 4).
- [SH] J. Paglino, *Invariant measures of the smooth Kolakoski hull*, kolakoski-results, results/structure/smooth-hull. §0.
