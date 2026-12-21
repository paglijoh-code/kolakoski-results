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

Version 3 adds §10, *Rates, palindromes and a hitting formulation*:

10. **One target (Theorems 9–10).** Two explicit maps σ (shift) and Υ act on binary rays, the ray at a cut recording the letter after it and its first-child colours. Minimality of X, alternative I, N and the existence of a linearly recurrent point of X are equivalent, respectively, to: for every d, one cost at which every ray is mapped to a ray beginning with 1^d 2; such hits at a density-one set of costs, uniformly; a hit for each ray; and a finite orbit of one ray. X is minimal if and only if every minimal subshift of X contains arbitrarily long palindromes, and a minimal subshift with arbitrarily long palindromes has third derivative equal to the orbit closure of the centred Kolakoski point.
11. **Two growth rates (Theorem 11, Proposition 10.1).** The shortest and the longest n-fold expansions of a letter 2 have lengths λ₋^{n+o(n)} and λ₊^{n+o(n)}, where λ₋ and λ₊ are the least and the largest mean letter of a law fixed by the Palm derivative. λ₋ ≤ 3/2 ≤ λ₊, both lie in [1.49992, 1.50008], and if λ₋ = λ₊ then X has no proper minimal Δ-periodic subshift (in particular no linearly recurrent point). An exact recursion reduces the summability of the ratio of the two lengths to the discrepancies of expansions near the length extremes.
12. **Reformulations of λ₋ = λ₊ (Theorems 12–15).** A closed-path test on a graph with two edges per state, whose value Θ satisfies G/2 ≤ Θ ≤ 2G with G = log(λ₊/λ₋), and its finite truncations; one-sided finite certificates for each rate; a bounded ratio of the two lengths ⟺ a solution of one eigenvalue equation that is bounded above and away from zero; an entropy formula for λ₊; and two explicit witnesses, one of which any gap must produce.
13. **A self-similar measure (Theorems 16–17).** The lengths of the expansions of a 2 are the cylinder masses of the unique stationary law ν of an iterated function system with exact overlaps. The ratio of the two lengths is bounded exactly when the density of ν with respect to the fair measure is bounded above and below, and the two rates are equal exactly when ν has uniform local dimension 1. ν is either equivalent or singular to the fair measure, with a square-sum criterion.
14. **The entropy inequality for special laws (Theorems 18–20).** The inequality equivalent to λ₊ = 3/2 holds strictly for every reflection-symmetric law (whose mean excess cost is then at least 73/102), quantitatively near symmetry, for laws with positive transitions and memory variation δ_d with Σδ_d < ∞ and liminf 2^d δ_d = 0 (including positive finite-order Markov laws), and for stationary Markov laws of order at most two. It is sharp, so a proof in general must be exact at an extremal law, which numerically lies far from symmetry.

None of these settles Dekking's conjecture, and we do not know whether Γ is 0 or 1.

**Status.** Every theorem is proved here. Theorems 1–3, Corollary 1.1 and Proposition 6.1 were refereed blind by one independent referee, and Propositions 2.1–2.2 by two; the minimising-history lemma (§3) and Theorem 4 were refereed blind twice (once in an earlier form, once in the form used here); no step was found wrong and no gap was found. All referee repairs are applied, in particular: the passage from positive mass to full mass by ergodicity (§4.1, §4.4); the scope of the uniform forcing statement (§3, (v)); the up-front statement that alternative I is stronger than Dekking's conjecture (abstract and Corollary 1.1); Dekking's exact convention for finite derivatives (§0.1); the trimming loss and margins in §7. The tile-embedding lemma (Lemma 0.3), which earlier versions of this argument used as an unproved input, is proved here; the proof was written and checked by the second referee of Theorem 4. The two descriptions of the minimising history (for X in Theorem 1, for K's hull in Theorem 4) come from two refereed write-ups of one argument; joining text is marked. Text added for readability that no referee saw is marked *[Not in the refereed version]*. `check.sh` reruns the computations.

**Status of version 2 (§9).** Theorem 5, Theorem 7, Propositions 9.1–9.3 and the proof of Theorem 8 given here come from one write-up, refereed blind once; Theorem 6, its computation (Appendix C) and a second proof of Theorem 8 come from an independent write-up, refereed blind once. No step was found wrong and no gap was found in a stated result. Repairs applied: the order of quantifiers, the single fixed history and the backward genericity in Lemma 9.5; the margin induction for the markers in §9.7; the output bits included in the graph count J(C₀); the order of the hypotheses in Theorem 6 (Theorem 4's hypothesis ⟹ (P) ⟸ (C), not "(C) is weaker"); the inputs of the second proof of Theorem 8 named exactly; and, on a referee's recommendation, the band form of Theorem 5(b), which upgrades the conclusion of Theorem 6 to alternative I. The two write-ups overlap in Theorem 8 and in Theorem 5(b) ⊇ Theorem 6; both are credited.

**Status of version 3 (§10).** Theorems 9–11, Proposition 10.1 and Lemma 10.4 come from one write-up (Lemma 10.4 from the write-up behind §9), Theorems 12–15 from a second, Theorems 16–17 and Proposition 10.2 from a third, and Theorems 18–20 from a fourth; each was refereed blind once. No step was found wrong. The referee of the third write-up found two gaps in stated proofs and closed both (Theorem 17(a) and (b) below), and one gap in a converse, which is omitted; no gap was found in the other three write-ups' results stated here. Repairs applied: the ray at a cut includes the letter after the cut, the convention under which (10.1) holds (the referee checked (10.1) numerically; §10.0, Lemma 10.1); the invariant and the bounded start of the growing double (Lemma 10.2); the interior-ancestor estimate in Theorem 9(iv) and the use of T-invariance of spatial minimality in Theorem 9(i); the exact scope of the exclusion in Theorem 11(c), and the remark that finite tables cannot decide whether λ₋ = λ₊; the lower bound G/2 ≤ Θ in Theorem 12(a); the closing argument through prefix agreement after l labels, the one-term truncation error and the repetition argument (§10.7); the one-sided certificates of Theorem 12(c), added on the referee's recommendation with the referee's proof; regular conditional laws and the use of Kac's formula in Theorem 14; the embedding of smooth words and the conditional fairness of colours in Theorem 15; the monotonicity of the extreme cylinder densities in Theorem 17(a), without which the proof gives only the square of the ratio; the referee's proof that ν ≪ 𝔪 implies 𝔪 ≪ ν, replacing an invalid symmetric argument (Theorem 17(b)); the injectivity of the maps χ_{k,i}; the exceptions to the exact two-fold overlap; the citations for Weakley's conjecture and for the {1, 3} substitution; in Theorems 18–20, the quantified size of the excluded neighbourhood of symmetry and the sharpness of (10.8) (Remark 10.3), the reason some section of ρ changes a letter, the choice of a starting prefix of positive mass, and the general forms of the cylinder identities in Theorem 20. Omitted: the converse of the discrepancy criterion in the third write-up (a gap; §10.9), its heuristic remarks on quasi-compactness and finite-type presentations, the fourth write-up's information-dimension identity and its consequences (correct, but not needed here) and its reformulation of the remaining case, results of the first write-up proved only at sketch level or not needed here, and the numerical tables of the write-ups.

**Disclosure.** Developed with the assistance of AI research tools; all proofs were checked by independent blind review and all computations rerun.

**Prior art.**
- *Dekking's conjectures.* Dekking conjectured that every smooth (C^∞) word occurs in K [De95], and, for the full Kolakoski shift X, that it is minimal and uniquely ergodic: "Dekking conjectured that the spaces X and Σ are strictly ergodic; namely, minimal and uniquely ergodic" [MWW, p. 1]. Mitchell, Walton and Whittaker call minimality "a crucial barrier" and note that even topological transitivity of X is open; they prove that X is chain mixing [MWW, p. 1–2, Theorem A]. Cassaigne and Henry conjecture that over mixed alphabets every smooth sequence contains every smooth word [CH, Conjecture 1.16]; this implies minimality of X. Henry's thesis states the same conjecture and says of it: "Nothing is known about this conjecture" [He, p. 89, Conjecture 7.0.1]; the thesis does not consider the two-sided hull or its minimality. Cassaigne and Henry also show that if K is uniformly recurrent and omits a smooth word then K is linearly recurrent and morphic [CH, Theorem 1.40(ii)].
- *Same-parity alphabets.* There the analogue of alternative II holds, so the zero-one law is decided by the parity of the alphabet. Over {1, 3}, the smooth sequence E((13)^ω) is fixed by D² [He, Prop. 6.1.12], uniformly recurrent [He, Cor. 8.1.4] and misses the smooth word 33 [He, Ex. 7.1.7], so its orbit closure is a proper minimal subshift Y with Δ²Y ⊆ Y; every smooth sequence over a same-parity alphabet is uniformly recurrent [He, Theorem 8.1.5]. Jamet, Marcovici, Poirier and de la Rue split the {1, 3} smooth hull into subshifts X_τ indexed by the type sequence of the derivatives [JMPR, Definition 2.11, Proposition 2.14]; a constant τ gives a proper subshift mapped into itself by the derivative.
- *Lifting both parities.* The step "a word that occurs at both parities in the derivative gives both the word and its complement upstairs" (used in §4.3 and §4.4) is, for one-sided smooth sequences, Henry's Lemma 8.2.2(iii), with a bounded-gap version in Lemma 8.2.2(v) [He, p. 111].
- *Minimality of S-adic systems.* X carries an S-adic-type structure: the derivative is conjugate to a shift on codings by staggered substitutions [MWW, Prop. 3.1]. For S-adic words, minimality is equivalent to a weak primitivity of the directive sequence [BD, Theorem 5.2]. Alternative I is a density version of such a primitivity condition, required against every directive sequence (Remark 1.2); we know no S-adic result of this measure-theoretic kind.
- *Smooth words and their factors.* L(X) is the set of smooth words [MWW, Lemma 2.3], [CH, Theorem 1.30] (one-sided). The proof of the tile-embedding lemma (Lemma 0.3) is the usual induction on height used there; we found the tile form (a factor of an expansion of one letter, for prescribed colours) stated nowhere.
- *Own earlier work.* The rank and the key-forcing lemma are from our note [OM]. The opposite-parity score, Γ and its finite-height form (§2) are from the author's unpublished work and are proved here in full.
- *Complexity and recurrence (§9).* The factor complexity of smooth words is Ω(n^{2.7095}) and O(n^{2.7095+0.00023}) [CH, Thm 1.31, Cor. 1.38]; Theorem 5(a) is a weaker self-contained bound. The band (9.0) is from the letter-frequency bound [CH, Prop. 5.1]. Cassaigne and Henry prove that if K is uniformly recurrent and omits a smooth word, then K is linearly recurrent and morphic [CH, Thm 1.40(ii)]; Theorem 7 and Proposition 9.3 are statements of this kind for arbitrary points and minimal subshifts of X. Over same-parity alphabets the Δ-periodic smooth sequences are linearly recurrent and every smooth sequence has linear complexity [He, Cor. 8.1.4, Thm 8.1.6]; the {1, 3} contrast in Remark 9.1 is from Henry's thesis. The proof of Theorem 8 is the two-sided form of Henry's induction on word length with the both-parity lifting [He, Lemma 8.2.2, proof of Thm 8.1.5]. Mitchell, Walton and Whittaker prove chain mixing of (X, S) [MWW, Theorem A]; we found no statement about mixing of Δ.
- *Rates, palindromes and the length measure (§10).* The inequalities λ₋ ≤ 3/2 ≤ λ₊ and the fair mean 2(3/2)^{n−1} of the lengths of expansions of a 2 are elementary (complementary last colours). The nearest published statement about the spread of these lengths is Weakley's conjecture on bispecial lengths [We], [CH, Theorem 1.23, Conjecture 1.24] (Remark 10.2); the normalisation of (10.9) is the fair-average identity behind [CH, Theorem 1.31], so Theorem 16(b) is its measure-theoretic form. The point z_K is the classical two-sided fixed point built from K. The {1, 3} substitution of §10.11 and its Perron root are Baake and Sing's [BS]; the same-parity comparison is from Henry's thesis [He]. Uniqueness of the stationary law uses the backward-iteration principle [Le], [Hu]; singularity of distinct Bernoulli measures is Kakutani's theorem [Ka]; the martingale facts are standard [Du].
- **New, to our knowledge:** Theorem 1 and Corollary 1.1, Theorem 2, Theorem 3, Theorem 4 and Proposition 6.1; in version 2, Theorems 5–8 and Propositions 9.1–9.3 (for version 2 we rechecked our reading notes on [CH], [He], [MWW] and [JMPR]; no new search was run); in version 3, Theorems 9–20 and Propositions 10.1–10.2, except as stated in the previous item (for version 3 no systematic search was run; the referee of Theorems 16–17 knew of no such statement in [CH], [BS], Dekking's papers or the literature on random substitutions). Searches: arXiv API (all fields "kolakoski", newest 60; "smooth words"; S-adic minimality), the full texts of [MWW] v2, [CH] v6, [JMPR], [He], [BD], and our reading notes on the sources in the references.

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

## 10. Rates, palindromes and a hitting formulation

*[New in version 3.]* This section adds results from four further write-ups, each refereed blind once. First, minimality of X, alternative I, N and the cycle condition (9.4) all reduce to one hitting problem for two explicit maps on binary rays, and long palindromes force the orbit closure of the centred Kolakoski point (Theorems 9–10). Second, the extreme lengths of the n-fold expansions of a 2 grow at two rates λ₋ ≤ 3/2 ≤ λ₊, which are the extreme mean letters of laws fixed by the Palm derivative; if the rates are equal, X has no proper minimal Δ-periodic subshift (Theorem 11, Proposition 10.1). Several exact reformulations of λ₋ = λ₊ follow (Theorems 12–15). Third, the tower lengths are the cylinder masses of the stationary law of an iterated function system with exact overlaps (Theorems 16–17, Proposition 10.2). Fourth, the entropy inequality equivalent to λ₊ = 3/2 holds for laws near symmetry and for regular laws (Theorems 18–20). None of these results proves λ₋ = λ₊, alternative I or minimality of X.

### 10.0 Notation

- **Rays.** A ray is r = r₀r₁r₂… ∈ {1, 2}^ℕ; σ deletes the first letter and C exchanges the letters. For a letter c put g_c(iu) = (3 − i)·g_i^c(u) (i ∈ {1, 2}). Each g_c maps prefixes of length n to prefixes of length n bijectively and is a homeomorphism of rays. Under r_j = 1 + β_j this is the phase update of §0.3: crossing a letter c maps the string of first-child colours at the cut before c to the string at the cut after c.
- **The ray at a cut.** Let x₀, x₁, … be a chain of lifts in X (Δx_{j+1} = x_j, shifted to run starts as in §0.3). The ray at a cut of x_t **includes the letter after the cut**: r₀ is that letter, and r_j (j ≥ 1) is the colour of the run that expands its first-child descendant in x_{t+j}. So r is the infinite typed key (r₀; r₁ − 1, r₂ − 1, …) of §0.3 at that cut. The cut persists in x_{t+1}, as the boundary between the runs that expand the two letters next to it, and its ray there is σr. (The pasts of Lemma 9.3 and the strings g_W act on strings that exclude the letter; we keep the two conventions apart.)
- **Transitions.** A cut between two unequal letters is a **transition**. Exactly one of the two letters is a 2 (the **double** of the transition). It is on the right if and only if r₀ = 2. In the next row the double has two equal children, so the cut between them is not a transition; one row later it is one.
- **Expansions of a 2.** An **orientation ray** v ∈ {1, 2}^ℕ at a letter 2 lists the colour v_j of the first run of row j + 1 of its expansions. Write W_n(v) = W_n(2; v₀ − 1, …, v_{n−1} − 1) (§0.2) and L_n(v) = |W_n(v)|, which depends only on v₀, …, v_{n−2}. So L₀ = 1 and L₁ = 2. If the double of a transition with ray r is on the right, its orientation ray is σr. Put
  ℓ₋(n) = min_v L_n(v),  ℓ₊(n) = max_v L_n(v),
  so ℓ₋(1) = ℓ₊(1) = 2. For a word W put ω(W) = #₂(W) − #₁(W). Then |E_γ(W)| = |W| + #₂(W) = (3|W| + ω(W))/2, and replacing the last colour of an expansion by the other one replaces W_n(v) by C·W_n(v), which has the same length and the opposite ω.
- **Palm derivative.** For a spatially invariant probability μ on X put Λμ(φ) = ∫ 1[x₋₁ ≠ x₀]·φ(Δx) dμ(x), and Δ̂μ = Λμ/‖Λμ‖. Then Δ̂μ is a spatially invariant probability on X, and ‖Λμ‖ = 1/b(Δ̂μ) (the density of run starts is the reciprocal of the mean run length at a run start, which is the mean of (Δx)₀). Λ is linear, and Δ̂ is continuous. [Standard facts about Palm measures and induced systems.] μ is **Palm-fixed** if Δ̂μ = μ. b(μ) is the mean letter, as in §9.0.
- **The centred Kolakoski point** z_K and its orbit closure A_K = O(z_K) are defined in §10.3. (We avoid "J", which is used in §9.7.)
- Spatially minimal, T-periodic, cycles, free and determined steps, alternatives I and II, and N are as in §§1, 9.0 and Corollary 1.1.

### 10.1 Statements

**Two maps on rays.** Define

  Υ(r) = g_{r₁}(σ²r) if r₀ = 2,  Υ(r) = g_{3−r₁}^{−1}(σ²r) if r₀ = 1. (10.1)

Give σ cost 1 and Υ cost 2. For t ≥ 0 let 𝒪_t(r) be the set of images of r under compositions of σ and Υ of total cost exactly t (𝒪₀(r) = {r}); the (σ, Υ)-orbit of r is the union of the 𝒪_t(r). For d ≥ 1, say that **t hits d for r** if some member of 𝒪_t(r) begins with 1^d 2. By §10.2, σr is the ray of the same cut one row later and Υ(r) is the ray of the cut between the two children of the double, two rows later, which is then a transition. So every member of 𝒪_t(r) is the ray of a transition in row t of any chain of lifts that realises r at a transition of row 0. The first d + 1 letters of a member of 𝒪_t(r) depend only on r₀ … r_{t+d}.

**Theorem 9 (one target).** The following are equivalences.
- (i) X is minimal ⟺ for every d there is t such that t hits d for every r.
- (ii) Alternative I ⟺ for every d, sup_r n^{−1}·#{0 ≤ t < n : t does not hit d for r} → 0 as n → ∞.
- (iii) N ⟺ for every d and every r there is t such that t hits d for r.
- (iv) A cycle (9.4) exists (equivalently, by Theorem 7, X contains an LR point) ⟺ some ray has a finite (σ, Υ)-orbit.

In (i), if t works then so does every larger cost, since 𝒪_{t+1}(r) ⊇ 𝒪_t(σr). So, for given (d, t), the condition in (i) is a finite test on the words of length t + d + 1. In (ii) the converse holds even with the limit taken for each r separately. In (iii) t can be bounded by a function of d alone, by compactness of the space of rays.

*Remark 10.1.* (a) *One-sequence form.* (i) fails if and only if, for some d, there is one left-infinite sequence … a₋₂a₋₁a₀a₁ … a_d such that, for every t, no ray with prefix a[−t, d] is hit at cost t. (A word that misses at cost t, with its first letter deleted, misses at cost t − 1, since one may shift first; the lists of missing words are finite and nonempty, and König's lemma applies.) In this form the target row is fixed; in (iii) the starting row is fixed.
(b) *Prefix counts.* A cycle (9.4) exists if and only if, for some ray r and some k ≥ 1, at most k distinct words of length k occur as prefixes of members of the (σ, Υ)-orbit of r. (The orbit is closed under σ and contains rays beginning with each letter, since Υ(1^∞) begins with 21 and Υ(2^∞) with 1. If the count fails to increase from some length k to k + 1, each prefix of length k has a unique continuation in the orbit, so the orbit is finite. Conversely a finite orbit has bounded prefix counts.)

**Theorem 10 (palindromes).** Let Z ⊆ X be spatially minimal, and suppose that Z contains arbitrarily long palindromes, or arbitrarily long words w equal to the complement of their reversal. Then T³Z = A_K. Consequently:
- (a) A spatially minimal T-periodic Z with this property equals A_K. A_K is T-fixed, and if it is proper it has no free step and is LR (Proposition 9.3). In every spatially minimal T-periodic cycle other than A_K, and in particular in every cycle with both free and determined steps, both kinds of palindromes have bounded length, with one bound for all members of the cycle.
- (b) X is minimal if and only if every spatially minimal subshift of X contains arbitrarily long palindromes (equivalently, arbitrarily long words of one of the two kinds).
- (c) In a spatially minimal T-periodic cycle other than A_K, the strings of equal consecutive first-child colours (along chains of lifts inside the cycle) have bounded length. Hence there is c′ > 0 such that, within the cycle, every h-fold expansion of a letter, even of a 1, has length at least c′(71/50)^h.
- (d) If the ergodic minimiser π of §3 (Z = X) gives positive probability to subshifts with arbitrarily long words of one of the two kinds, then π = δ_{A_K}.

**Theorem 11 (two growth rates).** (a) The limits λ₋ = lim_n ℓ₋(n)^{1/n} and λ₊ = lim_n ℓ₊(n)^{1/n} exist, and

  λ₋ = min{b(μ) : μ Palm-fixed},  λ₊ = max{b(μ) : μ Palm-fixed}.

For every spatially invariant probability μ on X and n ≥ 1,

  ℓ₋(n)/3 ≤ ∏_{j=1}^{n} b(Δ̂^j μ) ≤ ℓ₊(n), (10.2)

and ℓ₋(n)/ℓ₊(n) ≤ 3(λ₋/λ₊)ⁿ.
(b) 71/50 ≤ λ₋ ≤ 3/2 ≤ λ₊ ≤ 79/50. With Input (9.0), 1.49992 ≤ λ₋ and λ₊ ≤ 1.50008.
(c) Let Z ⊊ X be spatially minimal and T-periodic, with cycle Y₀, …, Y_{p−1}, f free steps, and means b_i as in Proposition 9.2 (so 2^f∏b_i is an algebraic integer). Then λ₋^p ≤ ∏_{i<p} b_i ≤ λ₊^p. Consequently, **if λ₋ = λ₊, then X has no proper spatially minimal T-periodic subshift**: no cycle (9.4) and no LR point (Theorem 7), and no minimal periodic cycle with free steps.

*Scope.* The exclusion in (c) concerns spatially minimal periodic subshifts only. It does not exclude a proper T-periodic subshift that is not spatially minimal and has a determined step with no continuous selector, nor the case of alternative II without any proper periodic subshift. *Numerics.* By (b) the two rates differ, if at all, by a factor λ₊/λ₋ ≤ 1.000107; over 33 levels that is a factor of at most about 1.0035. So finite tables of ℓ±(n) (they are known exactly for n ≤ 33, with ℓ₊(n)/ℓ₋(n) growing slowly from 4.000 at n = 13 to about 4.109 at n = 33) cannot decide whether λ₋ = λ₊.

The rates are equal if the ratio ℓ₊(n)/ℓ₋(n) is bounded, or merely if log(ℓ₊(n)/ℓ₋(n)) = o(n). An intermediate condition is

  (Σ) Σ_{n≥1} ℓ₋(n)/ℓ₊(n) = ∞,

which follows from a bounded ratio and implies λ₋ = λ₊ (otherwise (a) makes the series converge).

**Proposition 10.1 (discrepancies near the extremes).** (a) For i ≥ 1, with W ranging over the i-fold expansions W_i(v) of a 2 and L_W = |W|, put

  u_i = max_W (|ω(W)| − 3(ℓ₊(i) − L_W))/ℓ₊(i),  v_i = max_W (|ω(W)| − 3(L_W − ℓ₋(i)))/ℓ₋(i).

Then u_i, v_i ∈ [0, 1], ℓ₊(i + 1) = ℓ₊(i)(3 + u_i)/2 and ℓ₋(i + 1) = ℓ₋(i)(3 − v_i)/2 exactly. With A_n = Σ_{1≤i<n} log((3 + u_i)/(3 − v_i)) = log(ℓ₊(n)/ℓ₋(n)),

  (Σ) ⟺ Σ_{k≥0} 2^k exp(−A_{2^k}) = ∞. (10.3)

In particular (Σ) holds if u_i + v_i ≤ 3/i + 3/(i log i) for all large i, and so if |ω(W)|/|W| ≤ 3/(2i) + 3/(2i log i) for all i-fold expansions W of a 2 and all large i. Only expansions W within |ω(W)|/3 of ℓ₊(i) or of ℓ₋(i) can make u_i or v_i positive.
(b) Expand a 2 or a 1, chosen fairly, n times with independent fair colours; let L_n be the length of the result, l_n = L_n/(3/2)ⁿ, δ_n = |ω|/L_n for the result, and α_n = E(l_n δ_n). Then α_n is nonincreasing and

  n·α_{n−1}² ≤ 18 log(ℓ₊(n)/(3/2)ⁿ). (10.4)

So λ₊ = 3/2 forces α_n → 0.

**Two edges at a double.** Reflecting the whole expansion of a 2 in space gives the expansion with orientation ray ρv, where

  ρ(iu) = i·C·g_i²(u).

ρ is an involution, fixes the first letter and changes the second, and L_n(ρv) = L_n(v). A **state** is a pair x = [v] = {v, ρv}; c₀(x) is its member with second letter 1 and c₁(x) = ρc₀(x). States carry the prefix metric of c₀. A **table** of memory d is a function of the first d letters of c₀(x); tables are taken strictly positive. For a member w of a state let k(w) be one plus the index of the first 2 in w (k(w) = ∞ if w = 1^∞), and y(w) = [σ^{k(w)}w]. The two members of [v] are the two children of the 2: following a child through singletons to its first descendant 2 takes k(w) rows and reaches a 2 whose state is y(w) (§10.7). If v₀ = 2 the two costs are 1 and 1; if v₀ = 1 they are 2 and some k ≥ 3, possibly ∞. For t > 1/2 and functions f ≥ 0 on states put

  𝒜_t f(x) = Σ_{w∈x, k(w)<∞} t^{−k(w)} f(y(w)),  𝒜 = 𝒜_{3/2},  e_f = log(𝒜f/f). (10.5)

For k ≥ 1 and i ∈ {0, 1} put χ_{k,i}(y) = [1^{k−1} 2 c_i(y)]; every edge x → y(w) with k(w) < ∞ has x = χ_{k(w),i}(y(w)) for exactly one i. A **closed path** is given by a cyclic list of labels (k_j, i_j), 0 ≤ j < r: the equations x_j = χ_{k_j,i_j}(x_{j+1}), x_r = x₀, have exactly one solution (§10.7). For a table f let Θ(f) be the supremum over closed paths of |r^{−1}Σ_{j<r} e_f(x_j)|, and Θ = inf_f Θ(f). For d ≥ 2 let Θ_d be the minimum, over tables of memory d with values in [1, (3/2)^d], of the maximum over the lists of length d³ with 1 ≤ k_j ≤ 3d of the same absolute average, where e_f is computed with only the terms of cost at most 3d in (10.5).

**Theorem 12 (a closed-path test).** Put G = log(λ₊/λ₋).
- (a) max{log(2λ₊/3), log(3/(2λ₋))} ≤ Θ ≤ 2G. Hence G/2 ≤ Θ ≤ 2G, and λ₋ = λ₊ if and only if Θ = 0.
- (b) Θ_d → Θ as d → ∞. Hence λ₋ = λ₊ ⟺ liminf_d Θ_d = 0. Exact vanishing at a finite d is impossible:
  Θ_d ≥ arsinh(((3/2)^{−d−3} − (3/2)^{−3d})/2) > 0.
- (c) (One-sided certificates.) λ₊ = inf{t > 1 : 𝒜_t f ≤ f for some table f} and λ₋ = sup{t > 1 : 𝒜_t f ≥ f for some table f}.

So the remaining step for λ₋ = λ₊ is an explicit inequality: for every ε > 0 and arbitrarily large d, one table of memory d for which the product of the local ratios 𝒜f/f along every listed closed path lies between exp(−εd³) and exp(εd³). Each certificate in (c) is a finite computation on a table of memory d (about 3d·2^d exact terms and one tail bound). *[Not a result: the referee's floating-point computation of one-sided certificates gave 1.4907 ≤ λ₋ and λ₊ ≤ 1.5083 at d = 10, much weaker than Input (9.0). By (b), a certificate of this kind can only ever give a strict band around 3/2.]*

**Theorem 13 (bounded ratio).** The following are equivalent.
- (i) sup_n ℓ₊(n)/ℓ₋(n) < ∞.
- (ii) There is a function f on states, bounded above and away from zero, with 𝒜f = f everywhere (no regularity is required).
- (iii) There are tables f_j with sup_j max f_j/min f_j < ∞ and ‖e_{f_j}‖_∞ → 0.

Moreover (Σ) holds if there are tables f_j and δ_j ↓ 0 with

  ‖e_{f_j}‖_∞ ≤ δ_j,  sup_j δ_j·(max f_j/min f_j)² < ∞. (10.6)

A solution in (ii) cannot be locally constant: if f ≥ 1, 𝒜f = f, and osc_l is the supremum of |f(x) − f(x′)| over states whose canonical members share l letters, then osc_{l+2} + (3/2)^{−2}osc_l ≥ (3/2)^{−l−3} for l ≥ 2; so osc_l is not o((3/2)^{−l}).

**Theorem 14 (an entropy formula for λ₊).** Call a Borel probability β on rays w with k(w) < ∞ **admissible** if E_β k < ∞ and the states [w] and [σ^{k(w)}w] have the same distribution. Then

  log λ₊ = max_β H_β(w₁ | [w]) / E_β k, (10.7)

where the conditional entropy uses a regular conditional law; given [w], the letter w₁ determines w. Consequently λ₊ = 3/2 if and only if every admissible β satisfies

  JS(β, ρ_*β) + log(3/2)·E_β(k − 1) ≥ log(4/3), (10.8)

where JS is the Jensen–Shannon divergence with equal weights and natural logarithms. Only β with E_β(k − 1) < log(4/3)/log(3/2) ≈ 0.7095 need to be tested. Theorems 18–20 (§10.10) prove (10.8) for laws near ρ-symmetry and for regular laws.

**Theorem 15 (two witnesses).** For a two-sided sequence (ξ_j)_{j∈ℤ} of spatially ergodic probabilities on X with Δ̂ξ_j = ξ_{j+1}, and t > 0, put w₀(t) = 1 and w_{j+1}(t) = t·w_j(t)/b(ξ_{j+1}) for all j ∈ ℤ. Then λ₋ = λ₊ if and only if neither of the following exists:
- (a) such a sequence with Σ_{j∈ℤ} w_j(t) < ∞ for some t ≠ 3/2;
- (b) a spatially ergodic ξ, a number 0 < t < 3/2 and n_i → ∞ with Δ̂^{n_i}ξ → ξ weakly and ∏_{j=1}^{n_i} b(Δ̂^jξ)/t^{n_i} → 1.

Moreover, if λ₊ > 3/2, then (a) holds for every t ∈ (3/2, λ₊), and for each such t there is a Palm-fixed law of mean t with full support on X and at most countably many spatially ergodic components; these laws can be chosen mutually absolutely continuous. So full support alone cannot exclude λ₊ > 3/2.

**The fair measure and the length measure.** Let 𝔪̃ be the uniform Bernoulli measure on rays and 𝔪 its image on states (the **fair measure**); ρ preserves 𝔪̃. Write [p] for the cylinder of rays with prefix p, and ν̃ for the ρ-symmetric lift ½Σ_i (c_i)_*ν of a law ν on states.

**Theorem 16 (the tower-length measure).** (a) *Duality.* For t > 1/2 and bounded measurable f, g ≥ 0 on states,
  ∫ g·𝒜_t f d𝔪 = ∫ f·ℒ_t g d𝔪,  ℒ_t g(y) = Σ_{k≥1, i∈{0,1}} (2t)^{−k} g(χ_{k,i}(y)).
Each χ_{k,i} is injective and 𝔪(χ_{k,i}E) = 2^{−k}𝔪(E). In particular ∫ 𝒜_t f d𝔪 = (2/(2t − 1))∫ f d𝔪, so a positive 𝔪-integrable solution of 𝒜_t f = f exists only for t = 3/2; and ℒ = ℒ_{3/2} is the transition operator of the random iterated function system that applies χ_{k,i} with probability 3^{−k}.
(b) *The length measure.* This system has exactly one stationary probability ν, and for every word p of length r ≥ 1

  ν̃[p] = L_{r+1}(p)/(2·3^r). (10.9)

The fair measure 𝔪 is the stationary probability of the same maps with probabilities 2^{−k−1}.

So 𝔪 and ν are the images of two Bernoulli measures on the coding space (ℕ × {0, 1})^ℕ under the same coding map, and the coding has exact overlaps: a state x equals χ_{k,i}(y) for at most two pairs ((k, i), y), one for each member w of x with k(w) < ∞. So the fibres of the coding map are binary trees, full except over the countable set of states from which a path of edges reaches [1^∞]. On the coding space the two Bernoulli measures are mutually singular [Ka]; all the difficulty lies in the overlaps.

**Theorem 17 (densities).** Write h = dν/d𝔪 when ν ≪ 𝔪.
- (a) sup_n ℓ₊(n)/ℓ₋(n) = ess sup h / ess inf h, read as ∞ unless ν ≪ 𝔪. Also log λ₊ = log 3 + lim_n n^{−1} log max_{|p|=n} ν̃[p] and log λ₋ = log 3 + lim_n n^{−1} log min_{|p|=n} ν̃[p]. So λ₋ = λ₊ if and only if max_{|p|=n} |log(2ⁿν̃[p])| = o(n), that is, every lower and upper dyadic local dimension of ν̃ equals 1, uniformly.
- (b) Either ν ≪ 𝔪 or ν ⊥ 𝔪; and ν ≪ 𝔪 implies ν ~ 𝔪.
- (c) The nonnegative f ∈ L¹(𝔪) with 𝒜f = f 𝔪-almost everywhere are exactly the multiples of h (zero if ν ⊥ 𝔪). Every bounded nonnegative solution of 𝒜f = f agrees 𝔪-almost everywhere with such a multiple. In particular a solution as in Theorem 13(ii) forces ν ~ 𝔪 with h and 1/h bounded.
- (d) With ω_n = ω(W_n(v)) and L_n = L_n(v): ν ≪ 𝔪 ⟺ 𝔪̃(Σ_n (ω_n/L_n)² < ∞) > 0 ⟺ 𝔪̃(Σ_n (ω_n/L_n)² < ∞) = 1. A sufficient condition is Σ_n E_{𝔪̃}[ω_n²]·(4/9)ⁿ < ∞.

So bounded ratio says that dν/d𝔪 exists and is bounded above and below. An integrable solution of 𝒜f = f, which is what Perron–Frobenius-type theorems produce, carries no L^∞ information: by (a), ℓ₊(n)/ℓ₋(n) is governed exactly by ess sup h/ess inf h. The individual extremal rays play no role, since L_n is a cylinder function.

**Proposition 10.2 (uniform balance).** Let ε(N) = sup{|ω(u)|/|u| : u smooth, |u| ≥ N}. (ε(N) → 0 is uniform balance in the sense of §9.0, by the empirical-measure argument of §9.7.)
- (a) If ε(N) → 0, then λ₋ = λ₊ = 3/2.
- (b) If Σ_n ε(c·(71/50)ⁿ) < ∞ for some (equivalently every) c > 0, then sup_n ℓ₊(n)/ℓ₋(n) < ∞.

Uniform balance implies Keane's frequency statement for K, so this route to equal rates is at least as strong as that statement.

*Remark 10.2 (the nearest published statement).* Weakley [We, Cor. 9], as restated by Cassaigne and Henry [CH, Theorem 1.23], bounds the complexity of smooth words between C₁n^ρ and C₂n^ρ, ρ = log 3/log(3/2), on windows L_i + 1 ≤ n ≤ ℓ_{i+1} + 1, where ℓ_i and L_i are the least and largest lengths of bispecial smooth words of height i. Weakley's conjecture is L_i ≤ ℓ_{i+1} [CH, Conjecture 1.24]. Those are lengths of bispecial words, not of expansions of a 2, and ℓ₊(n)/ℓ₋(n) ≈ 4.1 > 3/2 in the data, so the conjecture is not literally a bounded ratio; it is the nearest published statement about the spread of lengths at one height. Cassaigne and Henry prove their lower complexity bound [CH, Thm 1.31] through the *average* length in each generation; the normalisation Σ_{|p|=r} L_{r+1}(p) = 2·3^r of (10.9) is the same fair-average identity, so Theorem 16(b) is its measure-theoretic form.

### 10.2 The cut calculation

**Lemma 10.1 (rays at transitions).** Let x₀, x₁, … be a chain of lifts in X, and let r be the ray at a transition of x_t.
- (a) The cut is a transition of x_{t+1}, with ray σr.
- (b) The cut between the two children of the double is not a transition of x_{t+1}; it is a transition of x_{t+2}, with ray Υ(r) as in (10.1).
- (c) Every ray occurs: for every r there is a chain of lifts with a transition of x₀ whose ray is r.

*Proof.* (a) The runs that expand the two letters next to the cut have opposite colours, and the run after the cut is coloured r₁.
(b) *Double on the right (r₀ = 2).* Its children in x_{t+1} are r₁r₁. In x_{t+2} the first child expands to a run of colour r₂ (the cut of (a) has ray σr), so the string of first-child colours at the cut between the two children (which excludes the letter) is obtained by crossing the letter r₁: it is g_{r₁}(σ²r). In x_{t+2} this cut is a transition, and its ray (which includes the letter) is that string. *Double on the left (r₀ = 1).* Its children are (3 − r₁)(3 − r₁), followed by the first child r₁ of the letter after the cut. If z is the string at the cut between the two children, crossing the second child gives the string at the old cut: g_{3−r₁}(z) = σ²r. So z = g_{3−r₁}^{−1}(σ²r).
(c) Take x₀ ∈ X with a transition whose letter after the cut is r₀ (both letters occur in every point), and lift with the first-child colours r₁, r₂, … (Lemma 0.1). ∎

`code/rays_and_towers.py` checks (10.1) on 3000 random towers of height 9 (Appendix D).

**Lemma 10.2 (the growing double).** Let r be a ray, and consider a chain of lifts realising r at a transition of x₀.
- (a) *Bounded start.* Some composition of σ and Υ of cost at most 4 maps r to a ray r′ with r′₀ = r′₁. (If r_k = r_{k+1} for some k ≤ 4, apply σ^k. Otherwise r₀ … r₅ alternate; apply σ at most once to reach a ray beginning with 21212; Υ maps it to a ray beginning with 122, and σ then gives 22.)
- (b) At a transition with ray r′, r′₀ = r′₁, the double emits 22. Take as **root** the member of this 22 nearer to the transition, a 2 in the next row. Then, in every later row t, every cut of the descendant interval of the root, including the two exterior cuts, satisfies: a transition has its ray in 𝒪_t(r); a cut that is not a transition is one in row t + 1, with ray in 𝒪_{t+1}(r). From two rows after the root on, both exterior cuts are transitions.

*Proof of (b).* The outer cut of the root is the old transition, with ray σr′; the inner cut is the cut inside the 22, which becomes a transition one row later with ray Υ(r′). Induction on t: a transition persists with ray σ applied (Lemma 10.1(a)), and a non-transition becomes a transition with its ray in 𝒪_{t+1}(r) by the induction hypothesis. The new cuts of row t + 1 are the cuts between the two children of the 2s of row t. Every 2 has a transition among its two neighbouring cuts in the interval (222 is not smooth, and a 2 inside a 22 has a transition on its other side), and Lemma 10.1(b) at that transition gives the ray of the new cut in 𝒪_{t+2}(r). Costs are counted from r. ∎

The descendant interval of the root in row t is an expansion of a 2, of length at least c(71/50)^t (Lemma 9.2).

**Markers.** For every prefix p of length k there is a smooth word U with a marked position such that, in every chain of lifts, an occurrence of U at the marked position of a row x_s with s ≥ k − 1 certifies a transition in x_{s−k+1} whose ray begins with p, located at a position determined by the occurrence. (Realise p at a transition of a chain of lifts, and let U be a factor of row k − 1 with a collar long enough to decode the k − 1 derivatives below it and the intervening cuts, as for the padded markers of §9.7.) We may enlarge U to contain, in addition, the complete descendant intervals of the two letters next to the certified transition, so that an occurrence of U inside the descendant interval of the root of Lemma 10.2 certifies a transition that lies within the root's descendant interval of row s − k + 1, or on one of its exterior cuts. We may also make U longer than every tile W_j(2; ·) with j below any prescribed bound, so that U cannot occur in the first rows of an expansion.

### 10.3 The centred Kolakoski point

**Lemma 10.3.** (a) There is z_K ∈ X such that for every R there is n₀ with (E₀ⁿy)[−R, R] = z_K[−R, R] for all y ∈ X and n ≥ n₀. Moreover E₀z_K = z_K, Δz_K = z_K, z_K[−j] = z_K[j] for all j, and z_K[0, ∞) = K.
(b) If a transition of a chain of lifts has a ray beginning with 1^d 2, then d rows later the row agrees with C·z_K on [−R(d), R(d)] around the first-child descendant of the letter after the cut, where R(d) → ∞ depends only on d.
(c) A_K := O(z_K) satisfies T A_K = A_K. If C·z_K ∈ A_K, then A_K = X. So if A_K is proper, C·z_K ∉ A_K.

*Proof.* (a) After one application of E₀ the letter at 0 is 1 and the letter at −1 is 2. After two, the letter at 0 is a singleton 1 between two 2s (the block 2212 on [−2, 1]). From then on the fixed central block expands, with its central colour fixed, to a longer fixed block; since the letters at −1 and 1 are 2s, each expansion adds at least one letter on each side. This gives the uniform convergence, and E₀z_K = z_K, Δz_K = z_K. Expanding a block symmetric about a singleton central 1 of colour 1 gives a block of the same kind, so z_K is symmetric. Since E₀z_K = z_K, the runs of z_K from 0 on have lengths z_K[0], z_K[1], … and colours 1, 2, 1, …; this self-reading property with first letter 1 defines K.
(b) Centre the rows at the first-child descendants of the letter after the cut. If the ray begins with 1^d 2, rows t + 1, …, t + d − 1 are obtained from row t by applying E₀ at the centre, and row t + d by E₁ = C·E₀. Apply (a).
(c) T A_K = O(Δz_K) = A_K by §0.4. If C·z_K ∈ A_K, then C·A_K ⊆ A_K, so C·A_K = A_K. A complement-invariant subshift with T A_K = A_K contains both lifts of each of its points (Lemma 0.1), hence every tile W_h(2; b), hence every smooth word (Corollary 0.4(b)), and A_K = X. ∎

### 10.4 Proof of Theorem 9

**Lemma 10.4 (bounded hitting under N).** Assume N. For every smooth word U there is H such that, for every b ∈ {0, 1}^H, U is a factor of W_j(2; b) for some j ≤ H.

*Proof.* Otherwise, by König's lemma, there is an infinite string b with U not a factor of any W_j(2; b). Embed the rows in points of X and centre them along a descendant path through site 3 of W₇, as in the proof of (4.2), so that the margins grow without bound on both sides. A weak limit of the centred rows of large index gives a point x all of whose derivatives Δ^i x omit U (each window of Δ^i x is, for large j, a window of row j − i). The closure of the union of the orbit closures O(Δ^i x), i ≥ 0, is a subshift Y with ΔY ⊆ Y that omits U, so it is proper. This contradicts N. ∎

*Proof of Theorem 9.* Fix d, and let U_d be a marker (§10.2) for the prefix 1^d 2, enlarged as described there. An occurrence of U_d in row s of the root's descendant interval (Lemma 10.2) certifies a transition of row s − d, in that interval or on its boundary, whose ray begins with 1^d 2. By Lemma 10.2(b) this ray lies in 𝒪_{s−d}(r): s − d hits d for r.

(i) ⟹. If X is minimal, it is uniformly recurrent, so U_d occurs in every smooth word longer than some N_d. The root lies in a row at most 5, so its descendant interval in row s has length at least c(71/50)^{s−5}, uniformly in r. So every large cost hits d, for every r.
(i) ⟸. Let Z ⊆ X be spatially minimal and z ∈ Z. Choose t with t hits d for every r. Row 0 of the chain Δ^{t+d}z, …, Δz, z has a transition; its ray in this chain is known to length t + d + 1; extend the chain beyond z arbitrarily, which gives a ray r. A member of 𝒪_t(r) beginning with 1^d 2 is the ray of a transition of row t (Lemma 10.1), and its first d + 1 letters depend only on the chain up to z. By Lemma 10.3(b), z contains the central block of C·z_K of radius R(d). Letting d → ∞, C·z_K ∈ Z. So every spatially minimal subshift of X contains C·z_K, and they all coincide: X has a unique spatially minimal subshift Z₀. C·Z₀ and T Z₀ are spatially minimal (§9.0), so C·Z₀ = Z₀ = T Z₀. As in Lemma 10.3(c), Z₀ contains every tile W_h(2; b), so Z₀ = X, and X is minimal.
(ii) ⟹. Under I, by (4.2) and §4.3, d(U_d) = 1, and the fraction of levels j < n at which U_d is not a factor of W_j(b) tends to 0 uniformly in the string b and over translated windows of levels. The rows of the root's descendant interval are W_j(b′) for a string b′ read off the chain. With the bounded start (the root lies in a row at most 5) and the fixed decoding depth d, the misses among costs t < n are o(n) uniformly in r.
(ii) ⟸. Under II let π be the ergodic minimiser of §3 (Z = X); π ≠ δ_X (§4.4). We claim C·z_K ∉ Y for π-almost every Y. The event E = {A_K ⊆ Y} satisfies E ⊆ T^{−1}E (T A_K = A_K), so it is invariant mod π and π(E) ∈ {0, 1}. If C·z_K ∈ Y with positive probability, then z_K = Δ(C·z_K) ∈ TY, so π(T^{−1}E) > 0 and π(E) = 1. Then δ_{A_K} is a stationary law with ∫f dδ_{A_K} ≤ ∫f dπ, with equality only if Y = A_K almost surely (f is strictly increasing); by minimality of π, Y = A_K almost surely. Since π ≠ δ_X, A_K is proper, and C·z_K ∉ A_K (Lemma 10.3(c)), a contradiction. So some central block of C·z_K is absent from L(Y) with positive probability, and by Lemma 3.1(ii) it is absent from L(Y_j) for a positive density of j, in a history as in Lemma 3.1. Choose d with R(d) at least the radius of that block. Take z₀ ∈ Y₀ with a transition of ray r, and lifts z_j ∈ Y_j (Lemma 3.1(iv)). A hit at cost t would place the block in Y_{t+d} (Lemma 10.3(b)), so t misses d for a positive density of t, for this one r.
(iii) ⟹. Apply Lemma 10.4 to U_d inside the descendant interval of the root; U_d is longer than every tile of the first rows, so it occurs at a depth where it decodes to a hit.
(iii) ⟸. If N fails, let Y ⊊ X with ΔY ⊆ Y. If A_K is proper, take a chain of lifts inside A_K (T A_K = A_K), and if A_K = X, inside the proper subshift Y* = ⋂_n TⁿY, which satisfies T Y* = Y* (Δ is continuous and the intersection is decreasing). In the second case C·z_K ∉ Y*, since otherwise z_K ∈ T Y* = Y* and X = A_K ⊆ Y*. In both cases some central block of C·z_K is missing from every row, so, for d with R(d) at least its radius, no cost hits d for the ray of any transition of row 0.
(iv) ⟹. Given a cycle (9.4), realise a two-sided path of G₀ and its iterated children as a chain of lifts (the rows are bi-infinite label sequences of the G_i, i mod p; they are smooth by §9.7). The ray of a transition is determined by the vertex after the cut and the row index mod p, so there are finitely many such rays, and by Lemma 10.1 they are closed under σ and Υ. Transitions exist, since bits alternate along edges.
(iv) ⟸. Let r have a finite orbit O. In the chain of Lemma 10.2 (whose start stays in O), the letter-including ray of every site of the root's descendant interval, read at the cut to its left, lies in O if that cut is a transition, and is a letter followed by a member of O otherwise; so there are at most 2|O| of them. Centre row t at a site of the descendant interval at distance at least c(71/50)^t/2 from its ends, and take a limit point x ∈ X as t → ∞. For fixed h, the ancestor in row t − h of the centre is at distance at least c(71/50)^t/(2C₀(79/50)^h) → ∞ from the ends (each site has at most C₀(79/50)^h descendants h rows later, Lemma 9.2), so every typed key of depth h of x is a prefix of one of these rays. Hence |K_h(x)| ≤ 2|O| for every h, and Theorem 7 ((ii) ⟹ (iii)) gives a cycle (9.4). ∎

### 10.5 Proof of Theorem 10

Take centred limits of the long words. *A palindrome of odd length* gives a point x ∈ Z with x[−j] = x[j]. The run containing 0 is symmetric about 0, so it is a singleton, and Δx is again symmetric about 0 with a 1 at 0; so is every further derivative. Each derivative is then E₀ or E₁ of the next at the central site, with E₀ from the first derivative on (central letter 1), so Δx = z_K by Lemma 10.3(a), and x ∈ {z_K, C·z_K}. *A palindrome of even length* gives x[−1 − j] = x[j]; the run containing −1 and 0 is a 22, and Δx is symmetric about a central 2, so Δx = C·z_K by the previous case. *A word equal to the complement of its reversal* has even length and gives x[−1 − j] = C·x[j]; the centre is a transition and the run lengths are symmetric about it, so Δx has a palindrome of even length about its centre and Δ²x = C·z_K. In all cases Δ³x is a shift of z_K, so z_K ∈ T³Z, and T³Z = A_K by minimality (§9.0).
(a) If T^pZ = Z, then Z = T^{3p}Z = T^{3p−3}A_K = A_K. A_K is T-fixed; if it were free it would contain both lifts of every point and equal X, so if proper it has no free step, and Proposition 9.3 (p = 1) applies. A cycle other than A_K, and in particular a cycle with free and determined steps, therefore has bounded palindromes of both kinds in each of its finitely many members.
(b) If X is minimal, it contains the central blocks of z_K, which are palindromes. Conversely, given a spatially minimal W, take a spatially minimal subset Z of the closed shift-invariant set Δ^{−3}W; then T³Z is a spatially minimal subset of W, so T³Z = W. If every spatially minimal subshift has long palindromes of one kind, then W = A_K for every spatially minimal W. So A_K is the unique spatially minimal subshift; C·A_K and T A_K are spatially minimal, hence equal to A_K, and A_K = X as in Lemma 10.3(c). So X is minimal.
(c) If arbitrarily long strings of first-child colour 1 occurred, then by compactness (the cycle has finitely many members) one member would contain points that agree with E₀ⁿy, centred at the site, on larger and larger windows, and so would contain z_K (Lemma 10.3(a)). That member is spatially minimal, so it equals A_K, and then the cycle is {A_K}, since T A_K = A_K. For strings of colour 2, follow instead the last child of the left neighbour; reflection exchanges first and last children and preserves smoothness, and z_K is symmetric. So both kinds of strings are bounded. A letter 1 keeps a single descendant only while its colours are 1, so after a bounded number of rows it reaches a 2, which then grows at least like c(71/50)^h (Lemma 9.2).
(d) The centring argument puts A_K in T³Y with positive probability. As in the proof of Theorem 9(ii), the event A_K ⊆ Y then has probability 1, and strict minimisation against δ_{A_K} gives Y = A_K almost surely. ∎

So under II with no proper periodic subshift, the rows of the minimiser have, almost surely, a finite bound on both kinds of palindromes (we do not obtain one bound for all rows).

### 10.6 Palm-fixed laws: proofs of Theorem 11 and Proposition 10.1

*Proof of (10.2).* For a spatially invariant μ, the density of run starts is ‖Λμ‖ = 1/b(Δ̂μ). Iterating, the density of n-starts (images of the cuts of Δⁿx) is ∏_{j=1}^n 1/b(Δ̂^jμ), so the mean length of the n-tile at an n-start, under the Palm law of n-starts, is ∏_{j=1}^n b(Δ̂^jμ). The n-tile of a source letter 2 has length between ℓ₋(n) and ℓ₊(n). A source 1 either keeps a single descendant or reaches a 2 after j ≥ 1 rows, and then has length at most ℓ₊(n − j) ≤ ℓ₊(n), since ℓ₊ is nondecreasing. At least a third of the source letters are 2s (no 111). ∎

*Proof of Theorem 11(a).* Let 𝒫 be the compact convex set of spatially invariant probabilities on X; Δ̂ maps 𝒫 continuously into itself. For a Δ̂-invariant probability Π on 𝒫, integrating the logarithm of (10.2) gives n∫log b dΠ ≤ log ℓ₊(n) and log(ℓ₋(n)/3) ≤ n∫log b dΠ for every n. Conversely, for each n choose v with L_n(v) = ℓ₊(n), and realise W₀(v), …, W_n(v) at [0, L_i(v)) in points x_i of a chain of lifts. The site sums ξ_i = Σ_{0≤j<L_i(v)} δ_{S^j x_i} satisfy Λξ_i = ξ_{i−1} exactly, because each expanded interval consists of complete runs. For η_i = ξ_i/L_i(v) this gives Δ̂η_i = η_{i−1} and b(η_{i−1}) = L_i(v)/L_{i−1}(v), so Σ_{i<n} log b(η_i) = log ℓ₊(n). Since L_i(v) ≥ c(71/50)^i, every weak limit of the empirical laws n^{−1}Σ_{i<n} δ_{η_i} is carried by 𝒫, and it is Δ̂-invariant by telescoping (Λ is continuous on these laws, whose run-start mass is at least ½). Its drift ∫log b dΠ is the limit of n^{−1}log ℓ₊(n) along the subsequence. Together with the first inequality, n^{−1}log ℓ₊(n) converges to the largest drift of a Δ̂-invariant Π; likewise n^{−1}log ℓ₋(n) converges to the smallest.

*From invariant Π to fixed laws.* Let log λ be an extreme drift, attained (by compactness and convexity) at an ergodic Π, and take a two-sided sequence (η_i)_{i∈ℤ} in 𝒫 with Δ̂η_i = η_{i+1}, generic for Π in both time directions. Put w₀ = 1 and w_{i+1} = λw_i/b(η_{i+1}) for i ∈ ℤ. By Birkhoff's theorem in both directions, log w_i = o(|i|), so Z_N = Σ_{|i|≤N} w_i grows subexponentially, and along a subsequence (Z_{N+1} − Z_{N−1})/Z_N → 0 (a positive lower bound would force geometric growth every two steps). Since Λη_i = η_{i+1}/b(η_{i+1}), the laws ν_N = Z_N^{−1}Σ_{|i|≤N} w_iη_i satisfy

  λΛν_N − ν_N = (w_{N+1}η_{N+1} − w_{−N}η_{−N})/Z_N,

which tends to 0 along the subsequence. A limit ν satisfies λΛν = ν, so ‖Λν‖ = 1/λ, Δ̂ν = ν and b(ν) = λ. Conversely δ_μ is Δ̂-invariant for every Palm-fixed μ, with drift log b(μ). So λ₋ and λ₊ are the least and largest means of Palm-fixed laws. Applying (10.2) to these two laws gives ℓ₋(n)/3 ≤ λ₋ⁿ and λ₊ⁿ ≤ ℓ₊(n), hence ℓ₋(n)/ℓ₊(n) ≤ 3(λ₋/λ₊)ⁿ. ∎

*Proof of Theorem 11(b).* ℓ₊(1) = ℓ₋(1) = 2. For n ≥ 1, the two expansions W and C·W with complementary last colours have equal length and next lengths summing to 3|W|, so ℓ₊(n + 1) ≥ (3/2)ℓ₊(n) and ℓ₋(n + 1) ≤ (3/2)ℓ₋(n). The outer bounds are Lemma 9.2 and Input (9.0). ∎

*Proof of Theorem 11(c).* Let v₀ and the means b_i = b(μ_i) be as in §9.8, and let μ⁰ be any spatially invariant probability on Y₀ with window vector v₀. Put μ^{j+1} = L_{j mod p}μ^j (the lifting laws of §9.8). Since v(L_iμ) depends only on v(μ) and v₀ is fixed by the composition around the cycle, b(μ^j) = b_{j mod p}. Λ(L_iμ)(ψ) = b(μ)^{−1}∫Σ_e w(z, e) ψ(ΔE_e z) dμ(z) = b(μ)^{−1}∫ψ dμ, since the run starts of the lifted law are the sites s = 0 and ΔE_e z = z; so Δ̂(L_iμ) = μ. Hence Δ̂^j μ^n = μ^{n−j}, and (10.2) at n = kp gives ℓ₋(kp)/3 ≤ (∏_{i<p} b_i)^k ≤ ℓ₊(kp). Taking k-th roots, λ₋^p ≤ ∏b_i ≤ λ₊^p. If λ₋ = λ₊, both equal 3/2 by (b), so 2^f∏b_i = 3^p/2^{p−f} with f < p (Proposition 9.2), a rational non-integer that is an algebraic integer, which is impossible. ∎

*Proof of Proposition 10.1.* (a) By §10.0, the next lengths of W and C·W are (3L_W ± |ω(W)|)/2. So ℓ₊(i + 1) = max_W (3L_W + |ω(W)|)/2 = ℓ₊(i)(3 + u_i)/2, and likewise ℓ₋(i + 1) = ℓ₋(i)(3 − v_i)/2. An extreme W gives u_i, v_i ≥ 0, and |ω(W)| ≤ L_W gives u_i, v_i ≤ 1. A_n = log(ℓ₊(n)/ℓ₋(n)) (ℓ±(1) = 2) is nondecreasing, so ℓ₋(n)/ℓ₊(n) = e^{−A_n} is nonincreasing and Cauchy's condensation test gives (10.3). If u_i + v_i ≤ 3/i + 3/(i log i) eventually, the Taylor remainders of log((3 + u)/(3 − v)) are summable and A_n ≤ log n + log log n + O(1), so the condensed series diverges. A bound ε_i on |ω(W)|/|W| gives u_i ≤ ε_i and v_i ≤ ε_i/(1 − ε_i/3).
(b) Reveal first the source letter and then, at each step, the colour of the last row needed. Given the past, l_{n+1} = l_n(1 ± δ_n/3) with a fair sign, since the newest colour complements the current row and so changes the sign of ω and not δ_n (l₀ = δ₀ = 1). By (1 + s)log(1 + s) + (1 − s)log(1 − s) ≥ s²,
  E l_{n+1}log l_{n+1} − E l_n log l_n ≥ E(l_nδ_n²)/18.
Since E l_n = 1 and l_n ≤ ℓ₊(n)/(3/2)ⁿ, summing gives Σ_{k<n} E(l_kδ_k²) ≤ 18 log(ℓ₊(n)/(3/2)ⁿ), and α_k² ≤ E(l_kδ_k²) by Cauchy–Schwarz. α_n is nonincreasing: the (n+1)-fold expansion of the source is the concatenation of the n-fold expansions of its children, each child has a fair source and, given it, fair remaining colours (the colour strings at the children are images of the global one under the bijections g), and the expected number of children is 3/2; so E|ω_{n+1}| ≤ (3/2)E|ω_n| by the triangle inequality. ∎

### 10.7 The two-edge graph: proofs of Theorems 12 and 13

Write q = 3/2 in this subsection and the next two.

*The reflection.* Reflecting the expansion of a 2 in space keeps the two first children ii (v₀ = i) and reverses each later row. The colours at the cut after them are g_i²(u) for v = iu, and reading leftwards changes each later starting colour to the opposite one (every old cut is a run boundary after expansion). This gives ρ(iu) = i·C·g_i²(u) at every depth, including the order of children. C·g_a·C = g_a^{−1} (induction on length), so ρ is an involution; it fixes the first letter and changes the second, since g_i² fixes the first letter of its argument. `code/rays_and_towers.py` checks ρ against the reflected towers for all rays of length at most 12.

*The edges.* For the first child of the root, an initial string of 1s in v represents singletons, each with one child; the first 2 of v, at index k(v) − 1, marks the first descendant 2, in row k(v), whose orientation ray is σ^{k(v)}v. For the second child apply the same rule to the reflected tower, that is, to ρv. So the expansion tree of a 2, with its descendant 2s as nodes, is the tree of paths of edges x → y(w), and

  L_n(v) = Σ_{w∈{v, ρv}} [ L_{n−k(w)}(σ^{k(w)}w) if k(w) ≤ n; 1 otherwise ]  (n ≥ 1). (10.10)

(The second case counts the single descendant of a child that has not reached a 2, including a child that never does.) Every state has an edge of cost at most 2, so 𝒜1 ≥ q^{−2}. For bounded continuous f, 𝒜_t f is continuous (truncate the costs uniformly).

*Closing.* If two states have the same first letter, their canonical members agree on two letters (the second letter is 1), and so do their other members, because ρ preserves the length of common prefixes. χ_{k,i}(y) has first letter 1 if k ≥ 2 and 2 if k = 1, and a further map χ_{k′,i′} adds k′ ≥ 1 letters to a common prefix. So the images of any two states under a composition of l maps agree on at least l + 1 letters. Hence a cyclic list of labels has exactly one solution (iterate the list backwards from any state and use compactness), and a state is determined, to its first l letters (l ≥ 2), by its next l edge labels.

*Proof of Theorem 12(a), lower bound.* Fix a table f of memory d and put D_f = Θ(f). For a path x₀ → x₁ → … → x_j of finite edges, close its own labels into a closed path x′₀, …, x′_{j−1}. At distance l ≥ 2 from the end, x_i and x′_i agree on at least l letters. For l ≥ d the tables agree, edges of cost at most l − d have the same cost and the same next table entry, and the longer edges contribute at most 2 max(f) q^{d−l}, while 𝒜f ≥ q^{−2}min(f). So |e_f(x_i) − e_f(x′_i)| is summable in l, and

  |Σ_{i<j} e_f(x_i)| ≤ jD_f + C_f, (10.11)

with C_f independent of j and of the costs. Use the probabilities p(w | x) = q^{−k(w)}f(y(w))/𝒜f(x) on the finite edges (zero on an infinite one). Starting at a 2, they define a probability on the paths of its expansion tree (singletons are followed deterministically), and a path of j completed edges of total depth h has mass exactly

  q^{−h}·(f(x_j)/f(x₀))·exp(−Σ_{i<j} e_f(x_i)). (10.12)

Let B = max f/min f. A 2 at depth n is reached after j ≤ n edges with h = n, so by (10.11) its mass is at least B^{−1}e^{−C_f}(q e^{D_f})^{−n}. These masses sum to at most 1, so there are at most Be^{C_f}(qe^{D_f})ⁿ 2s at depth n, and since every three consecutive letters contain a 2, ℓ₊(n) ≤ 3Be^{C_f}(qe^{D_f})ⁿ + 2. Hence λ₊ ≤ q e^{D_f}. For the other side take any site at depth n ≥ 1 with positive mass; if it is a singleton, finish its chain to the next 2, which has the same mass, total depth h ≥ n and at most n completed edges (the last choice was made before depth n). By (10.11) and (10.12) its mass is at most Be^{C_f}q^{−n}e^{nD_f}. The masses of the sites at depth n sum to 1, so ℓ₋(n) ≥ B^{−1}e^{−C_f}(q e^{−D_f})ⁿ and λ₋ ≥ q e^{−D_f}. Take the infimum over f. ∎

*Proof of Theorem 12(a), upper bound.* Let a_j = 𝒜^j 1: the sum of q^{−h} over the j-th returns to a 2 (at most 2^j of them), each at its depth h ≥ j. Uniformly in the starting state,

  a_j ≤ Σ_{h=j}^{2j} ℓ₊(h)q^{−h} + 2^j q^{−2j}.

For t > λ₊ choose C_t with ℓ₊(l) ≤ C_t t^l for all l ≥ 0. The sites at depth 2j either lie below a j-th return at depth h ≤ 2j (at most C_t t^{2j−h} each, and t^{−h} ≤ q^{−h}) or below a path with fewer than j completed returns; the choices made along the latter form a prefix-free set of strings of length at most j, so there are at most 2^j of them. So ℓ₋(2j) ≤ 2^j + C_t t^{2j}a_j. Since λ₋ ≥ 71/50 > √2, 2^j = o(ℓ₋(2j)), and

  limsup_j j^{−1}log max a_j ≤ 2 log(λ₊/q) ≤ 2G,  liminf_j j^{−1}log min a_j ≥ −2G.

For α > 2G put f_N = Σ_{j=0}^{2N} e^{−α|j−N|}a_j. Choose γ strictly between 2G and α and C with C^{−1}e^{−γj} ≤ a_j ≤ Ce^{γj}. In 𝒜f_N = Σ_j e^{−α|j−N|}a_{j+1} the coefficients differ from those of f_N by factors in [e^{−α}, e^{α}], except for the missing term e^{−αN}a₀ and the extra term e^{−αN}a_{2N+1}. Both are o(a_N) uniformly: a_{2N+1} = 𝒜^N a_{N+1} ≤ (max a_{N+1})a_N by positivity. So e^{−α} − o(1) ≤ 𝒜f_N/f_N ≤ e^{α} + o(1). Approximating the positive continuous f_N by tables with small relative error and letting α ↓ 2G gives Θ ≤ 2G. ∎

*Proof of Theorem 12(b).* A fixed table, rescaled into [1, q^d], is admissible for every large d; the lists of length d³ are closed paths, and truncating the costs above 3d omits at most one term of (10.5) (only the member without an edge of cost at most 2 can have cost above 3d), which changes e_f by at most B q^{1−3d}. So limsup Θ_d ≤ Θ. Conversely, take a table f attaining Θ_d (memory d, values in [1, q^d]), a closed path with any costs, and N repetitions of it, cut into consecutive blocks of d³ edges. In each block replace costs above 3d by 3d, keeping i, and close the block's list. Compare the original states x_i (with untruncated e_f) with the states x′_i of the closed list (with truncated e_f). Except at the last 3d positions of a block they agree on at least 3d − 1 letters: a changed label itself prescribes 3d − 1 initial 1s on both sides, and unchanged labels propagate agreement. Edges of cost at most 2d − 1 then see the same next d-letter entry, longer edges contribute at most 2q^{−d} to 𝒜f (f ≤ q^d), and 𝒜f ≥ q^{−2}; so the error is O(q^{−d}) per position. At the last 3d positions the error is O(d) per position, by the range of f and the edge of cost at most 2. A leftover partial block contributes O(d⁴/(N·r)) to the average over N repetitions of an r-cycle, which tends to 0 as N → ∞. So |average of e_f over the path| ≤ Θ_d + O(1/d) + O(q^{−d}), with absolute constants, and liminf Θ_d ≥ Θ.
For the lower bound on Θ_d, take the constant lists (k, 0) with k = d + 3 and k = 3d. The state is the class of (1^{k−1}2)^∞ (canonical since k ≥ 3); its long edge returns to it, and its other edge has cost 2 and the same next d-letter entry in both cases, since the two words share 1^{d+2}. So both ratios 𝒜f/f equal c + q^{−k} with the same c, and both costs are retained. If both logarithms have absolute value at most δ, then q^{−d−3} − q^{−3d} ≤ e^{δ} − e^{−δ} = 2 sinh δ. ∎

*Proof of Theorem 12(c) (the referee's corollary).* *Soundness.* If 𝒜_t f ≤ f, use p(w | x) = t^{−k(w)}f(y(w))/𝒜_t f(x). The mass (10.12), with t in place of q, of a path to a 2 at depth n is at least t^{−n}/B, so there are at most Bt^n such 2s and λ₊ ≤ t. If 𝒜_t f ≥ f, every site of positive mass at depth n has mass at most Bt^{−n} (finish its edge; t > 1), so ℓ₋(n) ≥ t^n/B and λ₋ ≥ t. *Sharpness.* For t > 1 put F_N(x) = Σ_{n=0}^{N} t^{−n}L_n(x), a strictly positive table of memory N. Decomposing at the first return to a 2 by (10.10),

  F_N ≤ 1 + 2/(t − 1) + 𝒜_t F_N.

If t > λ₊, F_N converges uniformly to F with 𝒜_t F ≤ F, so 𝒜_t F_N ≤ (1 + o(1))F_N uniformly. For t′ > t, 𝒜_{t′} ≤ (t/t′)𝒜_t since every cost is at least 1, so 𝒜_{t′}F_N ≤ F_N for large N. Hence the infimum is at most every t′ > λ₊. If 1 < t < λ₋, min F_N → ∞, so 𝒜_t F_N ≥ (1 − o(1))F_N, and for 1 < t′ < t, 𝒜_{t′} ≥ (t/t′)𝒜_t gives 𝒜_{t′}F_N ≥ F_N for large N. ∎

*Proof of Theorem 13.* For any positive f (a table or not) with range ratio B and ‖e_f‖_∞ ≤ δ, (10.12) with D_f = δ and C_f = 0 gives, for n ≥ 1,

  ℓ₋(n) ≥ B^{−1}qⁿe^{−nδ},  ℓ₊(n) ≤ 3Bqⁿe^{nδ} + 2.

This proves (ii) ⟹ (i) (δ = 0) and (iii) ⟹ (i) (δ → 0 at fixed n); no measurability is needed, since the counts concern single expansion trees. Under (10.6), on each interval [1/(2δ_j), 1/δ_j] the terms ℓ₋(n)/ℓ₊(n) are at least of order 1/B_j², so the sum over the interval is bounded below by a positive constant; disjoint intervals give (Σ).
(i) ⟹ (iii). The fair average of L_n over the colours is 2qⁿ⁻¹ (n ≥ 1), because complementary last colours give lengths summing to 3 times the previous one. So under (i) the normalised lengths l_n(x) = L_n(x)/qⁿ lie between two positive constants. By (10.10),
  l_n(x) = Σ_{w∈x} [ q^{−k(w)}l_{n−k(w)}(y(w)) if k(w) ≤ n; q^{−n} otherwise ]  (n ≥ 1, l₀ = 1).
The averages f_N = N^{−1}Σ_{n<N} l_n are tables with ‖𝒜f_N − f_N‖_∞ = O(1/N): the omitted term n = 0 costs 1 before division by N, the terms with k > n are bounded by two geometric sums, and for each finite k the shift loses at most k terms of size q^{−k}max l, which is bounded uniformly in k.
(iii) ⟹ (ii). Normalise the tables to minimum 1; a subnet converges pointwise in the compact product ∏_x [1, B], and since 𝒜f(x) involves at most two values of f, the limit satisfies 𝒜f = f.
*The oscillation bound.* Compare the states of 1^∞ and of (1^{l+2}2)^∞; their canonical members share l + 2 letters. The first has no finite long edge; the second has one of cost l + 3, contributing at least q^{−l−3}. Their edges of cost 2 lead to states whose members share l letters (ρ preserves common prefixes and σ² removes two letters). Subtracting the two equations 𝒜f = f gives osc_{l+2} ≥ q^{−l−3} − q^{−2}osc_l. ∎

### 10.8 Proofs of Theorems 14 and 15

*Proof of (10.7), upper bound.* For t > λ₊ the series F = Σ_{n≥0} t^{−n}L_n(x) converges uniformly, F is positive and bounded, and by (10.10) F ≥ 𝒜_t F. For an admissible β and a state x, the log-sum inequality applied to the conditional law of w given [w] = x and the weights t^{−k(w)}F(y(w))/F(x), whose sum is at most 1, gives
  H(w₁ | [w] = x) ≤ E[k(w) log t + log F(x) − log F(y(w)) | [w] = x].
Integrating, and using that [w] and y(w) = [σ^{k(w)}w] have the same law, gives H_β(w₁ | [w]) ≤ log t·E_β k. Let t ↓ λ₊.

*Attainment.* Use **full states**: a site label followed by its orientation ray. The children of au are u, and also ϑ(u) if a = 2, where ϑ(iv) = i·g_i(v); label an edge by its child index. Take an expansion of maximal length ℓ₊(n), extend its colours arbitrarily, choose a uniform site of row n, and average the n successive edge laws along the path to it. A weak limit has equal starting and ending marginals (telescoping). Its conditional entropy of the edge given the full starting state is at least log λ₊: the n choices have joint entropy log ℓ₊(n), given the root the previous choices determine the current state, conditioning on that state can only increase each term, averaging the laws can only increase the average conditional entropy (concavity), and conditional entropy given an infinite state is the infimum over finite prefixes, hence upper semicontinuous. The limiting conditional edge probabilities and state transitions define a stationary Markov chain, extended to both time directions. Every such chain has conditional entropy at most log λ₊ (from any full state there are at most ℓ₊(n) paths of length n, also from a singleton root, which stalls or reaches a 2), so the maximising chain has entropy exactly log λ₊. Almost every path visits 2s infinitely often in both directions: the only possible exception is the constant singleton state 1·1^∞, which is closed with zero entropy and receives no mass from outside, so removing its mass would increase the entropy. Condition on a 2. The induced chain from 2 to the next 2 is stationary, with mean return time 1/p, where p is the mass of 2s (Kac's formula, which here needs only that almost every path visits 2s; ergodicity is not used). Map each chosen branch to the edge w of §10.1, reflecting the second branch; its target is the state of the next 2. This gives an admissible β. Given the full state of the 2, the chosen w₁ is a bijective recoding of the chosen child, and conditioning only on the class [w] cannot decrease the entropy; unary steps contribute zero. So H_β(w₁ | [w]) ≥ (log λ₊)/p = log λ₊·E_β k. ∎

*Proof of (10.8).* Replacing w by ρw preserves [w] and changes w₁, so the mixture (β + ρ_*β)/2 has the same law of [w] as β and is uniform on the two members of each class. Hence JS(β, ρ_*β) = log 2 − H_β(w₁ | [w]). Since λ₊ ≥ 3/2 always, λ₊ = 3/2 if and only if H_β(w₁ | [w]) ≤ log(3/2)·E_β k for every admissible β, which rearranges to (10.8). ∎

*Proof of Theorem 15.* We use the ergodic decomposition of spatially invariant laws and that Δ̂ maps spatially ergodic laws to spatially ergodic laws (inducing on run starts and passing to a factor preserve ergodicity) [standard].
*Two identities.* Let μ be Palm-fixed with mean λ and ergodic decomposition α. Since Λμ = μ/λ and Λ is linear, uniqueness of the decomposition gives

  Δ̂_*α(dη) = (b(η)/λ)·α(dη),  and by induction  ∫ λⁿ/∏_{j=1}^n b(Δ̂^jξ) dα(ξ) = 1.

*Sufficiency.* If (a) holds for some t ≠ 3/2, then μ = Σ_j w_j(t)ξ_j/Σ_j w_j(t) satisfies tΛμ = μ (shift the absolutely convergent series; the chain need not consist of ergodic laws for this step), so μ is Palm-fixed with mean t ≠ 3/2, and λ₋ < λ₊ by Theorem 11(b). If (b) holds, (10.2) gives ℓ₋(n_i)/3 ≤ ∏_{j≤n_i} b(Δ̂^jξ), so λ₋ ≤ t < 3/2.
*The high end.* Suppose λ₊ > 3/2 and let μ be Palm-fixed with mean λ₊ (Theorem 11(a)). By the identity above with λ = λ₊, Markov's inequality and the Borel–Cantelli lemma, α-almost every ξ has liminf_n (∏_{j=1}^n b(Δ̂^jξ))^{1/n} ≥ λ₊, and (10.2) gives the matching upper limit. Fix such a ξ and put ξ_j = Δ̂^jξ for j ≥ 0. Every spatially ergodic η has a spatially ergodic lift ζ with Δ̂ζ = η and b(ζ) ≤ 3/2: choose the starting colour fairly over η, take an ergodic component of the resulting two-colour expansion (each projects to η), and of ζ and C·ζ, which both lift η and have means summing to 3, take the one with the smaller mean. This gives ξ₋₁, ξ₋₂, … with means at most 3/2. For 3/2 < t < λ₊ the forward tail of w_j(t) decays exponentially, and w_{−n}(t) = t^{−n}∏_{j=−n+1}^{0} b(ξ_j) ≤ b(ξ₀)(3/2)^{n−1}/tⁿ; so (a) holds for all such t at once. For full support keep ξ_j (j ≥ 0) and use instead, at every negative index, the fair lift (both colours averaged, then weighted by the height), of mean exactly 3/2. Over an ergodic base the two-colour extension has at most two ergodic components (the fibre count of an invariant set is constant almost surely), so the k-th fair lift has at most 2^k components. At each level of the fair lift the colour is conditionally fair, so every k-fold expansion of a 2 has positive probability in the k-th lift, and every smooth word is a factor of such an expansion (Corollary 0.4(b)). So the series Σ_j w_j(t)ξ_j/Σ_j w_j(t) is a Palm-fixed law of mean t with full support and countably many ergodic components, and the laws for different t have the same null sets.
*The low end.* Suppose λ₋ < 3/2 and that (a) fails; we produce (b) with t = λ₋ = λ. Let μ be Palm-fixed with mean λ and decomposition α. Define a law P on two-sided sequences (ξ_j)_{j∈ℤ}: ξ₀ has law α, ξ_j = Δ̂^jξ₀ for j > 0, and the earlier coordinates are sampled successively from the conditional law of ζ given Δ̂ζ = η under ζ ~ α (equivalent to α by the identity above). Let 𝒯 advance the index by one. Then

  d(𝒯_*P)/dP = b(ξ₀)/λ,  P(𝒯^jE) = ∫_E w_j(λ) dP  for all j ∈ ℤ. (10.13)

(The shifted coordinate zero has law Δ̂_*α, its conditional past uses the same kernel, and its future is deterministic; multiply the cocycles.) There is no wandering set W of positive measure: its disjoint translates would give ∫_W Σ_j w_j(λ) dP ≤ 1, hence (a). If a positive mass is 𝒯-periodic, some period p has positive mass, w_p(λ) = 1 almost surely on its fixed set by (10.13), and the multiples of p give (b). On the aperiodic part we show: for every set E of positive measure and r > 1, almost every point of E returns to E at some j ≥ 1 with r^{−1} < w_j(λ) < r. Otherwise let B ⊆ E be a positive set of exceptions. Along one orbit, give the visit 𝒯^jx ∈ B the weight w_j(x); the weights of distinct visits are separated by factors at least r (the ratio of a later to an earlier weight is the forward cocycle at the earlier visit), and changing the reference point rescales all weights by one factor. On orbits with bounded weights the visits of largest weight form a wandering set, which is null. On the others, map each visit to the visit of next larger weight; this map is injective, measurable, and on the piece using 𝒯^j has Jacobian w_j ≥ r by (10.13), so it maps a part of B of finite positive measure into itself while multiplying its measure by at least r, which is impossible. Returns arbitrarily late follow by applying this to positive pieces disjoint from their first N translates (such pieces cover the aperiodic part). Taking countably many neighbourhoods of ξ₀ from a base of the weak topology and r ↓ 1, almost every sequence has times n_i → ∞ with Δ̂^{n_i}ξ₀ → ξ₀ and w_{n_i}(λ) → 1, which is (b) at t = λ₋. ∎

### 10.9 The length measure: proofs of Theorems 16 and 17 and Proposition 10.2

*Proof of Theorem 16(a).* Let V have law 𝔪̃. Then [ρV] = [V], ρV has law 𝔪̃, and ρV ≠ V, so ∫ g·𝒜_t f d𝔪 = 2E[g([V])·t^{−k(V)}f([σ^{k(V)}V])]. Under 𝔪̃, V = 1^{k−1}2U with P(k) = 2^{−k} and U fair and independent of k; given [U] = y, U is c₀(y) or c₁(y) with probability ½ each, by ρ-invariance; and [1^{k−1}2c_i(y)] = χ_{k,i}(y). Summing gives the duality, and ℒ_t1 = Σ_k 2(2t)^{−k} = 2/(2t − 1). *Injectivity.* For k ≥ 2 the words 1^{k−1}2c_i(y) and their reflections differ in the second letter. For k = 1, χ_{1,i}(y′) = χ_{1,i}(y) with y′ ≠ y would need 2c_i(y′) = ρ(2c_i(y)), that is c_i(y′) = C·g₂²(c_i(y)), whose second letter is 3 − c_i(y)₁; so the type i would change. *The Jacobian* 𝔪(χ_{k,i}E) = 2^{−k}𝔪(E) follows from the same decomposition. ∎

*Proof of Theorem 16(b).* By the closing paragraph of §10.7, any composition of l maps χ_{k,i} sends all states into one cylinder of length at least l + 1. By the backward-iteration principle [Le], [Hu, §4.4], the random system has exactly one stationary probability ν, the law of lim χ_{a₀}∘…∘χ_{a_n}(x*) for independent labels. Define μ̃[p] by the right side of (10.9). It is a probability on rays: the two continuations of p give complementary rows r + 1, so Σ_c L_{r+2}(pc) = 3L_{r+1}(p), and L₁ = 2. It is ρ-symmetric, since reflection preserves lengths. Stationarity under the system reads, in cylinder form,

  μ̃[p] = Σ_k 3^{−k}(μ̃(β_k^{−1}[p]) + μ̃(β_k^{−1}[ρp])),  β_k u = 1^{k−1}2u,

because a sample of [χ_{κ,ι}(y)] lifts to β_κ applied to a uniform member, followed by a fair choice between the result and its reflection. For w ∈ {p, ρp} only k = k(w) contributes when k(w) ≤ r, giving 3^{−k}μ̃[σ^k w]; when w = 1^r, all k > r contribute Σ_{k>r}3^{−k} = 1/(2·3^r). Multiplied by 2·3^r, the identity becomes (10.10) at n = r + 1, including the cases L₀ = 1 and "1 otherwise". The sets [p] ∪ [ρp] form a π-system generating the σ-algebra of states, so μ is stationary, and μ = ν by uniqueness. The same computation with 2^r in place of L_{r+1}(p) shows that 𝔪 is stationary for the probabilities 2^{−k−1}. ∎

`code/rays_and_towers.py` checks the ρ-symmetry and the cylinder form of stationarity as exact rational identities for all words of length at most 10 (Appendix D).

*Proof of Theorem 17(a).* For |p| = r put l(p) = ν̃[p]/𝔪̃[p] = L_{r+1}(p)/(2q^r), so that max_{|p|=r} l(p)/min_{|p|=r} l(p) = ℓ₊(r + 1)/ℓ₋(r + 1). Since l(p) = ½Σ_c l(pc), b_r = max_{|p|=r} l(p) is nondecreasing and a_r = min_{|p|=r} l(p) is nonincreasing, so sup_n ℓ₊(n)/ℓ₋(n) = lim b_r/lim a_r. If ν ≪ 𝔪, l(p) is the 𝔪̃-average over [p] of the density h̃ of ν̃, so a_r ≥ ess inf h and b_r ≤ ess sup h; and by Doob's martingale convergence theorem l(v[0, r)) → h̃(v) almost surely, so lim b_r ≥ ess sup h and lim a_r ≤ ess inf h. If ν is not ≪ 𝔪, the martingale tends to ∞ on a set of positive ν̃-measure, so b_r → ∞, while a_r ≤ 1. The formulas for log λ± are (10.9) with n = r + 1, and the last statement uses λ₋ ≤ 3/2 ≤ λ₊. ∎

*Proof of Theorem 17(c).* By monotone convergence the duality extends to nonnegative f ∈ L¹(𝔪). If 𝒜f = f almost everywhere, then ∫ ℒg·f d𝔪 = ∫ g·f d𝔪 for bounded g ≥ 0, so f·𝔪 is stationary for the system and is a multiple of ν. Conversely ∫ g·𝒜h d𝔪 = ∫ ℒg dν = ∫ g dν = ∫ g·h d𝔪 for all g, so 𝒜h = h almost everywhere. If f is a solution as in Theorem 13(ii), then f = c·h almost everywhere with c > 0, so ν ≪ 𝔪 with h bounded above and away from 0. ∎

*Proof of Theorem 17(b).* (χ_{k,i})_* maps measures carried by 𝔪-null sets to measures carried by 𝔪-null sets (𝔪(χ_{k,i}N) = 2^{−k}𝔪(N)), and maps measures ≪ 𝔪 to measures ≪ 𝔪 (𝔪(χ_{k,i}^{−1}E) ≤ 2^k𝔪(E), by injectivity and the Jacobian). So the Lebesgue decomposition ν = ν_a + ν_s splits the stationarity equation into one for ν_a and one for ν_s; comparing masses, each nonzero part, normalised, is stationary, and by uniqueness one part vanishes. *ν ≪ 𝔪 implies 𝔪 ≪ ν (the referee's proof).* Let Q₀ = {h = 0} and Q₊ = {h > 0}. By (c), 𝒜h = h off an 𝔪-null set N′. If y ∈ Q₊, then x = χ_{k,i}(y) has an edge of cost k to y, so 𝒜h(x) ≥ q^{−k}h(y) > 0, and x ∉ N′ forces x ∈ Q₊. So Q₊ ⊆ χ_{k,i}^{−1}(Q₊) up to the 𝔪-null set χ_{k,i}^{−1}(N′). Since 𝔪 is stationary for the probabilities 2^{−k−1}, 𝔪(Q₊) = Σ 2^{−k−1}𝔪(χ_{k,i}^{−1}Q₊) ≥ 𝔪(Q₊), so χ_{k,i}^{−1}Q₊ = Q₊ and χ_{k,i}^{−1}Q₀ = Q₀ modulo 𝔪 for all (k, i). Then 𝔪 restricted to Q₀ is stationary for these probabilities, so 𝔪(Q₀) ∈ {0, 1} by uniqueness; 𝔪(Q₀) = 1 would give ν = 0. So 𝔪(Q₀) = 0. ∎

*Proof of Theorem 17(d).* L_{n+1} = L_n + #₂(W_n) = (3L_n + ω_n)/2, so with l_n = L_n/(2q^{n−1})

  l_{n+1}/l_n = 1 + ω_n/(3L_n),  |ω_n|/(3L_n) ≤ 1/3.

Changing v_{n−1} complements row n, so given v₀, …, v_{n−2} the factor is 1 ± δ_n with δ_n = |ω_n|/(3L_n) and a fair sign. So log l_n is a martingale with bounded increments plus a drift comparable to −½Σδ_j². On {Σδ_j² < ∞} the martingale part converges (conditional variances δ_j²), so l_n has a positive limit; on {Σδ_j² = ∞}, log(1 + s) ≤ s − (7/18)s² for |s| ≤ 1/3 and the strong law for martingales give l_n → 0 [Du, Ch. 4]. The density of the absolutely continuous part of ν̃ is lim l_n almost surely [Du, Ch. 4]. With (b), ν ≪ 𝔪 if and only if this limit is positive with positive probability, and then with probability 1, since 𝔪 ≪ ν. For the sufficient condition: l_{n+1} − l_n = ω_n/(6q^{n−1}), so Σ_n E[ω_n²](4/9)ⁿ < ∞ makes l_n bounded in L², so lim l_n has mean 1 and is positive with positive probability. ∎

*Proof of Proposition 10.2.* The rows W_n(v) are smooth, of length L_n(v) ≥ c(71/50)ⁿ (Lemma 9.2), so |ω_n|/(3L_n) ≤ ε(c(71/50)ⁿ)/3. Since |log(1 + s)| ≤ (3/2)|s| for |s| ≤ 1/3, |log l_n(v)| ≤ C + ½Σ_{j<n} ε(c(71/50)^j) uniformly in v. Under (a) the right side is o(n), so λ₋ = λ₊ by Theorem 17(a); under (b) it is bounded, which is a bounded ratio. Since ε is nonincreasing, changing c shifts the index of the series, so (b) does not depend on c. ∎

The converse direction stated in the write-up (uniform balance follows from uniform smallness of |ω_n|/L_n over all rays) was found by the referee to have a gap and is not included.

### 10.10 Laws near symmetry and regular laws: Theorems 18–20

*[New in version 3; from a fourth write-up, refereed blind once.]* Theorem 14 reduces λ₊ = 3/2 to the inequality (10.8) for all admissible laws. The results of this subsection prove (10.8) for three classes of admissible laws. None of them proves (10.8) in general, and Remark 10.3 explains why the general case is of a different kind.

Throughout, β is admissible (Theorem 14), q = 3/2, and

  JS(β) = JS(β, ρ_*β) = log 2 − H_β(w₁ | [w]),  u = E_β(k − 1),  s = β{w₀ = 1},

so (10.8) reads JS(β) + u·log q ≥ log(4/3). β is **ρ-symmetric** if ρ_*β = β, that is, JS(β) = 0. H₂ is the binary entropy function (natural logarithms). Since w₀ = 1 forces k ≥ 2, u ≥ s.

**Theorem 18 (laws near symmetry).** For every admissible β:
- (a) E_β min(k − 1, 4) ≥ 73/102 − √(2·JS(β)·V(s)), where V(s) = ((1 − s)·182² + s·335²)/204²; (10.16)
- (b) JS(β) ≥ (1 − s)·[log 2 − H₂(min{s/(1 − s), ½})] (read as 0 for s = 1); (10.17)
- (c) for every t > 0,
  JS(β) + u·log q ≥ log 2 + s·log t − (1 − s)·log(1 + t) − s·log M(t),  M(t) = q^{−1}·max{1 + q^{−2}, t + q^{−1}, t(1 + q^{−1})}; (10.18)
  for s ≤ 7/23 the supremum over t of the right side is at least
  (1 − s)·(log 2 − H₂(s/(1 − s))) + s·log(27/13). (10.19)

Consequently (10.8) holds strictly for every ρ-symmetric admissible β, which has E_β(k − 1) ≥ 73/102 = 0.71569… > log(4/3)/log(3/2) = 0.70951… (already (5/7)·log(3/2) > log(4/3), since 3¹² > 2¹⁹). An admissible β violating (10.8) satisfies

  0 < s < log(4/3)/log(9/5) = 0.4894…,  (73/102 − log(4/3)/log q)²/(2V(s)) < JS(β) < log(4/3) − s·log q,

and the left bound on JS(β) exceeds 1.1·10⁻⁵.

**Theorem 19 (regular laws).** Let β be admissible. For a word v with β[v] > 0 (a **positive prefix**) put ψ(v) = 2β(w_{|v|} = 2 | w begins with v) − 1. Suppose there are ε₀ > 0 and n₀ such that after every positive prefix of length at least n₀ both letters have conditional probability at least ε₀, and let δ_d bound |ψ(v) − ψ(v′)| over positive prefixes v, v′ of lengths at least n₀ + d (not necessarily equal) with the same last d letters.
- (a) If Σ_d δ_d < ∞ and liminf_d 2^d·δ_d = 0, (10.20)
  then β satisfies (10.8). This holds in particular if, after a finite initial segment, the letters of β follow a homogeneous Markov kernel of some finite order with all transition probabilities positive (the initial distribution is arbitrary), and whenever δ_d = O(θ^d) with θ < 1/2.
- (b) Every probability on rays with E k < ∞ that is invariant under both σ and w ↦ σ^{k(w)}w is a mixture of i.i.d. laws. If β is as in (a) and also σ-invariant, then β is i.i.d.

**Theorem 20 (Markov laws of order at most two).** Every admissible β that is σ-invariant and Markov of order at most two is i.i.d. (the law of the constant ray 2^∞ included), and satisfies (10.8). No positivity is assumed.

Admissible laws, and the maximisers in (10.7), need not be σ-invariant, so Theorem 19(b) and Theorem 20 are side results; Theorem 19(a) does not assume σ-invariance.

*Remark 10.3 (size and sharpness).* (i) Theorem 18 excludes only a small neighbourhood of symmetry: the referee found numerically that (10.16)–(10.18) and u ≥ s together still allow JS(β) + u·log q ≈ 0.222 < log(4/3) ≈ 0.288 (near s ≈ 0.27), and that 73/102 is the optimum of the linear program "minimise E min(k − 1, 4) at symmetry" over the nine classes of Table 10.1, so the constant cannot be improved without longer prefixes. (ii) (10.8) is sharp: by Theorem 14 the maximum in (10.7) is attained and λ₊ ≥ 3/2, so some admissible β has H_β(w₁ | [w]) ≥ log q·E_β k, that is, JS(β) + u·log q ≤ log(4/3). So (10.8) says exactly that the infimum of its left side over admissible laws is log(4/3). The referee's numerics point to an equality case far from symmetry: the admissible law whose incoming edge label (k, i) (x = χ_{k,i}(y)) is independent of the target y with probability 3^{−k} for each (k, i), whose state law is the length measure ν of Theorem 16 (s = 1/3, u = 1/2, JS ≈ 0.085). We do not prove that this law attains equality. Any proof of λ₊ = 3/2 through (10.8) must therefore be exact at an extremal law, which numerically lies far from symmetry, where the bounds of Theorem 18 say nothing, and no finite relaxation of (10.8) can certify it.

*Proof of Theorem 18.* In this proof the **representative** of a state x is its member c₁(x) with second letter 2, and the prefix of a state means the prefix of its representative. A state is of **type 1** or **type 2** according to its first letter, which both members share; so s is the probability that [w] has type 1. A type-2 state has two edges of cost 1: the representative's edge goes to a type-2 state and its mate's edge to a type-1 state. At a type-1 state the representative 12… has k = 2, and its mate 11… has k ≥ 3 or k = ∞. A bar denotes letter exchange.

*Prefix formulas.* For every ray,

  ρ(1 a b d e …) = 1 ā b̄ d e′ …, with e′ = e if a = b and e′ = ē otherwise;
  ρ(2 2 i j a f …) = 2 1 ī j̄ a f′ …, with f′ = f̄ if i = j and f′ = f otherwise; (10.14)

and ρ does not change the fifth letter of a ray that starts with 2. Indeed, start at a single 2. The reflection changes the colour at level j exactly when the length after j expansions is even: crossing the current word changes the starting colour by the parity of its length, and reversal changes it once more. For a first letter 1 the lengths after the first three expansions are 2, 2, 3, and the fourth is ab + (3 − a)(3 − b), which is even exactly when a ≠ b. For a first letter 2 the lengths are 2, 4, 6, and the fourth is 9 whatever the second letter, since the six-letter row has three letters of each kind. For 22ij… the third row is i i ī ī i ī, the fourth has 3 + i copies of j and 6 − i of j̄, and the fifth length (3 + i)j + (6 − i)(3 − j) is even exactly when i = j.

*Classes.* Partition the type-1 states by the prefix of the representative; the entries follow the representative's edge, then its mate's, and give k − 1 (not k):

| class | k − 1 | target types |
|---|---|---|
| 1212 | 1, 2 | 1, 2 |
| 1211 | 1, 2 | 1, 1 |
| 12222 | 1, 3 | 2, 2 |
| 12221 | 1, 3 | 2, 1 |
| 1221 | 1, ≥ 4 | 2, any |

**Table 10.1.** In the last row the mate's edge may have k = ∞. The entries follow by deleting through the first 2 in (10.14); for example the mate of 12222… begins 11122. Write the representative of a type-2 state as 2 2 i j a f … and split the type-2 states into the classes 22ij1 (a = 1), 22ii2 (a = 2, i = j), 22122 and 22212. The type-2 edge leaves the ray 2 i j a f …, the type-1 edge leaves 1 ī j̄ a f′ … (replaced by its reflection if its second letter is 1). Consequently 22ij1 sends its type-1 edge to 1211 or 1221, 22ii2 to 12222 or 12221, and 22122 and 22212 to 1212; 22122 sends its type-2 edge to 22ii2 or 22ij1, and 22212 to 22122 or 22ij1 (normalise 2 i j 2 f … by (10.14) and the invariance of the fifth letter). Moreover

  if the type-1 edge of a state goes to 12222, its type-2 edge goes to 22ij1. (10.15)

Indeed the type-1 successor must begin 12222 or 11122, so i = j, a = 2 and f′ = 2; then f = 1, and the fifth letter of the type-2 successor, 1, is unchanged by normalisation. This pairs a cheap return with a forced later cost on the other branch.

*A potential.* Give the classes the integer values U below; the last column gives lower bounds for the values of

  Z = 204·min(k − 1, 4) + U(y(w)) − U([w])

on the two edges (at type-2 states the type-2 edge first; at type-1 states in the order of Table 10.1). An edge with k = ∞ may be given target value 0; it has probability 0.

| class | U | lower bounds for Z |
|---|---|---|
| 22ii2 | 3 | 33, 259 if the type-1 target is 12222; −3, 390 if it is 12221 |
| 22122 | 1 | 2, 290 |
| 22212 | 0 | 1, 291 |
| 22ij1 | 36 | −36, 328 |
| 12222 | 262 | −58, 350 |
| 1212 | 291 | 175, 117 |
| 1211 | 422 | 44, 248 |
| 1221 | 364 | −160, 452 |
| 12221 | 393 | −189, 481 |

**Table 10.2.** The bounds follow by substitution, using that U is at least 262 on type-1 classes and at least 0 on type-2 classes, and (10.15) for the first line. Lowering 390 to 295 in the second case of the first line, every pair has mean exactly 146, and its entries differ from 146 by at most 182 at type-2 states and at most 335 at type-1 states.

*Proof of (10.16).* Let p(x) be the conditional probability, given [w] = x, of the first listed edge. If the pair at x has mean 146 and entries 146 ± a(x), the conditional mean of Z is at least 146 − 2a(x)|p(x) − ½|. By Pinsker's inequality, JS(β) = E[log 2 − H₂(p)] ≥ 2E(p − ½)². Since [w] and y(w) have the same law and U is bounded, E[U(y(w)) − U([w])] = 0; neither orientation needs to be stationary on its own. So, by the Cauchy–Schwarz inequality,

  204·E min(k − 1, 4) ≥ 146 − 2√(E a²)·√(E(p − ½)²) ≥ 146 − √(2·JS(β)·((1 − s)·182² + s·335²)),

which is (10.16). For JS(β) = 0 it gives E(k − 1) ≥ 73/102.

*Proof of (10.17).* At a type-2 state the bit w₁ decides whether the next state has type 1, and the total probability of moving from a type-2 state to a type-1 state is at most s. Jensen's inequality over the type-2 states, and nonnegativity of log 2 − H₂ at type-1 states, give (10.17).

*Proof of (10.18) and (10.19).* For t > 0 give an edge the weight q^{−(k−1)}·t^{1[y(w) has type 1]}. By the two-point log-sum inequality, at each state x,

  H₂(p(x)) − log q·E[k − 1 | x] + log t·P(y(w) has type 1 | x) ≤ log(sum of the two edge weights at x).

At a type-2 state the sum is 1 + t. At a type-1 state Table 10.1 bounds it by M(t): the classes 12222, 1212 and 1211 give the three terms of the maximum; 12221 gives q^{−1}(1 + tq^{−2}), and 1221 at most q^{−1}(1 + max(1, t)·q^{−3}), both covered by the first term for t ≤ 1 and by the third for t ≥ 1. Integrating, and using that y(w) has type 1 with probability s, gives (10.18). For s ≤ 7/23 take t = s/(1 − 2s) ≤ 7/9 (the limit at s = 0); the first term of the maximum is then the largest, and substitution gives exactly (10.19).

*The consequences.* At t = 1, M(1) = 10/9 and (10.18) gives JS(β) + u·log q ≥ s·log(9/5). If β violates (10.8), then s > 0 by (10.17) (at s = 0 it gives JS(β) ≥ log 2), s < log(4/3)/log(9/5) < 1/2 because 2·log(4/3) < log(9/5), and JS(β) < log(4/3) − u·log q ≤ log(4/3) − s·log q. Also E min(k − 1, 4) ≤ u < log(4/3)/log q, so (10.16) gives √(2·JS(β)·V(s)) > 73/102 − log(4/3)/log q, which is the stated lower bound; with s < 0.4895 it exceeds 1.1·10⁻⁵. ∎

`code/near_symmetry.py` checks (10.14) on all prefixes of length 8, and Tables 10.1–10.2 and (10.15) on all rays of length 16 (Appendix D).

*Proof of Theorem 19.* *Sections.* A **prefix permutation** Ψ is a bijection of finite words that preserves lengths and prefixes; ρ is one. Its **section** at v is the prefix permutation Ψ|v with Ψ(vz) = Ψ(v)·(Ψ|v)(z), and e_v(Ψ) ∈ {0, 1} records whether Ψ changes the letter after v. Every section Ψ of ρ, ρ included, satisfies at every word v

  e_{v1}(Ψ) = e_{v2}(Ψ),  e_{v11}(Ψ) ⊕ e_{v21}(Ψ) = 1 ⊕ e_{v1}(Ψ). (10.21)

Indeed, as in the proof of (10.14), a change occurs exactly when the current length is even, and the parity of the next length is known before the last colour is chosen. The two choices for that colour give complementary rows of the same length l, whose next lengths sum to 3l, so their parities differ exactly when l is odd. (10.21) passes to limits of sections in the topology of agreement on every finite level.

*Transitivity.* Suppose Ψ satisfies (10.21) and e_v(Ψ) = 0 at some nonempty v. Then the group generated by the sections of Ψ (Ψ included) acts transitively on every level; so the graph on the words of length d + 1 whose edges are given by these sections and their inverses is connected, with diameter at most 2^{d+1} − 1. To prove this, call (e_∅, e_1) the **pair** of a map satisfying the first identity of (10.21). Pairs add modulo 2 under composition, because the two child changes agree, and the first identity persists under composition and inversion. Replace the constant 1 in the second identity by a parameter κ. It also adds under composition and passes unchanged to sections: a map sends v11 and v21 into opposite child subtrees of the image of v, their last letters do not matter by the first identity, and the chain rule for changes gives the addition rule. A zero at a nonempty word gives two sibling zeros, by the first identity; by (10.21) their sections have pairs (0, 0) and (0, 1) in some order. Some further section has pair (1, ·): if every change vanished, the second identity would read 0 = 1. So the subgroup of products of an even number of sections and their inverses has full pair image and κ = 0. In any group with these two properties choose h with pair (0, 1) and g with a root change. The two sections of h at the children of the root have pairs (1, 0) and (1, 1) in some order, by the second identity with κ = 0. Conjugation by g exchanges these, since (ghg⁻¹)|1 = (g|2)(h|2)(g|2)⁻¹ and pairs are unchanged under conjugation. So the sections at either child of the root stabiliser again form a group with full pair image and κ = 0, and induction on the depth proves transitivity.

The other possibility, that every change at a nonempty word equals 1, makes both child sections equal to C. It does not occur for an actual section of ρ. Every nonempty section of ρ is C∘g_W, where g_W is the composition of the maps g_c over the letters c of a nonempty word W, read from left to right: ρ|i = C∘g_i², and the crossing recursion g_c(iu) = (3 − i)·g_i^c(u) gives g_W|i = g_{E_i(W)}, where E_i(W) is the expansion of W whose first run has colour i. No such g_W is the identity. If g_W were, so would be both g_{E_i(W)}, and N = Σ_j W_j would be even, since each expansion has length N and a trivial crossing has even length. We show by induction on m that a nonempty W with trivial g_W has letter sum divisible by 2^m. Put x = E₁(W) and y = E₂(W); they are complementary, so the letter sums of E₁(x) and E₁(y) add to Σ_{j<N}(x_j + y_j)(1 + (j mod 2)) = 9N/2. Both terms are divisible by 2^m by induction, so 2^{m+1} divides N. This is impossible for N > 0.

*A transitive section forces a fair predictor.* For a word v of length d choose ψ_d(v) to be ψ at some positive prefix of length at least n₀ + d ending in v; one exists by positivity, and every such choice is within δ_d of ψ on that suffix class. Suppose every section Ψ′ of some Ψ satisfying (10.21) (Ψ included) satisfies, for |v| = d,

  |ψ_d(Ψ′v) − (−1)^{e_v(Ψ′)}·ψ_d(v)| ≤ c₀δ_d, (10.22)

with c₀ independent of d, Ψ′ and v. Give the words v2 and v1 the values ψ_d(v) and −ψ_d(v). An edge of the level graph changes this value by at most c₀δ_d. If Ψ has a zero at a nonempty word, joining v1 to v2 by a shortest path gives 2 max_v |ψ_d(v)| ≤ (2^{d+1} − 1)c₀δ_d. By (10.20) the right side is small for infinitely many d. Comparing a positive prefix v of length n₀ + d′ with arbitrarily long positive prefixes ending in its last d′ letters gives |ψ(v)| ≤ δ_{d′}. So the likelihood ratios of the cylinders of β against the fair measure 𝔪̃ are bounded by a constant times ∏_{d≥1}(1 + δ_d), and β has bounded density with respect to 𝔪̃.

*Bounded density gives (10.8).* Let β have bounded density with respect to 𝔪̃, and put L_n(x) = L_n(c₀(x)). Averaging over fair rays gives E L_n = 2qⁿ⁻¹ for n ≥ 1 (complementary last colours), so for t > q the function R = Σ_{n≥0} t^{−n}L_n is integrable under the state law of β, and R ≥ 1. By (10.10), R ≥ 𝒜_t R. The proof of the upper bound in (10.7) now applies with R in place of F: log R is integrable, so its two ends cancel because [w] and y(w) have the same law, and H_β(w₁ | [w]) ≤ log t·E_β k. Letting t ↓ q gives (10.8).

*From admissibility to transport.* Let β′ be the law of σ^{k(w)}w under β, and η = β − β′. Since (μ + ρ_*μ)/2 depends only on the state law of μ, admissibility says exactly

  ρ_*η = −η. (10.23)

After a positive β′-prefix of length at least n₀ + d, the predictor of β′ is also within δ_d of ψ_d at the suffix, since it is a mixture of predictors of β at the prefixes 1^{k−1}2v; and both letters have β′-probability at least ε₀ after n₀.

*Case η ≠ 0.* Write η[v] for the signed mass of a cylinder. The probability m′ = (β + β′ + ρ_*β + ρ_*β′)/4 is ρ-invariant. There are a > 0 and arbitrarily long prefixes v₀ with β[v₀] + β′[v₀] > 0, |η[v₀]| ≥ a·m′[v₀] and |η[ρv₀]| ≥ a·m′[ρv₀] (refine a cylinder of nonzero signed mass and average the signed ratios; the second bound follows from (10.23)). At both prefixes |η| ≥ (a/4)(β + β′). Along all continuations the ratio of the β- and β′-masses changes by a factor between e^{−r} and e^{r}, with r → 0 as the length of v₀ grows, since the differences of log transition probabilities after v are at most δ_{|v|−n₀}/ε₀, which is summable. A zero starting mass stays zero, and the positivity of the descendant cylinders comes from whichever of β, β′ is positive at v₀. As (z − 1)/(z + 1) is a Lipschitz function of log z, a long enough v₀ gives |η[v]| ≥ (a/8)(β[v] + β′[v]) > 0 throughout both descendant trees, and every finite continuation occurs. So the signed predictor (η[v2] − η[v1])/η[v] is within 8δ_d/a of ψ_d at the suffix whenever |v| ≥ n₀ + d. By (10.23) the signed predictors at v and ρv agree up to the next change. Applied at v = v₀sz with arbitrary s and |z| = d, this gives (10.22) for Ψ = ρ|v₀ and all its sections, with c₀ = 16/a. An actual section of ρ has a zero at a nonempty word (*Transitivity* above), so β has bounded density and satisfies (10.8).

*Case η = 0.* If β and ρ_*β are mutually singular, then JS(β) = log 2 and (10.8) holds. Otherwise put m″ = (β + ρ_*β)/2 and take a typical ray in the part where both densities with respect to m″ are positive. Along its prefixes v the conditional suffix laws of β and ρ_*β merge in total variation: the conditional distance to m″ is at most the conditional mean absolute deviation of the relevant density divided by its conditional mean, the denominator has a positive limit, and the numerator tends to 0 by martingale convergence applied to the bounded density and its square. The conditional suffix law of ρ_*β after v is the image under ρ|ρv of the conditional suffix law of β after ρv. Along a subsequence the sections converge on every finite level and both suffix laws of β converge weakly; by positivity both limits charge every cylinder, and the limiting section Ψ carries the first limit law to the second. At every descendant and after any d-letter extension the limiting predictors are within δ_d of ψ_d at the suffix, which gives (10.22) with c₀ = 2. If Ψ has a zero at a nonempty word, we conclude as before. Otherwise a child section of Ψ is C, and (10.22) gives |ψ_d(Cv) + ψ_d(v)| ≤ 2δ_d: positive histories of β and of C_*β of length at least n₀ + d with the same last d letters have next-letter probabilities within 2δ_d. Couple β and C_*β letter by letter after n₀ by maximal agreement. At every step the probability of agreement is at least 2ε₀, and after d consecutive agreements it is at least 1 − 2δ_d; so from any restart there is a fixed positive probability of agreeing forever, and almost surely there are only finitely many mismatches. Since η = 0, β is invariant under w ↦ σ^{k(w)}w, and the Birkhoff theorem for k gives an almost sure limit M ≥ 1 of the average gap between consecutive 2s, with E M = E k; so the frequency of 2 exists and is 1/M. Under the coupled complement this frequency has the reflected law and agrees almost surely with the first, so E(1/M) = 1/2 and E k = E M ≥ 2 by Jensen's inequality. Then u ≥ 1 > log(4/3)/log q, and (10.8) holds. The examples in (a) satisfy (10.20): for finite order r, δ_d = 0 for d ≥ r.

*Proof of (b).* Let μ be invariant under σ and under w ↦ σ^{k(w)}w, with E k < ∞. Its σ-ergodic components are invariant under the second map, since that map shifts by finitely many places and preserves the empirical word frequencies that label the components. On a component, p = μ[2] > 0, and for a bounded cylinder function f the average of f over the first n images of w under the second map samples the shifts immediately after the successive 2s; by the ergodic theorem, dividing by the number of 2s, it tends to p^{−1}∫ 1[w₀ = 2]·f(σw) dμ(w), and by invariance under the second map and bounded convergence this equals ∫ f dμ. So w₀ is independent of σw, and σ-invariance makes μ i.i.d. If β is as in (a) and σ-invariant, then η ≠ 0 is impossible: the proof of (a) gave β bounded density with respect to 𝔪̃, and σ-invariance then forces β = 𝔪̃ (integrate the fair word frequencies), for which η = 0. So η = 0 and β is a mixture of i.i.d. laws. In the two-sided stationary extension the infinite past determines the parameter p by the law of large numbers, and the predictor given the past is 2p − 1, the limit of the finite-past predictors by martingale convergence; so ε₀ ≤ p ≤ 1 − ε₀ almost surely. On the event that the past ends in 1^d the essential range of 2p − 1 has diameter at most δ_d, and conditioning on this event weights the mixing law by (1 − p)^d > 0, which does not change the essential range. Letting d → ∞, p is constant. ∎

*Proof of Theorem 20.* Keep β′ and η. Since ρ fixes the first letter, (10.23) gives η[1] = η[2] = 0. Let s = β[1] and t = β[12] = β[21]. If s = 0, β is the law of 2^∞. Otherwise t > 0, because k is finite, and β[22] > 0, because without 22 the letter after the deleted word 1^{k−1}2 would be 1 almost surely, forcing s = 1. Write a, b₁, c₁, d for the probabilities of a next letter 1 after 11, 21, 12, 22 respectively (a only if β[11] > 0). If β[11] > 0, then a < 1, since k is finite. Also d > 0: if d = 0, then 22 is followed only by 2s, so the mass of 22 is the mass of the atom at 2^∞; this atom is itself admissible, and after removing it the normalised stationary law has no 22, which is impossible. The deleted word consists of a single 2 or ends in 12, so

  β′[1] = t + s·c₁,  β′[11] = b₁·β′[1],  β′[21] = d·(β[22] + s(1 − c₁)),  t = t·c₁ + β[22]·d,

the last by stationarity of 21. With η[1] = 0 these give s = t + s·c₁, so β[11] = s − t = s·c₁, β′[11] = s·b₁ and η[11] = s(c₁ − b₁); and β′[21] = (1 − s)d, η[21] = t(c₁ − d). On a cylinder of length at least 2 with nonzero signed mass the signed conditional continuation is the Markov kernel: subtract the continuation formulas for β and β′, and note that a prefix seen under β′ occurs as a factor under β, hence as a prefix, by σ-invariance. If η[11] ≠ 0, then η[112] ≠ 0 since a < 1. The reflection pairs 112 with 121 and keeps the fourth letter, so by (10.23) the signed predictors at 112 and 121 agree, c₁ = b₁, a contradiction. So b₁ = c₁. If η[21] ≠ 0, the reflection pairs 21 with 22 and changes the third letter, so b₁ + d = 1; since d > 0 the cylinder 212 has nonzero signed mass, its mate is 221 and the fourth letter changes, so c₁ + b₁ = 1. Hence d = c₁, a contradiction. So b₁ = c₁ = d > 0, and β[11] = s·c₁ > 0. Stationarity at 11 gives β[11](1 − a) = t·b₁, hence a = c₁. All four transition probabilities agree, and σ-invariance makes β i.i.d. A nondegenerate i.i.d. law satisfies (10.8) by Theorem 19(a), and the ray 2^∞ differs from its reflection, so its law has JS = log 2. ∎

`code/near_symmetry.py` also checks the three pairings used here (Appendix D).

### 10.11 Where 1 and 2 enter, and the alphabet {1, 3}

Length 2 gives a double exactly one internal cut, length 1 gives none, and at a transition exactly one neighbour is a double: this is why (10.1) needs only two maps. The odd complementary sum 1 + 2 = 3 gives λ₋ ≤ 3/2 ≤ λ₊, the fair sign in Proposition 10.1(b) and Theorem 17(d), the exponent in Theorem 11(c) (3^p/2^{p−f} is not an integer), the single bit w₁ in (10.7), the paired costs {1, 1} or {2, k} at a double and the uniform short edge. The count 2^j in §10.7 uses two children per 2, and the passage from counts of 2s to lengths uses that 111 is not smooth. In §10.10 the binary choice at a double gives the orientation bit, the two outgoing edges and the two incoming labels of each cost, and the mixed-parity restrictions (10.14)–(10.15) force the positive cost at symmetry (equal probabilities alone would not). The odd sum 1 + 2 makes the two parities in (10.21) differ when the common length is odd; this gives the full pair image and the odd coefficient 9 in the proof of Theorem 19. Both steps fail for 1 + 3 = 4.

Over {1, 3} the second bit of the two-bit phase update equals the first (Appendix A); a 3 has two internal cuts and a middle child fixed by reflection; a centred palindrome can have a central 3; complementary lengths sum to 4, and the fair mean 2 makes 2^f·2^p an integer, so the arithmetic obstruction of Theorem 11(c) disappears. Henry's thesis supplies the same-parity comparison [He, Theorem 8.1.5, Lemma 8.2.7, and Proposition 8.2.8: over a same-parity alphabet no smooth sequence contains both u and its complement once D(u) is "almost long"]; see also Remark 9.1. Moreover, over {1, 3} the Palm-fixed laws do not all have the fair mean 2. Grouping aligned pairs of letters (A = 11, B = 13, C = 33), expanding with colour 1 at the first letter of each pair gives the substitution A → B, B → BC, C → ABC, with characteristic polynomial z³ − 2z² − 1 and Perron root s = 2.2055694…; it is primitive (its cube is positive). The law μ obtained from its invariant law by averaging the two positions within a pair satisfies Δ̂μ = μ and b(μ) = s ≠ 2. This is the substitution of the Kolakoski sequence over {1, 3} studied by Baake and Sing [BS, eqs. (2), (5)] (they write the letters in the order 3, 1, with A = 33, B = 31, C = 11). Over {1, 2} the pairing fails already on 12, whose two runs have odd total length. *(Credit for the same-parity comparison: R. Henry's thesis [He]; for the {1, 3} substitution: Baake–Sing [BS].)*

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

## Appendix D. Computation: rays and towers

*[Version 3. The programs consolidate the referees' exact checks of §10; no theorem depends on them.]*

`code/rays_and_towers.py` (standard-library Python, deterministic, about twenty-five seconds) checks: formula (10.1) on 3000 random towers of height 9 (0 mismatches); the reflection formula ρ(iu) = i·C·g_i²(u) against the reflected towers for every orientation ray of length at most 12; the first-return recursion (10.10) and L_n(ρv) = L_n(v) on 300 random rays, and, over all rays, the values

  n:      1  2  3  4  5   6   7   8   9   10   11   12   13   14   15    16
  ℓ₋(n):  2  2  3  4  5   7  10  14  21   31   45   66   99  148  221   331
  ℓ₊(n):  2  4  6  9 14  22  33  50  77  116  174  263  396  594  891  1338

with fair mean exactly 2(3/2)^{n−1}; and Theorem 16(b) (the ρ-symmetry of (10.9) and the cylinder form of stationarity in §10.9) as exact rational identities for every word of length at most 10. `check.sh` compares the output with `expected/rays_and_towers.expected`.

`code/near_symmetry.py` (standard-library Python, deterministic, about one second) checks the prefix formulas (10.14) and the invariance of the fifth letter on all prefixes of length 8; on all rays of length 16, the class of every state, the costs and target types of its two edges (Table 10.1), the restriction (10.15) and the lower bounds of Table 10.2 (edges not determined by 16 letters are skipped; all nine classes occur); the three reflection pairings used in the proof of Theorem 20; and, in floating point, the numerical constants of Theorem 18 and the identity behind (10.19). The tables are proved by hand in §10.10; the program confirms them. `check.sh` compares the output with `expected/near_symmetry.expected`.

## References

- [BD] V. Berthé, V. Delecroix, *Beyond substitutive dynamical systems: S-adic expansions*, RIMS Kôkyûroku Bessatsu B46 (2014), 81–123; arXiv:1309.3960. Definition 5.1, Theorem 5.2.
- [BS] M. Baake, B. Sing, *Kolakoski-(3,1) is a (deformed) model set*, Canad. Math. Bull. 47 (2004), 168–190; arXiv:math/0206098. Eqs. (2), (5).
- [CH] J. Cassaigne, R. Henry, *The complexity of smooth words over binary alphabets*, arXiv:2603.10733 (preprint, v6). Conjecture 1.16, Theorem 1.23, Conjecture 1.24, Theorem 1.30, Theorem 1.31, Corollary 1.38, Theorem 1.40, Proposition 5.1.
- [De95] F. M. Dekking, *What is the long range order in the Kolakoski sequence?*, Report 95-100, TU Delft, 1995; in *The Mathematics of Long-Range Aperiodic Order* (R. V. Moody, ed.), NATO ASI Ser. C 489, Kluwer, 1997, 115–125.
- [Du] R. Durrett, *Probability: Theory and Examples*, 5th ed., Cambridge University Press, 2019. Ch. 4 (convergence of martingales with bounded increments; Radon–Nikodym derivatives as martingale limits).
- [He] R. Henry, *Complexité et minimalité pour les substitutions et les mots lisses*, PhD thesis, Aix-Marseille Université, 2026; HAL tel-05785290. Prop. 6.1.12, Conjecture 7.0.1 (p. 89), Ex. 7.1.7, Cor. 8.1.4 (p. 110), Theorem 8.1.5 and its proof, Theorem 8.1.6 (p. 110), Lemma 8.2.2 (p. 111), Lemma 8.2.7 (p. 113), Proposition 8.2.8 (p. 113).
- [Hu] J. E. Hutchinson, *Fractals and self-similarity*, Indiana Univ. Math. J. 30 (1981), 713–747. §4.4.
- [JMPR] D. Jamet, I. Marcovici, L. Poirier, T. de la Rue, *Frequency of patterns in smooth sequences over the alphabet {1, 3}*, arXiv:2604.11387 (preprint). Definition 2.11, Proposition 2.14.
- [Ka] S. Kakutani, *On equivalence of infinite product measures*, Ann. of Math. 49 (1948), 214–224.
- [Le] G. Letac, *A contraction principle for certain Markov chains and its applications*, Contemp. Math. 50 (1986), 263–273.
- [MWW] A. C. Mitchell, J. J. Walton, M. F. Whittaker, *Self-similarity and chain mixing of the full Kolakoski shift*, arXiv:2611.06878 (preprint, v2). p. 1–2, Theorem A, Lemma 2.3, Proposition 3.1.
- [OM] J. Paglino, *If the Kolakoski sequence misses a phase type, every ergodic law has a parity marker*, kolakoski-results, results/structure/omission-markers. §§0–2, Lemma 2.1, Theorem C (proof, Steps 1, 2 and 4).
- [SH] J. Paglino, *Invariant measures of the smooth Kolakoski hull*, kolakoski-results, results/structure/smooth-hull. §0.
- [We] W. D. Weakley, *On the number of C^∞-words of each length*, J. Combin. Theory Ser. A 51 (1989), 55–62. Corollary 9 (as restated in [CH, Theorem 1.23]; not read in the original).
