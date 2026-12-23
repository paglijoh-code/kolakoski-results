# Two ways for the Kolakoski hull to have infinitely many minimal subsystems

**Author:** Johnny Paglino

**Abstract.** Let K = 1221121221221… be the Kolakoski sequence and X_K its two-sided hull. Dekking's conjecture says that K contains every smooth word. If it fails, X_K may have infinitely many minimal subsystems, and there are two ways in which this can happen. For one of them this note proves necessary conditions, under the hypothesis that 2 has the uniform frequency 1/2 in K (1 and 2 below). For the other one it proves a sufficient condition (3 below). Version 2 adds two controls (4 and 5 below).

1. *A balanced hull.* Suppose that the letter 2 has the uniform frequency 1/2 in the factors of K and that K omits a smooth word. Then every minimal subsystem A of X_K can be cut, for all a, b ≥ 0, into 2^a·3^b closed and open (clopen) pieces that have exactly the same mass under every shift-invariant probability on A.
2. *Long memory.* In the same situation take minimal subsystems A₀, A₁, A₂, … of X_K, each the set of run-length sequences of the next. Where the letters of the runs in A_{j+1} are determined by A_j, let R_j be the radius of the window that is needed to read them. For no d < 3/2 is R_j = O(d^j).
3. *A fast locked cycle.* Suppose that 2 has a frequency φ along the prefixes of K. Let taking run lengths permute p minimal subsystems of X_K in a cycle, none of them invariant under exchange of the letters. If the product of their mean letters is larger than (1+φ)^p, the image of one of them under exchange of the letters is also in X_K, and X_K has infinitely many minimal subsystems.
4. *An example outside the hull.* Above the Thue–Morse shift there are infinite chains of minimal, uniquely ergodic subshifts over {1, 2}, each the set of run-length sequences of the next, with exact balance, letters that are always determined, and any given finite number of derivatives over {1, 2}. So exact balance, determined letters and any fixed finite number of derivatives over {1, 2} do not contradict each other. A contradiction in the situation of 1 and 2 needs more. These chains are not in the hull of K: each member has only finitely many derivatives over {1, 2}, has the masses 3^{−b} only up to some b, and no smooth word is missing from all late members.
5. *A linear programme.* A smooth word is missing from some law with mean letter 3/2 that is fixed under taking run lengths if and only if certain finite linear programmes are all solvable. For K this gives nothing new.

**1 to 3 are statements about objects that may not exist.** It is not known whether K omits a smooth word, whether 2 has a density or a uniform frequency in K, or whether there is a cycle as in 3. Nothing unconditional follows for Dekking's conjecture or for the density of 2s.

**Status.** Every result is proved here from the inputs in §1.3. No proof uses a computation. *Version 1.* The results come from an earlier write-up. A referee rebuilt its proofs of Theorems 1 and 2 for sets that are minimal under the shift and the derivative, and supplied Theorem 2 with free steps and the versions for K. A second referee supplied Proposition 4 with its proof. The writer of this note rebuilt all proofs step by step. The form of Theorems 1 and 2 for every set H with (1.1) and (1.2), the short proof that every chain has infinitely many locked steps, and the last sentence of Proposition 4 are the writer's. A blind reader then read the whole of version 1 line by line, rebuilt all proofs, opened the cited statements at their sources, except [GW], and tested the finite formulas with a separate program. No gap was found in a proof. The repairs that the reader asked for are applied. The remark on eigenvalues in §5 was supplied by this reader. *Version 2* adds Example 5 and Proposition 6, from separate write-ups, input (B4), and the remark on D-minimal sets in §1.2. Two referees rebuilt Example 5. The first sharpened the constants in (b) and (c) and added the partitions in (d); the second gave the present form of the proof. One referee rebuilt Proposition 6 and wrote the present text. The writer of this note rebuilt the proofs of both in the present form. A blind reader then read all that is new in version 2 line by line and rebuilt its proofs, among them input (B4), the passage between laws and flows in Proposition 6(a) and the remark on D-minimal sets in §1.2. The reader opened [BC, §2] and the cited places of our notes, but not [FW], and ran a separate program. No gap was found. The repairs that the reader asked for are applied.

**Disclosure.** Developed with the assistance of AI research tools, directed by the author. For the checking of the proofs see the status above.

---

## 1. Setting

### 1.1 Hulls, derivatives, chains

The setting is that of our notes [FS, §1] and [LL, §1]. We repeat what is needed.

- K = K₁K₂… starts with 1, and its j-th run has length K_j. Cut i ≥ 0 is the place before K_{i+1}. K(s, e] is the word K_{s+1}…K_e, P(i) = K₁ + … + K_i, and P^k is the k-th iterate of P. X_K is the set of two-sided sequences all of whose factors occur in K, and X ⊃ X_K the set of those all of whose factors are smooth. S is the shift, C exchanges the letters 1 and 2, and L(Y) is the set of factors of the points of Y. No point of X contains 111 or 222.
- For x ∈ X with x₋₁ ≠ x₀ (a *run start*) Dx is the sequence of its run lengths, where the run at place 0 gets the number 0. For a set Y put DY = {Dx : x ∈ Y a run start}.
- E_c(y) is the sequence with run lengths y_k, k ∈ ℤ, whose run number 0 starts at place 0 and has the letter c. So D(E_c(y)) = y and E₁(y) = C(E₂(y)). The letters of a run are the *children* of the letter that gives its length. *Descendants* are defined by iteration. For words, E_c(w) is defined in the same way.
- 𝓜 is the set of minimal subsystems of X_K. A minimal subsystem A is *periodic under D* if D^pA = A for some p ≥ 1.
- A *law* on a closed shift-invariant set Y is a shift-invariant probability on Y. It is the law of a uniform site. Its mean letter is b(μ) = ∫x₀ dμ.

**Chains.** A *chain* is a sequence A₀, A₁, A₂, … of minimal subsystems of X with DA_{j+1} = A_j. The step from A_j to A_{j+1} is *free* if CA_{j+1} = A_{j+1}, and *locked* otherwise. Let y ∈ A_j. At a free step E₁(y) and E₂(y) are both in A_{j+1}. At a locked step exactly one of them is, say with the letter β_j(y). The *selector* β_j is a continuous function of y, and β_j(Sy) = 3 − β_j(y) [DZ, Lemma 9.4]. So β_j(y) depends on a finite window of y.

### 1.2 The hypothesis

We consider a set H such that

  H ⊂ X is nonempty, closed and shift invariant, H ≠ X, and DH = H,  (1.1)

  every law on H has the mean letter 3/2.  (1.2)

By compactness (1.2) means: the share of the letter 2 in the words of L(H) tends to 1/2, uniformly, as their length grows. **We know no such H.** There are two cases that matter.

- **H = X_K**, if the letter 2 has the uniform frequency 1/2 in K, that is, max | |w|₂/n − 1/2 | → 0 over the factors w of K of length n, and if K omits a smooth word. *Proof.* **[Change of law:** from the worst factor of K to a uniform site under a law on X_K.**]** For a law μ on X_K the mean of |x[0, n)|₂/n is μ[2]. So μ[2] = 1/2. Every word of L(X_K) occurs in K at arbitrarily late cuts, and its expansion is again a factor of K. So for y ∈ X_K one of E₁(y), E₂(y) is in X_K, by compactness. Conversely DX_K ⊂ X_K [OM, Lemma 3.1(a)]. So DX_K = X_K. ∎ In this case X_K has infinitely many minimal subsystems, and none of them is periodic under D [FS, Theorem 8(b)].
- **H ⊂ X_K is D-minimal, in the first case.** *D-minimal* means minimal among the nonempty closed shift-invariant sets with DH ⊂ H. Then DH = H, since DH has the same properties, and H ≠ X and (1.2) hold because H ⊂ X_K. By [FS, Theorem 8(b)] there is such an H with infinitely many minimal subsystems.

A set H with (1.1) and (1.2) exists if and only if there is a D-minimal one with infinitely many minimal subsystems. For H contains a D-minimal H′, by compactness, and H′ satisfies (1.1) and (1.2). If H′ had only finitely many minimal subsystems, D would map them into themselves, so one of them would be periodic under D and ≠ X. A member of its cycle carries a law with a mean letter ≠ 3/2 [DZ, Proposition 9.2], against (1.2).

*Members of H.* Let A ⊂ H be a minimal subsystem. Then DA is one, and DA ⊂ H. There is also a minimal A′ ⊂ H with DA′ = A: the points of H whose derivative, taken at the start of the run at place 0, lies in A form a nonempty closed shift-invariant set. Take a minimal A′ in it. Then DA′ is minimal [DZ, §9.0] and lies in A, so it is A. So every minimal A₀ ⊂ H is the first member of a chain in H.

### 1.3 Inputs

- **(B1)** Tile words [DZ, §0.2]: for a letter c and letters e₁, …, e_h let W(c; e₁…e_h) = E_{e_h}(… E_{e₁}(c) …). Every smooth word is a factor of such a word [OM, Lemma 0.2], and L(X) is the set of smooth words [DZ, §0.1].
- **(B2)** Selectors [DZ, Lemma 9.4], quoted above. X has no periodic point [DZ, Lemma 9.3(a)]. If A is a minimal subsystem of X, so is DA [DZ, §9.0]. DX_K ⊂ X_K [OM, Lemma 3.1(a)].
- **(B3)** For §4 only, except that [DZ, Proposition 9.2] is also used for the remark on D-minimal sets in §1.2. A *cycle* consists of different minimal subsystems L₀, …, L_{p−1} of X with DL_{i+1} = L_i, indices mod p. If all its steps are locked, its members are linearly recurrent [DZ, Proposition 9.3], so each has exactly one law [Du, Theorem 15], with mean letter m_i, and ∏m_i is an algebraic integer [DZ, Proposition 9.2 with its proof]. X_K has finitely many minimal subsystems if and only if each of them is periodic under D [FS, Proposition 6].
- **(B4)** For Example 5 only. The two-sided Thue–Morse shift B over {1, 2} is minimal and uniquely ergodic [BC, §2]. The substitution 1 → 12, 2 → 21 maps B into B, and each point of B is a shift of an image. The words 111, 222, 12121 and 21212 do not occur in B: 111 or 222 would contain a block 11 or 22, and 12121 or 21212 would come from 111 or 222. Its words of length 3 are 112, 121, 122, 211, 212, 221, and each has the mass 1/6. For by unique ergodicity a uniform site of B is a uniform place in the block over a uniform site of B. **[Change of law:** from a uniform site of B to a uniform site of its image; all blocks have the length 2, so no weight is needed.**]** The word 11 occurs only across the boundary of the blocks 21, 12, which come from the word 21. So the mass of 11 is half that of 21. By the symmetry under C, 11 and 22 have the mass 1/6, and 12 and 21 the mass 1/3. As 111 and 222 do not occur, the masses of the six words follow. For Proposition 6 only: a word of length at least p + p′ with the periods p and p′ has the period gcd(p, p′) [FW].

**Lemma 0.** *Let H satisfy (1.1). There is an h such that among any h consecutive steps of a chain in H at least one is locked.*

*Proof.* As H ≠ X, some smooth word w is not in L(H). By (B1) w is a factor of some W(c; e₁…e_h). Suppose that the h steps from A_j to A_{j+h} are free. A_j contains the letter c, as 111 and 222 do not occur. For j ≤ i < j + h and each word v ∈ L(A_i), both E₁(v) and E₂(v) are in L(A_{i+1}). So L(A_{j+h}) contains W(c; e₁…e_h), and w ∈ L(H), a contradiction. ∎

If K omits a smooth word and H = X_K, h = 2 serves: two consecutive steps are never both free [FS, proof of Lemma 2.2; it uses OM, Theorem C(c)].

## 2. Equal masses

**Theorem 1.** *Let H satisfy (1.1) and (1.2), and let A ⊂ H be a minimal subsystem.*
- (a) *For every number t ∈ ℤ[1/6] there is a continuous f: A → ℤ with ∫f dμ = t for every law μ on A.*
- (b) *For all integers a, b ≥ 0 there is a partition of A into d = 2^a·3^b clopen sets, each of which has mass exactly 1/d under every law on A.*

ℤ[1/6] is the set of the numbers m/(2^a3^b). A continuous f: A → ℤ depends on a finite window, so (b) says that finitely many patterns can be distributed into d classes whose frequencies in the words of A all tend to 1/d, uniformly, as the length of the words grows.

*What it does not say.* The pieces in (b) are not permuted cyclically by S, and we do not obtain an eigenvalue of S. Small cases are simple. For d = 2, if the step from A to A₁ is locked, its selector cuts A into two halves that S exchanges. For d = 3, take the places that are not run starts, the run starts with the letter 1, and those with the letter 2. For d = 4 we know no such direct description.

*Proof of (a).* Take a chain A₀ = A, A₁, … in H. Let l_n be the number of locked steps among the first n. By Lemma 0, l_n → ∞.

*One step.* Let g_j = 2 at a free step and g_j = 1 at a locked one. For a continuous φ: A_{j+1} → ℤ let

  (T_jφ)(y) = Σ_c Σ_{0≤i<y₀} φ(SⁱE_c(y)), y ∈ A_j,

where c runs over the letters with E_c(y) ∈ A_{j+1}. T_jφ is continuous with integer values, since the selector is continuous. For a law μ on A_j let μ′ be its *lift*: choose y with density y₀/b(μ) with respect to μ, choose c among the g_j allowed letters with equal probabilities, and move the origin of E_c(y) to a uniform place of its run number 0. **[Change of law:** from a uniform site of A_j to a uniform site of A_{j+1}. The fair choice at a free step belongs to the definition of this one lift. Nothing is assumed about how K chooses its letters.**]** The map (y, c) ↦ (Sy, 3−c) preserves the allowed pairs, and it describes the passage to the next run. So μ′ is a law on A_{j+1} ⊂ H. By definition

  ∫T_jφ dμ = g_j·b(μ)·∫φ dμ′ = g_j·(3/2)·∫φ dμ′.  (2.1)

The last step uses (1.2) for μ.

*n steps.* Put F_n = T₀T₁⋯T_{n−1}1, a continuous function A → ℤ. It does not depend on a law. By (2.1), for every law μ on A,

  ∫F_n dμ = 2^{n−l_n}·(3/2)ⁿ = 3ⁿ/2^{l_n}.  (2.2)

*n-starts.* Let B_n ⊂ A be the set of the points x such that x, Dx, …, D^{n−1}x are all run starts. It is clopen. For a law μ on A let μ₁ be the law of Dx if x is chosen at a uniform run start. **[Change of law:** from a uniform site of A to a uniform run start.**]** It is a law on DA ⊂ H. The runs have mean length b(μ₁) = 3/2, so the run starts have mass 2/3, and μ(B_n) = (2/3)·μ₁(B_{n−1}), where B_{n−1} is taken in DA. By induction μ(B_n) = (2/3)ⁿ.

*Conclusion.* Let V be the set of the numbers t for which some continuous f: A → ℤ has ∫f dμ = t for all laws μ on A. V is a group and contains 1, 3ⁿ/2^{l_n} and 2ⁿ/3ⁿ. As 3ⁿ and 2^l are coprime, 2^{−l_n} is an integer combination of 3ⁿ/2^{l_n} and 1, and 3^{−n} one of 2ⁿ/3ⁿ and 1. In the same way 1/(2^l3ⁿ) is one of 2^{−l} and 3^{−n}. As l_n → ∞, V ⊃ ℤ[1/6]. ∎

*Proof of (b).* Let d = 2^a3^b ≥ 2, and let f be as in (a) with t = 1/d. By compactness of the set of laws the means (1/l)·Σ_{i<l} f(Sⁱx) tend to 1/d, uniformly in x ∈ A. **[Change of law:** from all laws on A to every point of A, by compactness.**]** So there is an l₀ such that for l ≥ l₀ and x ∈ A

  0 ≤ (d − 1)·Σ_{i<l} f(Sⁱx) ≤ l,  (2.3)

because 0 < (d−1)/d < 1. A has no periodic point. So there is a nonempty clopen U ⊂ A with U ∩ SⁱU = ∅ for 0 < i < l₀. By minimality the return times to U are bounded, and they are at least l₀. Divide U into finitely many clopen sets U_k such that the return time l_k and the values f(Sⁱx), 0 ≤ i < l_k, are constant on U_k. The sets SⁱU_k, 0 ≤ i < l_k, form a partition of A. Let s_k be the constant sum of these values. For m = 1, …, d − 1 let the piece number m consist of the SⁱU_k with (m−1)s_k ≤ i < m·s_k, for all k. By (2.3) there is room for this. The last piece is the rest. For a law μ on A each of the first d − 1 pieces has the mass Σ_k s_k·μ(U_k) = ∫f dμ = 1/d. So the last one has the mass 1/d too. ∎

*Remarks.* (i) The powers of 3 need no locked step. (ii) The proof uses (1.2) only for the laws on the members of one chain that starts at A, and on the sets DⁱA. No law on the rest of H enters. (iii) Over the run lengths {1, 3} the mean letter of a balanced law is the integer 2. Then (2.2) is an integer, and only the powers of 2 are left, from the n-starts.

## 3. Selectors with long memory

Take a chain A₀, A₁, … in H. At a locked step let R_j be the least r ≥ 0 such that β_j(y) depends only on y₋ᵣ…yᵣ for y ∈ A_j. At a free step put R_j = 0. A *history* of y ∈ A₀ is a sequence y⁰ = y, y¹, y², … with y^{j+1} = E_c(y^j) ∈ A_{j+1} for some c. At a locked step c = β_j(y^j), and at a free step c is arbitrary. For a word w of L(A₀) let λ_j(l) be the least number of descendants after j steps that a word of length l has in any history of any point of A₀ (by the proof of (3.1) it does not matter from which place the history is read). So λ_j(l) ≥ l, and λ_j(l) does not decrease in l.

**Theorem 2.** *Let H satisfy (1.1) and (1.2), and let A₀, A₁, … be a chain in H.*
- (a) *For every l there are infinitely many j with R_j > λ_j(l).*
- (b) *For every d with 0 < d < 3/2, sup_j R_j·d^{−j} = ∞. So Σ_j (1 + R_j)·d^{−j} = ∞ for 1 < d < 3/2, and limsup R_j^{1/j} ≥ 3/2.*
- (c) *No nonempty open subset U of A₀ decides all letters at the locked steps. That is: there are two points of U and one choice of the letters at the free steps, used for both, for which some letter at a locked step differs. If all steps are locked, the set of the sequences (β_j(y^j))_{j≥0}, y ∈ U, is uncountable if U is clopen, and it has no isolated point.*

R_j is a worst case over A_j, and λ_j(l) is a worst case over words and histories. No law is used in the statement.

So the letters are determined, at each locked step, by a finite window. But if all steps are read back to A₀, no window of A₀ serves for all of them. By (a), the window for some late steps is longer than anything that grows out of a given word.

*Proof.* *Lengths.* For y ∈ A₀ let N_n(y, c) be the number of descendants of y₀ after n steps in the history with the letters c = (c₀, …, c_{n−1}). **Claim:** F_n(y) = Σ_c N_n(y, c), over the 2^{n−l_n} histories of length n. For n = 1 this is the definition of T₀. In general F_n(y) = Σ_{c₀}Σ_{i<y₀}F′(SⁱE_{c₀}(y)), where F′ is the function F_{n−1} of the chain A₁, A₂, …. By induction F′(SⁱE_{c₀}(y)) adds up the numbers of descendants of child number i of y₀, over the histories in which the origin is this child. If we move the origin to the child number 0, the same two-sided sequences are read from another place. The letter at the new origin is the old one if the number of runs between the two places is even, and the other one if it is odd. This number is known from the earlier steps. So the histories read from the two places correspond one to one, and the claim follows.  (3.1)

*(a)* Suppose that R_j ≤ λ_j(l) for all but finitely many j. The other j can be included if l is enlarged, since λ_j(l) ≥ l. So let R_j ≤ λ_j(l) for all j ≥ 0. Let y, z ∈ A₀ agree on the places from −l to l. Follow a history of y and one of z with the same letters at the free steps. We claim that after j steps they have the same descendants of the places −l, …, l around the origin. If this holds for j, the sequences y^j and z^j agree on at least λ_j(l) ≥ R_j places on each side of 0 (on the right the common word comes from l + 1 letters, and λ_j(l + 1) − 1 ≥ λ_j(l), since each letter has a descendant). So the letter at step j is the same for both, also if the step is locked. The runs alternate. So this one letter fixes the letters of all runs that come from the common block, and the claim holds for j + 1. In particular N_n is the same for y and z. By (3.1) every F_n is determined by the window y₋ₗ…yₗ.

Fix a law μ on A₀. Then all numbers ∫F_n dμ lie in the group G generated by the masses μ[w] of the finitely many windows w of length 2l + 1. G is a finitely generated subgroup of ℝ. So G ∩ ℚ is finitely generated, and the denominators of its elements are bounded. By (2.2) 3ⁿ/2^{l_n} ∈ G for all n, and l_n → ∞. This is a contradiction.

*(b)* We may suppose d > 1. Choose d′ with d < d′ < 3/2. By (1.2) and compactness there is a constant C₁ such that each word w ∈ L(H) has a letter sum of at least d′|w| − C₁. **[Change of law:** from all laws on H to every word of L(H), by compactness.**]** The letter sum is the length of an expansion of w, for either first letter. If l is large, this gives λ_j(l) ≥ c·d′^j with c > 0 for all j. By (a) R_j > c·d′^j for infinitely many j. The rest follows.

*(c)* Suppose that U decides all letters at the locked steps. By minimality there is a g such that for each y ∈ A₀ some Sⁱy with 0 ≤ i < g is in U, and we may take U clopen. So a finite window of y gives such an i. A history of y, read from the descendants of the place i, is a history of Sⁱy. By the argument for (3.1) its letters are known from those at y and from y₀…y_{i−1}, step by step, and conversely. So the free letters at y give those at Sⁱy, these give the locked letters at Sⁱy, and these the locked letters at y. Hence a finite window of y and the letters at the free steps determine all N_n(y, ·). By (3.1) all F_n depend on one finite window, which was excluded in the proof of (a).

Let all steps be locked and let U be clopen. The map κ: y ↦ (β_j(y^j))_j is continuous. If κ(U) had an isolated point σ, then κ⁻¹(σ) ∩ U would be a nonempty open set that decides all letters. So κ(U) is a nonempty compact set without isolated points, and it is uncountable. ∎

**Corollary 3 (the sequence K).** *Suppose that the letter 2 has the uniform frequency 1/2 in K, and that one of the following holds.*
- (i) *Some A ∈ 𝓜 and some d = 2^a·3^b have the property that A has no clopen subset of mass 1/d under every law on A.*
- (ii) *Some chain of members of 𝓜 has R_j = O(d^j) for some d < 3/2.*

*Then K contains every smooth word.*

*Proof.* Otherwise H = X_K satisfies (1.1) and (1.2) by §1.2. ∎

All three conditions are open for K. If K contains every smooth word, X_K = X, and the theorems say nothing.

*Two remarks.* (i) *Random chains.* Let a probability on the space of chains in H be invariant under deletion of the first member. Then ∫log(1 + R₀) = ∞, if R₀ is measurable. For if this integral is finite, Σ_j Pr(R_j > c^j) = Σ_j Pr(log R₀ > j·log c) < ∞ for each c > 1. By the lemma of Borel and Cantelli almost every chain has R_j ≤ c^j for all large j, against (b) if c < 3/2. Here the law on chains is a hypothesis. (ii) *No compactness.* Let no minimal subsystem of H be invariant under C. Then all steps are locked, and the set of minimal subsystems of H is not closed under limits of languages. For if R_j > 0, there are y, z ∈ A_j that agree on a window of radius R_j − 1 and have different selectors. So A_{j+1} contains two points that are complementary on a window of at least this radius. Along a subsequence with R_j → ∞ a limit Z of the sets A_{j+1} contains a point x and also Cx. If Z were minimal, it would be invariant under C.

## 4. A fast locked cycle leaves

In this section H plays no role. The hypothesis is weaker: a frequency along the prefixes of K, not a uniform one. By [FS, Proposition 6(d)] 𝓜 is infinite if and only if some A ∈ 𝓜 with CA ⊂ X_K and CA ≠ A is periodic under D, or some D-minimal subset of X_K has infinitely many minimal subsystems. Sections 2 and 3 concern the second way, this section the first one. Sections 2 and 3 need the balance (1.2). Proposition 4 gives a condition that is sufficient for the first way, not a necessary one.

**Proposition 4 (a fast locked cycle leaves).** *Let #{i ≤ M : K_i = 2} = φM + o(M), and put b = 1 + φ. Let L₀, …, L_{p−1} be a cycle of minimal subsystems of X_K without free step, and let m_i be the mean letter of the only law on L_i. If ∏m_i > b^p, then CL_i ⊂ X_K for some i. This CL_i is not periodic under D, and X_K has infinitely many minimal subsystems.*

*Proof.* Suppose that no CL_i is contained in X_K. Then for each i some word u_i ∈ L(CL_i) is not in L(X_K). A word that occurs infinitely often in K is in L(X_K), by a limit of centred copies. So each u_i occurs only finitely often in K. So there is s₀ such that no u_i starts at a cut ≥ s₀. By minimality there is N such that every word of L(CL_i) of length at least N contains u_i, for each i. So

  no word K(s, e] with s ≥ s₀ and e − s ≥ N lies in any L(CL_i).  (4.1)

As L₀ ⊂ X_K, there are s ≥ s₀ and e ≥ s + max(N, 3) with K(s, e] ∈ L(L₀). Put x_k = P^k(e) − P^k(s). The word K(P(s), P(e)] is an expansion of K(s, e]. So it lies in L(L₁) or in L(CL₁), since DL₁ = L₀. It starts at P(s) ≥ s₀ and is at least as long as K(s, e]. By (4.1) it lies in L(L₁). We can repeat this. So K(P^k(s), P^k(e)] ∈ L(L_{k mod p}) for all k.

x_{k+1} is the letter sum of this word, and x_k → ∞, since 111 does not occur. **[Change of law:** from the only law on L_i to single words of K, by unique ergodicity.**]** The mean letter of long words of L(L_i) tends to m_i, uniformly. So x_{k+1}/x_k − m_{k mod p} → 0, and x_k^{1/k} → (∏m_i)^{1/p} > b. On the other hand x_k ≤ P^k(e), and P(M)/M → b gives P^k(e)^{1/k} → b. This is a contradiction.

So CL_i ⊂ X_K for some i. It is minimal, CL_i ≠ L_i since the step to L_i is locked, and D(CL_i) = DL_i. If CL_i were periodic under D, with a common period n we would get CL_i = D^{n−1}(DL_i) = L_i. So it is not periodic, and 𝓜 is infinite by [FS, Proposition 6]. ∎

The proof follows one word of K up to the first exit into some CL_i. It does not say what happens later, or how often such exits occur.

*Consequences.* If 𝓜 is finite and 2 has the frequency φ, every cycle in X_K without free step has ∏m_i ≤ b^p. If b is not an algebraic integer, for instance for φ = 1/2, then ∏m_i ≠ b^p by (B3). For limit laws of K, see [LL, Theorem 7 and Corollary 8]: in a limit over prefixes of K, a cycle without free step and with ∏m_i < b^p has mass 0.

**An open statement.** Take p = 1 and φ = 1/2. Then L = DL ≠ CL, and Proposition 4 says that b(L) > 3/2 forces CL ⊂ X_K.

> **(Slow)** *Let K omit a smooth word, let the letter 2 have density 1/2 in K, and let L be a minimal subsystem of X_K with DL = L ≠ CL. Then b(L) < 3/2.*

**We cannot prove (Slow), and we do not know whether such an L exists.** (Slow) would follow if CL ⊄ X_K for all these L, by Proposition 4 and b(L) ≠ 3/2. This stronger statement is part of what is needed to exclude the first way. If (Slow) holds, each such L has mass 0 in every limit over prefixes of K [LL, Theorem 7(b)].

If 2 has the uniform frequency 1/2, all laws on X_K have the mean 3/2. Then no minimal subsystem of X_K except possibly X is periodic under D [FS, Theorem 8(b)], and this section has no object.

## 5. What is open, an example, a linear programme, laws, tests

- It is not known whether an H with (1.1) and (1.2) exists. Theorems 1 and 2 do not exclude it. The 6-adic odometer with the residues 0 and 2 mod 3 as run starts has the masses of Theorem 1. So these masses alone are not contradictory. This model has no letters that are read back as run lengths. Example 5 below has such letters, but only finitely many derivatives.
- We do not know whether a member of such an H must have the 6-adic odometer as a factor. Equal masses do not give an eigenvalue in general [CDP, Remark 17]. They do if every continuous g: A → ℤ with ∫g dμ = 0 for all laws μ on A has the form h − h∘S with a continuous h: A → ℤ. For then, with f as in Theorem 1(a) for t = 1/d, df − 1 = h − h∘S, and exp(2πi·h/d) is an eigenfunction for exp(2πi/d). We do not know whether A has this property.
- It is not known whether there is a cycle of minimal subsystems of X_K without free step. For a morphic K there is one [FS, proof of Theorem 8], but it is not known whether K is morphic.
- Nothing is said about the existence or the value of the density of 2s. In §§2 and 3 the balance is a hypothesis.

**Example 5 (chains above the Thue–Morse shift with any given finite number of derivatives).** In this example and in Proposition 6 the words derivative, chain, locked step and law are used in the same way for sequences over {1, 2} that need not lie in X. *Let B be the two-sided Thue–Morse shift over {1, 2}. For every m ≥ 1 there are minimal, uniquely ergodic subshifts B₀, B₁, B₂, … over {1, 2} with DB_{j+1} = B_j and D^mB₀ = B, such that for all j ≥ 0, with n = m + j:*
- (a) *D^kB_j is a subshift over {1, 2} for k ≤ n + 1, but D^{n+2}B_j contains the letter 3. So no B_j is contained in X.*
- (b) *CB_j ∩ B_j = ∅. The letters of the runs in B_{j+1} are given by a continuous selector on B_j, and its radius is at least (3ⁿ + 1)/2.*
- (c) *|Σ(x_i − 3/2)| ≤ 3ⁿ over every interval. So the mean letter is 3/2.*
- (d) *For all a ≥ 0 and 0 ≤ b ≤ n there is a clopen set whose first 2^a·3^b translates under S form a partition of B_j. The integrals of the continuous functions B_j → ℤ are exactly the numbers t/(2^a·3^{n+1}) with t ∈ ℤ and a ≥ 0.*
- (e) *Every smooth word occurs in B_j for all large j.*

*What it shows.* A chain can have all of the following: exact balance on every member, only locked steps, radii that grow at least like 3^j, equal pieces for all 2^a·3^b with b ≤ m, and m derivatives over {1, 2}. So for no fixed m can these properties alone exclude an H with (1.1) and (1.2).

*What it does not show.* It is not an example of such an H. (1) The bottom row B contains words that are not smooth, since D²B contains the letter 3, and each member has only finitely many derivatives over {1, 2}. (2) On B_j the number 3^{−b} is an integral only for b ≤ n + 1. In Theorem 1 it is one for every b. (3) By (e) no smooth word is missing from all late members. In a chain in H some smooth word is missing from all members. (4) We do not know whether the balance is uniform in j. If it were, every law on X would have the mean letter 3/2, which is open.

*Proof.* *Expansions.* For a word w and letters c₁, c₂, … let w_j be its j-th expansion, where the expansion number i starts with the letter c_i. Let L_j be the length of w_j, and d_j the number of its 2s minus the number of its 1s. Then L_{j+1} = (3L_j + d_j)/2. If c_j is exchanged, d_j changes its sign (j ≥ 1). The *current letters* at a place of w are the first letters of the expansions of the rest of w from there. At the start they are c₁, c₂, …. After w the current letter number j + 1 is c_{j+1} if L_j is even, and the other letter if L_j is odd. Let U₀ = 1, V₀ = 2, U_{n+1} = U_nV_n, V_{n+1} = V_nU_n. We call U_n and V_n the n-blocks.

*Claim 1.* For all c₁, c₂, …: d_j(U_n) = d_j(V_n) = 0 for j < n, and d_n(V_n) = −d_n(U_n). This is clear for n = 0. If it holds for n, both n-blocks have L_j = 3^j·2^{n−j} for j ≤ n. This is even for j < n and odd for j = n. So after an n-block the current letters number 1 to n are the same as before, and number n + 1 is exchanged. Hence d_j(U_nV_n) = d_j(U_n) + d_j(V_n) = 0 for j ≤ n, d_{n+1}(U_nV_n) = d_{n+1}(U_n) − d_{n+1}(V_n), and d_{n+1}(V_nU_n) is the negative of this. The first equation also holds for V_nU_n.

*Claim 2.* Let U_n and V_n both be read from c₁, …, c_n. At their 2^{n+1} places each combination of a letter and n current letters occurs exactly once. This is clear for n = 0. In U_nV_n and V_nU_n, both read from the same n + 1 letters, each half is read once with c_{n+1} and once with the other letter, by Claim 1. At each place inside a half this exchanges the current letter number n + 1 and no earlier one. So the claim for n + 1 follows.

*The chain.* Fix c₁, c₂, …. Let P_n and Q_n be the n-th expansions of U_n and V_n. Both have the length 3ⁿ. By Claim 1 every n-block in a sequence of n-blocks can be read from c₁, …, c_n, and the n-th expansion of the sequence consists of the words P_n and Q_n in the same order. Each point of B is, up to a shift, a sequence of n-blocks in the order of another point of B, and every point of B gives such an order. Let A_n be the set of all shifts of the sequences that arise from the points of B if 1 is replaced by P_n and 2 by Q_n. So A₀ = B. As both words have the same length, A_n is closed, minimal and uniquely ergodic like B. An (n+1)-block consists of two n-blocks, so DA_{n+1} = A_n. Put B_j = A_{m+j}.

*The selector.* The words 12121 and 21212 do not occur in B. So 11 or 22 occurs in every five letters of a point of B, and only across a boundary of the blocks 12 and 21. So a window shows these blocks. Their sequence is again a point of B, so by induction a window shows the k-blocks for each k. Let z ∈ A_n. Take run lengths n times, always from the run at the current place. This leads to a point of B, and a window of z determines a window of it. So a window of z determines the distance i of place 0 from the start of its expanded (n+1)-block. In A_{n+1} the run that belongs to this start has the letter c_{n+1}, and the letters of the runs alternate. So the run over place 0 has the letter c_{n+1} if i is even, and the other letter if i is odd. This is a continuous selector. The other choice of the letters gives CA_{n+1}, and the two sets are disjoint, since z determines the letter.

*(a)* D^kA_n = A_{n−k} for k ≤ n. The prefix 1221211221121221 of the Thue–Morse word has the run lengths 1, 2, 1, 1, 2, 2, 2, 1, 1, 2, 1. So DB is a subshift over {1, 2} that contains 12221, and D²B contains the letter 3. *(b)* 11 is a word of B, so P_nP_n occurs in A_n. Corresponding places of the two copies have the odd distance 3ⁿ, so their selectors differ. At the two central places the windows of radius (3ⁿ − 1)/2 agree. *(c)* A_n is cut into words P_nQ_n and Q_nP_n of length 2·3ⁿ, and by Claim 1 each has equally many 1s and 2s. So a prefix or a suffix of such a word has |Σ(x_i − 3/2)| ≤ 3ⁿ/2. The sum over an interval is, up to complete words, a sum or a difference of at most two such sums. *(d) Partitions.* The starts of the a-blocks in B give a clopen set of places in A_n that returns exactly after every 3ⁿ·2^a places. The union of its translates by the multiples of 2^a·3^b below 3ⁿ·2^a is the required set. *Integrals for B.* The six words of length 3 in B have the mass 1/6 each (B4). For large k a continuous f: B → ℤ depends only on the place in the k-block and on the types of this block and its two neighbours. So its integral is an integer multiple of 2^{−k}/6. The starts of a U_k that is followed by a V_k have the mass 2^{−k}/3. So the integrals for B are the numbers t/(3·2^a). *Integrals for A_n.* A uniform site of A_n is a uniform place in one of the words P_n, Q_n over a uniform site of B. **[Change of law:** from a uniform site of B to a uniform site of A_n; all words have the same length, so no weight is needed.**]** So each integral for A_n is 3^{−n} times the integral of a continuous integer function on B. Every such function occurs: put its values on the first places of the words, and 0 elsewhere. *(e)* By (B1) a smooth word is a factor of some W(c; e₁…e_h). For n > h it is a factor of W(2; f₁…f_{n−h}e₁…e_h) with f_{n−h} = c. By Claim 2 A_n contains W(2; g₁…g_n) for all letters g₁, …, g_n.

*Uniform balance.* Suppose that the averages of x_i − 3/2 over the words of length l of B_j tend to 0, uniformly as l and j tend to infinity. By (e) every word of L(X) of length l occurs in B_j for all large j. So the averages tend to 0 uniformly on L(X), and every law on X has the mean letter 3/2. **[Change of law:** from the worst word of L(X) to a uniform site under a law on X.**]** ∎

**Proposition 6 (one balanced law that omits a word).** For a law μ let D_*μ be the law of Dx, where x is a uniform run start. **[Change of law:** from a uniform site to a uniform run start.**]** *Let u be a smooth word.*
- (a) *The following are equivalent. (i) Some law μ on X has D_*μ = μ, the mean letter 3/2 and μ[u] = 0. (ii) For every J there is a law on the sequences x for which x, Dx, …, D^Jx are over {1, 2}, such that each of these rows omits u and has the mean letter 3/2 (row number j under the law D_*ʲμ). For given J this is a finite linear programme.*
- (b) *Let 2 have density 1/2 in the prefixes of K. If (ii) fails for some J, then u occurs in K with positive lower density.*
- (c) *For each J, the condition in (ii) holds for all u with |u| ≥ 2·3^J + 4·(9/2)^J.*

*Proof.* (a) Let (ii) hold. By compactness there is a law on X for which all rows omit u and have the mean 3/2; for runs have length at most 2, so the run starts have mass at least 1/2, and D_* is continuous. A sequence all of whose derivatives are over {1, 2} is in X. Let M be the set of these laws. For μ ∈ M the run starts have the mass 2/3, so D_*μ is 3/2 times a linear and continuous function of μ. Hence D_* of a mixture is the mixture, M is convex and compact, and D_*M ⊂ M. A limit of the averages (1/n)Σ_{i<n}D_*ⁱμ satisfies (i). The converse is clear. *Programme:* read row J letter by letter, with all descendants, and note in each row the longest suffix that is a proper prefix of u. This suffix shows the last letter of the row (if it is empty, the last letter is not the first letter of u). So the letters of the next runs are known, and we have a finite graph; an edge is allowed if no row completes u. Seen from a uniform site of row J, a law gives a flow of total mass 1 on it. Conversely, such a flow is the law of an edge of a stationary two-sided random path. In each row the noted suffix is the true one, since it is determined by the last |u| letters, and each step writes at least one letter in each row. So the path gives rows that omit u, each the sequence of run lengths of the next one below. Weight it by the number of descendants in row 0 and move the origin to a uniform one of them. This gives the law on row 0. **[Change of law:** from a uniform site of row 0 to one of row J, and back with this weight.**]** The mean of row j is 3/2 if and only if the flow writes on average as many 2s as 1s in row j. These are linear conditions. (b) Otherwise the uniform laws on the cuts below suitable N_k → ∞ converge to a law μ on X_K with μ[u] = 0. **[Change of law:** from counting in prefixes of K to a uniform site under μ.**]** D_*ʲμ is the limit for the cuts below Q^j(N_k), where Q(N) ≥ N/2 is the number of runs that start below N. As N_k/2^j ≤ Q^j(N_k) ≤ N_k, the share of the occurrences of u below Q^j(N_k) tends to 0 too. So all rows of μ omit u and have the mean 3/2. (c) For n ≥ J expand the periodic sequence …U_nV_nU_nV_n… J times. By Claim 1 all rows have the mean 3/2 and a period of at most 2^{n+1}(3/2)^J. Their least periods are at least 2^{n+1}, since U_n ≠ V_n and since D does not increase least periods. Take n = J, and then the least n with 2^{n+1} > 2·3^J. The least periods are at most 2·3^J in the first case, and in the second they lie between this number and 4·(9/2)^J. By the theorem of Fine and Wilf no word as long as u occurs in rows of both. So one of the two omits u in all rows. ∎

*This is not a step towards Dekking's conjecture.* That (i) fails for every smooth u means: every law on X with D_*μ = μ and mean 3/2 has full support. If all laws with D_*μ = μ have the mean 3/2, this is the open statement N of [DZ, Corollary 1.1 and Theorem 27], which implies Dekking's conjecture. By (c) no single J serves for all u. For |u| ≤ 26 (i) fails without any use of the means [DZ, Appendix B; a computation], so we know no word for which (b) gives something new. **For K the programme gives nothing new**, and density 1/2 is itself a hypothesis in (b).

**Laws.** In §§2 and 3 all masses are masses of a uniform site, and they are the same for every law on A. The changes of law are marked: from the worst factor of K to a uniform site (§1.2), to the lift and to a uniform run start (Theorem 1(a)), and from all laws to every point or word by compactness (Theorems 1(b), 2(b)). In the additions of version 2 they are: from B to its image (B4) and to A_n (Example 5(d)), from the worst word of L(X) to a law (end of Example 5), to a uniform run start and between the rows 0 and J (Proposition 6(a)), and from prefixes of K to a law (Proposition 6(b)). The fair choice in the lift is a device. No letters of K are assumed to be fair or independent, and no law on ancestors is used. R_j, λ_j(l) and the constant C₁ are worst cases. In Remark (i) of §3 a law on chains is assumed. In §4 the frequency is counted in prefixes of K, and the only law on L_i is passed to single words, as marked. In Example 5, (b) and (c) are worst cases, (e) is a statement of existence, (d) is about the only law, and Claim 2 is a count that is used only for existence. Proposition 6 is about single laws, not about all laws on a set. In its part (b) the frequency is counted in prefixes of K.

**Tests.** `check.sh` runs three programs. `code/masses.py` works with exact fractions. Finite cyclic words stand in for the A_j. They test (2.1), (2.2), (3.1) and the masses of the n-starts, with the true means in place of 3/2. It also tests the integer combinations, the construction in the proof of (b) for d = 3 on a period-doubling sequence, and the step "one letter at the centre fixes the expansion". `code/example.py` tests Example 5: Claims 1 and 2 for n ≤ 6, (a), (c) and (e) for n ≤ 4 on finite words, the radii for n ≤ 3, and the periods in Proposition 6(c) for J ≤ 3. `code/programme.py` builds the graph of Proposition 6 for seven short words u and checks for each an integer certificate that (ii) fails at a given J. All seven words occur in K, so this says nothing new. No proof uses a test. No H is known, so none can be tested.

## 6. Credits

- *Equal masses and clopen sets.* That comparisons of masses under all invariant probabilities of a minimal Cantor system are realised by clopen sets is due to Glasner and Weiss [GW, Lemma 2.5], quoted here from [Me, §1 and Theorem 2.3]. It applies to A: a minimal subshift without periodic points is a Cantor space, and S is a minimal homeomorphism of it. (b) follows from (a) by such arguments; the proof is included because it is short. The group V of the common integrals is the image subgroup of [CDP]; by [CDP, Lemma 12 and Remark 13], which uses [GW, Lemma 2.4], each t ∈ V with 0 < t < 1 is the mass of one clopen set under every law. For its relation to eigenvalues see [CDP, Theorem 1] and [GHH].
- *Integer matrices.* That the lengths of expansions along a cycle give an algebraic integer, against the mean 3/2, is [DZ, Proposition 9.2]. Theorems 1 and 2 use lengths of expansions in the same spirit for chains that do not return.
- *Selectors* are from [DZ, Lemma 9.4].
- *Long memory.* That the radius needed to read the letters must be large, by comparison with the lengths of descendants, is also the idea of [DZ, Theorem 29(d) and Remark 11.3(a)]. There one D-minimal set whose step has no continuous selector is treated, under equal growth rates, and the conclusion is an infinite moment under a law that is fixed by the derivative. Theorem 2 concerns chains of minimal subsystems, where each radius is finite, its conclusion is a worst case, and the contradiction comes from the denominators in (2.2).
- *The two ways* are [FS, Proposition 6(d)], and the stays in the proof of Proposition 4 are those of [FS, Lemma 1.1], here without assuming that 𝓜 is finite.
- *Example 5.* The integrals for the Thue–Morse shift are known [BC, (2.3)]. We did not find the iterated expansions in the literature; the search was short.
- *Proposition 6.* That D_* is continuous and affine on laws with one common mean letter is [CO, Lemma 4.1(a)]; that averages then give a fixed law is also used there. Proposition 6(a) restricts [DZ, Theorem 27] to laws of mean 3/2. Reading several rows at once along a finite graph is the method of Chvátal [Ch]. The graph for the words that omit u, pulled back through expansions, is that of [DZ, §§6, 7.1 and Appendix B]; only the balance conditions are added here.
- *New, to our knowledge:* Theorems 1 and 2, Corollary 3, Proposition 4, the chains of Example 5, and Proposition 6(b), (c). The search was short: our notes and a few web searches, some of them by the blind reader of version 1 and by the referees.

## References

Our notes (Johnny Paglino, this collection):
- [CO] *The complexity exponent of the Kolakoski sequence as an entropy*, [results/structure/colour-entropy](../colour-entropy/NOTE.md). Lemma 4.1(a), for the credit in §6 only.
- [DZ] *A zero-one law for opposite-parity repeats, and Dekking's conjecture*, [results/structure/dekking-zero-one](../dekking-zero-one/NOTE.md). §§0.1, 0.2, 6, 7.1, 9.0, Corollary 1.1, Lemmas 9.3(a), 9.4, Propositions 9.2, 9.3, Theorems 27, 29(d), Remark 11.3(a), Appendix B.
- [FS] *What follows if the Kolakoski sequence has finitely many minimal subsystems*, [results/structure/finitely-many-subsystems](../finitely-many-subsystems/NOTE.md), version 2. §1, Lemmas 1.1, 2.2, Proposition 6, Theorem 8.
- [LL] *Limit laws of the Kolakoski sequence and its minimal subsystems*, [results/structure/limit-laws](../limit-laws/NOTE.md), version 2. §1, Theorem 7, Corollary 8. Not used in a proof.
- [OM] *If the Kolakoski sequence misses a phase type, every ergodic law or its derivative has a parity marker*, [results/structure/omission-markers](../omission-markers/NOTE.md). Lemmas 0.2, 3.1(a), Theorem C(c).

Literature:
- [BC] M. Baake, M. Coons, *Correlations of the Thue–Morse sequence*, arXiv:2209.07102. (§2 of the arXiv version.)
- [CDP] M. I. Cortez, F. Durand, S. Petite, *Eigenvalues and strong orbit equivalence*, arXiv:1408.2112. (Numbering of the arXiv version.)
- [Ch] V. Chvátal, *Notes on the Kolakoski sequence*, DIMACS Technical Report 93-84, 1993.
- [Du] F. Durand, *Linearly recurrent subshifts have a finite number of non-periodic subshift factors*, Ergodic Theory Dynam. Systems 20 (2000), 1061–1078; arXiv:0807.4430. (Theorem 15, numbering of the arXiv version.)
- [FW] N. J. Fine, H. S. Wilf, *Uniqueness theorems for periodic functions*, Proc. Amer. Math. Soc. 16 (1965), 109–114. (Not opened.)
- [GHH] T. Giordano, D. Handelman, M. Hosseini, *Orbit equivalence of Cantor minimal systems and their continuous spectra*, arXiv:1606.03824. (For the background only.)
- [GW] E. Glasner, B. Weiss, *Weak orbit equivalence of Cantor minimal systems*, Internat. J. Math. 6 (1995), 559–579. (Not opened; Lemma 2.5 as quoted in [Me].)
- [Me] J. Melleray, *Dynamical simplices and Borel complexity of orbit equivalence*, arXiv:1810.08374.
