# Limit laws of the Kolakoski sequence and its minimal subsystems

**Author:** Johnny Paglino

**Abstract.** Let K = 1221121221221… be the Kolakoski sequence and X_K its two-sided hull. Choose a cut of K at random, uniformly in a long prefix, or first a level of the self-reading of K and then a cut in this level. The limits of the laws seen from the chosen cut are the *limit laws* of K. How much mass can such a law give to one minimal subsystem A of X_K, and what follows if it has only finitely many ergodic components? In 1–3, 5 and 6 no assumption is made on the number of minimal subsystems.

1. *Shares.* If A does not return to itself under taking run lengths, then A has mass at most 5/14 in the prefix limits and at most 1/27 in the averages over levels. With a computer-assisted input the bounds are 0.33337 and 1/20000.
2. *Finitely many components.* If a limit law of K has finitely many ergodic components, then one of them is Dekking's measure and K contains every smooth word, or the components run, under taking run lengths, into cycles of laws of which at least every second one has the eigenvalue −1. For averages over levels, every minimal subsystem to which such a law gives positive mass returns to itself.
3. *Laws on a cycle.* Suppose that taking run lengths permutes minimal subsystems in a cycle, and that one of them is invariant under exchange of the letters. Then each member of the cycle has exactly one ergodic invariant law, or each has infinitely many. No such cycle is known.
4. *A density with a rate.* If X_K has finitely many minimal subsystems, the letter 2 has the density 1/2 with the error O(M^{0.9999}) (computer-assisted; O(M^{0.906}) by hand), and the members of one cycle have only finitely many ergodic invariant laws, then K contains every smooth word.
5. *Products of mean letters.* Let the letter 2 have a frequency φ in K. If a limit law of K has finitely many ergodic components, the mean letters along each cycle of p components have the product (1+φ)^p. For φ = 1/2 every minimal subsystem with positive mass then leads, under taking run lengths, to X itself or to a cycle whose members have infinitely many ergodic laws each.
6. *Reflected components.* Suppose that K omits a smooth word. Draw two independent components of an average over levels. The second is the image of the first under exchange of the letters with at most 0.70 times the probability that it equals the first.

**It is not known whether K omits a smooth word, whether K has a limit law with finitely many ergodic components, whether X_K has finitely many minimal subsystems, or whether 2 has a density or a uniform frequency in K. In 2 the second case is not excluded.** Most of the results are necessary conditions on objects that may not exist. Nothing unconditional follows for Dekking's conjecture (K contains every smooth word) or for the density of 2s.

**Status.** Every result is proved here from the inputs in §1.3. Computer-assisted are the values 0.33337 and 1/20000 in Theorem 1 and 0.5003 in Theorem 10, through [BD, Lemma 3], the exponent 0.9997 in Corollary 5, through [FS, Theorem 2], and the exponent 0.9999 in Proposition 6, through [CE, Theorem 6(b)]. *Version 1.* The writer of this note rebuilt all proofs step by step from earlier write-ups. A blind reader then read the whole of version 1 line by line, rebuilt all proofs, opened the cited results at their sources, and tested the finite formulas with a separate program. No gap was found, and the repairs asked for are applied. The present proof of Theorem 1(c), the remark on a uniform frequency, and Proposition 6(b) with a condition on one member only were read by this reader only. The last statement of Proposition 6(b), its converse, and the comparison after Corollary 5 were supplied by this reader and checked by the writer. *New in version 2* are the letter band (1.4) with the constants by hand, and §§5 and 6. They come from another write-up. One referee rebuilt the proofs of each part. The referees supplied the use of (1.4) in Theorem 1, the bounded periods in Theorem 7(b), Theorem 7(c), and the extreme case after Theorem 10. The writer of this note rebuilt all proofs step by step, and added Corollary 8 and the use of (1.4) in Corollary 5 and Proposition 6. A blind reader then read all new and changed text of version 2, rebuilt its proofs line by line, and tested the constants, (1.4) and Theorem 10 with a separate program. No gap was found, and the repairs asked for are applied. Corollary 8 and the exponents 0.832 and 0.906 had this reader only; the bound e/(1 + u²) in §6 is this reader's.

**Disclosure.** Developed with the assistance of AI research tools, directed by the author. For the checking of the proofs see the status above.

---

## 1. Setting

### 1.1 Words, hulls, derivatives

Words, smooth words, cuts, minimal subsystems, cycles, and free and locked steps are as in our note [FS, §1]. We repeat what is needed.

- K = K₁K₂… starts with 1, and its j-th run has length K_j. Cut i ≥ 0 is the place before K_{i+1}, and P(i) = K₁ + … + K_i. X_K is the set of two-sided sequences all of whose factors occur in K, and X ⊃ X_K the set of those all of whose factors are smooth. S is the shift, C exchanges the letters 1 and 2. No point of X contains 111 or 222.
- For x ∈ X with x₋₁ ≠ x₀ (a *run start*) let Dx be the sequence of its run lengths, where the run at place 0 gets the number 0. For a minimal subsystem A put DA = {Dx : x ∈ A a run start}. It is again a minimal subsystem. A is *periodic under D* if DᵖA = A for some p ≥ 1.
- E_c(y) is the sequence with run lengths y_k, k ∈ ℤ, whose run number 0 starts at place 0 and has the letter c. So D(E_c(y)) = y, and E₁(y) = C(E₂(y)).
- A *cycle* consists of different minimal subsystems Y₀, …, Y_{p−1} of X with DY_{i+1} = Y_i, indices mod p. The step from Y_i to Y_{i+1} is *free* if CY_{i+1} = Y_{i+1}, and *locked* otherwise; f is the number of free steps. At a locked step each y ∈ Y_i has exactly one letter β(y) with E_{β(y)}(y) ∈ Y_{i+1}. It is a continuous function of y, and β(Sy) = 3 − β(y) [DZ, Lemma 9.4].

If A ≠ B are minimal subsystems of X_K with DA = DB, they are not both periodic under D: with a common period N, A = D^{N−1}(DA) = D^{N−1}(DB) = B.

### 1.2 Laws

A *law* is a shift-invariant probability on X. b(λ) is its mean letter. For a law λ let Λλ be the measure with

  Λλ(G) = λ{x : x₋₁ ≠ x₀, Dx ∈ G}, and D̂λ = Λλ/‖Λλ‖.

Λλ is shift invariant. **[Change of law]** λ is the law of a uniform site, D̂λ that of the derivative at a uniform run start. The run at a run start x has (Dx)₀ letters. So for a shift-invariant Borel set G, with D⁻¹G the set of points whose derivative, taken at the start of the run at place 0, lies in G,

  λ(D⁻¹G) = ∫_G y₀ dΛλ(y), and ‖Λλ‖ = 1/b(D̂λ).  (1.1)

If λ is a law on X_K, so is D̂λ [OM, Lemma 3.1(a)]. If a law λ on X is ergodic, so is D̂λ [IG, §1.1]; for X_K see also [OM, Lemma 3.1(c)].

**Limit laws of K.** Let U_M be the uniform law on the cuts 0 ≤ i < M of K, seen as a law on sequences with the origin at the cut. Put P⁰(2) = 2 and R_j = {i : P^j(2) ≤ i < P^{j+1}(2)}, the *row* j, with N_j elements. Let V_j be the uniform law on the cuts of row j. We study two kinds of weak limits:

- **(P)** *prefix limits*, limits of U_M along a sequence M → ∞;
- **(R)** *row averages*, limits of (1/H)·Σ_{j=h}^{h+H−1} V_j along sequences with H → ∞ and any h.

A word that is not a factor of a point of X_K occurs only finitely often in K. So these limits are laws on X_K. In (R) all rows get equal weight, so late cuts do not dominate as they do in (P).

**Derivatives of limit laws.** The run lengths of K, read from the run starts below a cut M, are K itself, read from the cuts below some M′ ≤ M. The run lengths of row j + 1 are row j. For a fixed window the errors at the ends are bounded numbers of cuts. Hence, for limits,

  (P): Λλ ≤ λ;  (R): λ/b₊ ≤ Λλ ≤ λ/b₋, if b₋ ≤ liminf N_{j+1}/N_j and limsup N_{j+1}/N_j ≤ b₊.  (1.2)

The first one is [BT, Lemma 1(b)]. In the second one, moving the window of rows by one row changes the average by at most 2/H, and finitely many early rows do not matter. If the letter 2 has a frequency φ in K, that is #{i ≤ M : K_i = 2} = φM + o(M), then N_{j+1}/N_j → 1 + φ, and Λλ = λ/(1 + φ) in case (R).

**Letter sums.** We fix numbers 1 < b₋ ≤ b₊ such that every factor v of K has a letter sum between b₋|v| − O(1) and b₊|v| + O(1). By hand one can take

  b₋ = 13/9 and b₊ = 14/9.  (1.4)

*Proof.* Take six consecutive complete runs, with lengths r₁, …, r₆. This is a factor of K or of a point of X, so it contains no 111 and no 222. Suppose r₁ = r₃ = r₅. Then r₂ and r₄ differ from this number, so r₁…r₅ alternates. Its three inner runs have length 1, so 111 occurs in the next derivative, which is impossible. So r₁ + r₃ + r₅ is 4 or 5, and in the same way r₂ + r₄ + r₆. Hence each letter has a share between 4/9 and 5/9 in these six runs, and in v up to O(1) letters. ∎ By [BD, Lemma 3], computer-assisted, one can take 1.5 ± 0.000075. The letter sum of row j is N_{j+1}, so these numbers can be used in (1.2). Every law on X_K has a mean letter in [b₋, b₊]. If G is a shift-invariant Borel set, (1.1) for the law λ conditioned on G gives

  λ(G)/b₊ ≤ λ(G ∩ {x₋₁ ≠ x₀}) ≤ λ(G)/b₋.  (1.3)

### 1.3 Inputs

- **(A1)** [FS, Lemma 2.1(a)]: if all steps of a cycle are free, the cycle is {X}. In particular a minimal A with DA = A = CA is X.
- **(A2)** *Fair lifts.* For a law μ on X the *fair lift* is this law: choose y with density y₀/b(μ) with respect to μ, choose c ∈ {1, 2} with probability 1/2 each, and move the origin of E_c(y) to a uniform place of its run number 0. For an ergodic law ξ on X [IG, Lemmas 2.1 and 2.2]: if D̂ξ does not have the eigenvalue −1, then ξ is the fair lift of D̂ξ, it is the only ergodic law with this derivative, and C_*ξ = ξ. If D̂ξ has the eigenvalue −1, then C_*ξ ≠ ξ, and ξ and C_*ξ are the only ergodic laws with this derivative. "Eigenvalue −1" means a measurable g ≠ 0 with g∘S = −g; on an ergodic law |g| is constant.
- **(A3)** [IG, Lemma 2.3]: if D̂ξ and D̂²ξ do not have the eigenvalue −1, then ξ does not have it either.
- **(A4)** *Dekking's measure* ν on X. It is invariant under S and C, and it is its own fair lift [SH, §0 and Proposition 3.1(2)]. By [DZ, Corollary 0.4(b)] each smooth word is, for all large h, a factor of an h-fold expansion of a letter 2.
- **(A5)** *Window matrices* [DZ, §9.8], recalled in §4.2.
- **(A6)** [DZ, Theorem 11(a), (c)], for Proposition 2 only: see there.
- **(A7)** [FS, §§1.4, 3.2, Lemmas 1.1, 2.2, Proposition 1], for §§4.3 and 4.4; [FS, Theorem 8] for the remark on a uniform frequency in §2.1, and [FS, Lemma 2.1(b)] for §5.3 only.
- **(A8)** For §§4.4 and 5 only. The members of a cycle other than {X} are linearly recurrent if and only if f = 0 [DZ, Proposition 9.3]. Linearly recurrent subshifts are uniquely ergodic [Du, Theorem 15]. If e − s is large enough, P^k(e) − P^k(s) ≥ c·1.499975^k with c > 0 for all k [CE, proof of Theorem 6(b)] (computer-assisted), and ≥ c·(13/9)^k without a computation, by (1.4).
- **(A9)** [BH, Proposition 4], for Corollary 8 only. For Theorem 10 only: if K omits a smooth word, then for each ergodic law ξ on X_K, ξ or D̂ξ has the eigenvalue −1 [OM, Theorem C(b)].

## 2. Upper bounds for the share of one minimal subsystem

### 2.1 Statements

**Theorem 1.** *Let A be a minimal subsystem of X_K with DᵈA ≠ A for every d ≥ 1. (Some DᵃA may be periodic under D.)*
- (a) *Every prefix limit λ of K has λ(A) ≤ 1 − 1/b₊. This is 5/14 by hand, and less than 0.33337 with the computation.*
- (b) *Every row average λ of K has λ(A) ≤ (b₊ − b₋)/(b₊ + b₋). This is 1/27 by hand, and 1/20000 with the computation.*
- (c) *If the letter 2 has a frequency φ in K, then λ(A) ≤ φ/(1 + φ) in (a). For φ = 1/2 this is 1/3, without a computation.*

*If instead A has the least period p ≥ 2 under D, then every prefix limit has λ(A) ≤ (1 − 1/b₊)/(1 − b₊^{−p}), so at most 14/23.*

For DA = A the method gives nothing.

*Uniform frequency.* Suppose that the letter 2 has a uniform frequency φ in the factors of K, as in [FS, Theorem 8]. Then b₋ and b₊ can be chosen as close to 1 + φ as we like, and (b) gives λ(A) = 0. If φ ≠ 1/2, every minimal subsystem of X_K is periodic under D [FS, proof of Theorem 8(a)], and this says nothing. If φ = 1/2, no minimal subsystem of X_K other than X is periodic under D [FS, Theorem 8(b)]. So then every row average gives mass 0 to every minimal A ≠ X. It is not known whether 2 has a uniform frequency.

**Proposition 2 (lengths of expansions).** *Let ℓ₋(n) and ℓ₊(n) be the least and the largest length of an n-fold expansion of a letter 2, over all choices of the first letters. If Σ ℓ₋(n)/ℓ₊(n) = ∞, then every row average of K gives mass 0 to every minimal subsystem A ≠ X of X_K.*

The hypothesis is open. It is condition (Σ) of [DZ, §10.1], and it holds if ℓ₊(n)/ℓ₋(n) is bounded.

*What the bounds mean.* The laws are: a uniform cut of a long prefix in (a) and (c), and a uniform row and then a uniform cut of it in (b) and Proposition 2. The numbers b₋, b₊, ℓ₋ and ℓ₊ are worst cases. If K is generic for an ergodic law with full support on X_K, every minimal A ≠ X_K has mass 0. So Theorem 1 limits how K can fail to be generic.

### 2.2 Proof of Theorem 1

Let U be the union of the DⁱA, i ≥ 1, and let W be the set of points of X_K one of whose derivatives of order i ≥ 1 lies in A, where before each step the origin is moved to the start of its run. These are shift-invariant Borel sets. *A, U and W are pairwise disjoint:* a common point gives a common point of A and DᵈA for some d ≥ 1. Then DᵈA = A, since both are minimal.

The derivative of a run start in A ∪ U lies in U. A point lies in W if and only if its derivative, at the start of its run, lies in A ∪ W. Hence, by (1.3),

  Λλ(U) ≥ (λ(A) + λ(U))/b₊, and λ(W) ≥ b₋·λ(W ∩ {x₋₁ ≠ x₀}) = b₋·Λλ(A ∪ W).  (2.1)

*(a)* By (1.2) λ(U) ≥ Λλ(U) ≥ (λ(A) + λ(U))/b₊. So λ(U) ≥ λ(A)/(b₊ − 1). As λ(A) + λ(U) ≤ 1, λ(A) ≤ 1 − 1/b₊.

*(b)* Put q = b₋/b₊. We may suppose q < 1. By (1.2) and (2.1), λ(U)/b₋ ≥ (λ(A) + λ(U))/b₊ and λ(W) ≥ q·(λ(A) + λ(W)). So λ(U) and λ(W) are both at least λ(A)·q/(1 − q). The three masses add up to at most 1. Hence λ(A) ≤ (1 − q)/(1 + q).

*(c)* Put b = 1 + φ, so P(M)/M → b. For a prefix of length M let M₁ be the number of runs that meet it, M₂ the number of runs that meet the prefix of length M₁, and so on; M/M₁ → b. Take a subsequence along which the uniform laws on the cuts in [M₁, M), in [M₂, M₁), … converge, to ρ₀, ρ₁, …. Then

  λ = (1 − 1/b)·Σ_{n≥0} b^{−n}ρ_n, and Λρ_n = ρ_{n+1}/b.

Let A_n be the set of points whose derivative of order n lies in A, with moves to run starts as above; A₀ = A. The sets A_n are pairwise disjoint, as above. The measure Λⁿρ₀ = b^{−n}ρ_n counts the starts of n-fold expansions of letters by their letters. Each such expansion has at least one letter. So ρ₀(A_n) ≥ b^{−n}ρ_n(A), and Σ b^{−n}ρ_n(A) ≤ Σ ρ₀(A_n) ≤ 1. Hence λ(A) ≤ 1 − 1/b = φ/(1 + φ).

*Least period p ≥ 2.* The sets A, DA, …, D^{p−1}A are different, hence disjoint. By (1.2) and (1.3) λ(D^{i+1}A) ≥ Λλ(D^{i+1}A) ≥ λ(DⁱA)/b₊. So λ(A)·(1 + b₊^{−1} + … + b₊^{−(p−1)}) ≤ 1. With b₊ = 14/9 and p = 2 this is 14/23, and the bound decreases in p. ∎

### 2.3 Proof of Proposition 2

*A not periodic.* Let A_n be as in the last proof. A letter 1 never has a longer expansion than a letter 2 with the same first letters. So row j + n is at most ℓ₊(n) times as long as row j, and as for (1.2) Λⁿλ ≥ λ/ℓ₊(n). As 111 does not occur, the points of A with the letter 2 at place 0 have λ-mass at least λ(A)/3. Under Λⁿλ, which counts starts of n-fold expansions, each such letter 2 stands for at least ℓ₋(n) places, all in A_n. So λ(A_n) ≥ ℓ₋(n)·λ(A)/(3ℓ₊(n)). The A_n are disjoint. So λ(A)·(1 + (1/3)·Σ_{n≥1} ℓ₋(n)/ℓ₊(n)) ≤ 1, and λ(A) = 0.

*A periodic, A ≠ X.* If X has such a minimal subsystem, the numbers λ₋ = lim ℓ₋(n)^{1/n} and λ₊ = lim ℓ₊(n)^{1/n} are different [DZ, Theorem 11(c)], and ℓ₋(n)/ℓ₊(n) ≤ 3(λ₋/λ₊)ⁿ [DZ, Theorem 11(a)]. So the sum converges, against the hypothesis. ∎

## 3. Limit laws with finitely many ergodic components

### 3.1 Statement

**Theorem 3.** *Let λ be a limit law of K as in (P) or (R). Suppose that λ has finitely many ergodic components, and let F be the set of these.*
- (a) *D̂ maps F into F. In case (R) it permutes F.*
- (b) *Either Dekking's measure ν is in F; then ν is ergodic and K contains every smooth word. Or every law in F reaches, under D̂, a cycle in F in which no two consecutive laws are without the eigenvalue −1. So at least half of the laws of this cycle have the eigenvalue −1.*
- (c) *Let λ(A) > 0 for a minimal subsystem A of X_K. In case (R) A is periodic under D. In case (P) some D^qA with q < |F| is periodic under D.*
- (d) *In case (R), let the letter 2 have a frequency φ in K such that 1 + φ is not an algebraic integer, for instance φ = 1/2. Then in (c) A = X, or the cycle of A has both free and locked steps.*

*If λ is ergodic, then D̂λ = λ, and either λ = ν, or λ has the eigenvalue −1 and C_*λ ≠ λ. If moreover λ(A) > 0 for a minimal subsystem A of X_K, then DA = A, and either A = X, or CA ≠ A and b(λ) is irrational. In particular an ergodic limit law that gives the letter 2 the mass 1/2 has λ(A) = 0 for every minimal A ≠ X.*

**Scope.** It is not known whether K has a limit law with finitely many ergodic components. If all words have frequencies in K, then (P) and (R) give one and the same law; it need not be ergodic. In (b) the first case contains Dekking's conjecture, so the theorem gives no easier target. All laws in Theorem 3 are laws of a uniform site; that a fair letter occurs in (b) is a conclusion from (A2), not an assumption on K.

### 3.2 A lemma on locked cycles

**Lemma 3.1.** *Let the letter 2 have a frequency φ in K such that 1 + φ is not an algebraic integer, let Y₀, …, Y_{p−1} be a cycle of minimal subsystems of X_K without free step, and let λ be a row average of K with λ(Y_i) > 0 for some i. Then λ(CY_l) > 0 for some l, and CY_l is not periodic under D.*

*Proof.* Put b = 1 + φ, so Λλ = λ/b. Let m_i be the mean letter of λ conditioned on Y_i, if λ(Y_i) > 0. A point has its derivative in Y_i if and only if it lies in Y_{i+1} or in CY_{i+1}, and these two are disjoint. So (1.1) gives

  λ(Y_i)·m_i = b·(λ(Y_{i+1}) + λ(CY_{i+1})).  (3.1)

If λ(Y_{i+1}) > 0, then λ(Y_i) > 0. Going around the cycle, all λ(Y_i) are positive. Suppose that all λ(CY_i) are 0. The product of (3.1) over the cycle gives ∏m_i = b^p. Let ζ_i be the law λ conditioned on Y_i. Then D̂ζ_{i+1} = ζ_i, and at a locked step the letter c with E_c(y) ∈ Y_{i+1} is the function β(y). So ζ_{i+1} is the image of ζ_i under the lift of (4.1) below. The vector of the masses that ζ₀ gives to the windows of a large radius is then an eigenvector of a product of nonnegative integer matrices, with the eigenvalue ∏m_i = b^p, by (4.1) with g_i = 1. So b^p, and hence b, is an algebraic integer, a contradiction. Finally CY_l and Y_l are different and have the same image under D, and Y_l is periodic. So CY_l is not periodic (§1.1). ∎

### 3.3 Proof of Theorem 3

Let λ = Σ p_iξ_i with F = {ξ_i} and p_i > 0.

*(a)* Λλ is a combination of the ergodic laws D̂ξ_i with positive weights. By (1.2) Λλ ≤ λ or Λλ ≤ λ/b₋. So each D̂ξ_i is absolutely continuous with respect to λ. An ergodic law with this property is one of the ξ_l, since different ergodic laws are singular. In case (R) also λ ≤ b₊Λλ. So each ξ_l is one of the D̂ξ_i. Then D̂ maps the finite set F onto itself, and it is a permutation.

*(b)* F is finite, so each ξ ∈ F reaches a cycle of D̂. Suppose that such a cycle has two consecutive laws without the eigenvalue −1. By (A3), used around the cycle, no law of it has this eigenvalue. (For a cycle of length 1 this is the case of one law without it.) By (A2) each law of the cycle is the fair lift of its derivative. So for every h each law η of the cycle is an h-fold fair lift, η_h = D̂ʰη, and all laws in between are invariant under C and have the mean letter 3/2.

*η is determined.* Call a site of an η-typical x an h-start if an h-fold expansion of a letter of the h-th derivative starts there. By (1.1) the h-starts have density (2/3)ʰ. By the definition of the fair lift, given that the origin is an h-start, the letter that is expanded has the law of a letter under η_h, which is fair, and the h first letters used are independent fair letters, independent of the h-th derivative. So each of the 2^{h+1} expansions of a letter has probability 2^{−h−1} at an h-start. Places of a word w that cross the end of an expansion have density at most |w|·(2/3)ʰ. Hence

  η[w] = lim_{h→∞} (2/3)ʰ·Σ 2^{−h−1}·#{places of w in T},  (3.2)

where T runs over the h-fold expansions of 1 and of 2. The right side does not depend on η. By (A4) ν is its own fair lift, so the same computation gives ν[w]. So η = ν, and the cycle is {ν}. By (A2) ν is then the only ergodic law with the derivative ν, so every law in F that reaches this cycle is ν.

So if ν ∉ F, no cycle in F has two consecutive laws without the eigenvalue −1. If ν ∈ F, then ν is ergodic. By (A4) every smooth word w has places in some h-fold expansion of 2 for a suitable h, so ν[w] > 0, since ν is the h-fold fair lift of itself. Then w has positive λ-mass, and it occurs in K.

*(c)* Some ξ ∈ F has ξ(A) = 1, and A is minimal, so A is the support of ξ. The support of D̂ξ is the set of the derivatives of the run starts in the support of ξ [OM, Lemma 3.1(c)], that is DA. So Dⁿ A is the support of D̂ⁿξ. Under D̂, ξ is periodic in case (R), and it reaches a cycle after fewer than |F| steps in case (P).

*(d)* By (c) A is periodic. Let A ≠ X. By (A1) its cycle has a locked step. If it had no free step, Lemma 3.1 would give a minimal CY_l with λ(CY_l) > 0 that is not periodic. As λ lives on X_K, CY_l is a minimal subsystem of X_K. This contradicts (c).

*λ ergodic.* Then F = {λ}, so D̂λ = λ. By (b) λ = ν, or λ has the eigenvalue −1; in the second case D̂λ = λ has it, and C_*λ ≠ λ by (A2). Let λ(A) > 0. Then A is the support of λ, and DA is the support of D̂λ = λ, so DA = A. If CA = A, then A = X by (A1). If CA ≠ A, the step from A to A is locked. As D̂λ = λ, λ is its own lift, and by (4.1) with p = 1 and g = 1 b(λ) is an eigenvalue of a nonnegative integer matrix. So it is an algebraic integer. It lies in [13/9, 14/9], so it is irrational. ∎

## 4. The laws on a cycle with a free step

### 4.1 Statement

Let Y₀, …, Y_{p−1} be a cycle of minimal subsystems of X. The next definition and (4.1) need no free step. For a law μ on Y_i its *lift* 𝓛_iμ is this law on Y_{i+1}: choose y ∈ Y_i with density y₀/b(μ) with respect to μ. Choose c with E_c(y) ∈ Y_{i+1}, with probability 1/2 each if both are allowed. Then move the origin to a uniform place in the run of E_c(y) that starts at 0. At a free step this is the fair lift.

**Theorem 4 (one law or infinitely many).** *Suppose that the cycle has a free step.*
- (a) *There is exactly one family of laws μ_i on Y_i such that μ_{i+1} = 𝓛_iμ_i for all i mod p.*
- (b) *If one member has only finitely many ergodic laws, then μ_i is the only law on Y_i, for every i. So either every member has exactly one law, or every member has infinitely many ergodic laws.*
- (c) *Every member has exactly one law if and only if no ergodic law on a member Y_i with CY_{i+1} = Y_{i+1} has the eigenvalue −1.*

No cycle with a free step is known, except that X itself would be one if it were minimal, which is a conjecture of Dekking. For the space X, without assuming that it is minimal, the corresponding statements are known: (b) is [SH, Theorem 3.5], (c) is [IG, Theorem 2.5(e)], and (a) follows from [SH, Proposition 3.1(2)]. The laws are laws of a uniform site. The fair choice is part of the definition of the lift, not an assumption on K.

**Corollary 5.** *Suppose that X_K has finitely many minimal subsystems, and that #{i ≤ M : K_i = 2} = φM + O(M^{0.9997}) for some φ. Suppose also that, if X_K has a cycle with a free step, then some member of some such cycle has only finitely many ergodic laws. Then K is morphic or contains every smooth word. (Computer-assisted, through [FS, Theorem 2]. With O(M^{0.832}) no computation is needed.)*

These are the hypotheses (i) and (ii) of [FS, Theorem 2]. The hypothesis that every word has a frequency is replaced by one on a single minimal subsystem. This is not a weaker condition. If K is not morphic, then by the corollary X_K = X is minimal, by Theorem 4 X has only one law, and so every word has a frequency in K. The gain is that the condition concerns one member of one cycle. We do not know whether the frequencies of all words imply it. Neither is known to hold. The proof uses less: in one such cycle the letter 2 has a uniform frequency in every member.

### 4.2 Proof of Theorem 4

*Windows.* β is continuous at each locked step. So there is an r such that at every locked step the allowed c depends only on y₋ᵣ…yᵣ. For a word w of length 2r + 1 in L(Y_i) and an allowed c, the expansion of w in which the middle letter gives a run of the letter c shows the window of radius r around each letter of this run, since r letters expand to at least r letters. Let T_i[w, w′] be the number of pairs (c, letter of the run) with window w′. Let v(μ) be the vector of the masses of these windows. Then [DZ, §9.8]

  v(𝓛_iμ) = v(μ)T_i/(g_i·b(μ)), with g_i = 2 at a free step and g_i = 1 at a locked one.  (4.1)

This holds for cycles without free step too. Put T = T₀⋯T_{p−1}. As the allowed letters alternate along y, one choice of c at one place fixes the expansion of all of y. So T^k[w, w′] counts the allowed histories of kp steps together with a descendant of the middle letter of w that has the window w′.

*Some power of T is positive.* Follow a descendant of the middle letter to the next free step and choose there c = 2. This gives a letter 2 after at most p steps. The descendants of a letter 2 form words whose length tends to infinity, uniformly in the history, since 111 does not occur. After kp steps in all, such a word lies in L(Y₀). By minimality it contains every window w′ of Y₀ if k is large. The same k serves for all w.

*(a)* So v·Tⁿ divided by its sum of coordinates converges, uniformly over all probability vectors v, to one vector (Perron and Frobenius). This holds for every large r. So the n-fold lift around the cycle converges to one law μ₀ on Y₀, uniformly in the starting law for each window. The lift is continuous, so μ₀ is fixed, and it is the only fixed law. Its lifts are the other μ_i.

*(b), (c)* The pairs (y, c) with E_c(y) ∈ Y_{i+1}, with the map (y, c) ↦ (Sy, 3−c), describe the passage to the next run start in Y_{i+1}. So a law ξ on Y_{i+1} with D̂ξ = ζ is given by the law of c given y, where y has the law ζ, and this law must be compatible with the map. D̂ maps the ergodic laws on Y_{i+1} to ergodic laws on Y_i. It is onto: D̂(𝓛_iζ) = ζ, and as ζ is ergodic, almost all ergodic components of 𝓛_iζ have the derivative ζ.

Let ζ be ergodic on Y_i. At a locked step c is a function of y, so 𝓛_iζ is the only law ξ with D̂ξ = ζ. At a free step let u(y) be the probability of c = 2 given y. Then u(Sy) = 1 − u(y), so |2u − 1| is constant. If ζ does not have the eigenvalue −1, then u = 1/2, and 𝓛_iζ is again the only one. If it has it, there is a measurable γ with values 1, 2 and γ(Sy) = 3 − γ(y), and γ and 3 − γ are the only such functions. The set {c = γ(y)} is invariant, so an ergodic ξ gives it the mass 0 or 1. So there are exactly two ergodic laws ξ with D̂ξ = ζ, given by c = γ(y) and by c = 3 − γ(y).

So the number of ergodic laws does not decrease from Y_i to Y_{i+1}, and it at most doubles. If it is finite for one i, it is finite for all, and after one turn it returns to itself. So all these numbers are equal, and D̂ is a bijection of the ergodic laws at each step. Hence no ergodic law on Y_i has the eigenvalue −1 if the step from Y_i to Y_{i+1} is free. Now assume only this last statement. Then each ergodic law ξ on Y₀ is, for every n, the n-fold lift around the cycle of the law D̂^{np}ξ. By the uniform convergence in (a), ξ = μ₀. The same holds on each member. Conversely, if each member has one law, no ergodic law has two lifts. ∎

### 4.3 Proof of Corollary 5

Suppose that K is not morphic and omits a smooth word. By [FS, Proposition 1(b)] X_K has a cycle with a free step, and all such cycles are mixed, that is, f < p. Take the cycle of the hypothesis. By Theorem 4 each member Y_i has one law μ_i. So the mean letter of long words of L(Y_i) tends to b_i = b(μ_i), uniformly. **[Change of law:** from a uniform site under μ_i to counting in single words of K that lie in L(Y_i), by unique ergodicity.**]**

Let s₀ and L be as in [FS, §1.4]. Take a cut s ≥ s₀ and a word K(s, e] = K_{s+1}…K_e in L(Y₀) of length at least L, and put x_k = P^k(e) − P^k(s) and y_k = P^k(e). By [FS, Lemma 1.1] the k-th image K(P^k(s), P^k(e)] lies in L(Y_{k mod p}). Its letter sum is x_{k+1}, so x_{k+1}/x_k − b_{k mod p} → 0. By the bound on the number of 2s and [FS, §3.2], x_k ≥ c·y_k with c > 0, and x_{k+1}/x_k → 1 + φ. (By hand [FS] uses the band 4/3, 5/3. The same argument with (1.4) works for every exponent below log(13/9)/log(14/9) = 0.8322….) Hence all b_i = 1 + φ. The lift at a free step is invariant under C, so its mean letter is 3/2. So all b_i = 3/2. By (4.1) v(μ₀)T = 2^f·∏b_i·v(μ₀). So 2^f(3/2)^p = 3^p/2^{p−f} is an eigenvalue of an integer matrix, hence an algebraic integer. As it is rational and f < p, it is not an integer, a contradiction. ∎

### 4.4 Density 1/2 with a rate

**Proposition 6.** *Suppose that X_K has finitely many minimal subsystems and that #{i ≤ M : K_i = 2} = M/2 + O(M^{0.9999}). (Computer-assisted, through [CE, Theorem 6(b)]. With O(M^{0.906}) no computation is needed.)*
- (a) *K is not morphic, and every cycle of minimal subsystems of X_K has a free step. So X_K = X is minimal, or X_K has at least three minimal subsystems, every cycle has p ≥ 3 and 1 ≤ f < p/2, and no minimal subsystem is linearly recurrent.*
- (b) *If some member of some cycle has only finitely many ergodic laws, then X_K = X, X is minimal, and ν is the only law on X.*

Conversely, if X_K = X and ν is the only law on X, then X is minimal, since ν gives positive mass to every smooth word, and the hypothesis of (b) holds for the cycle {X}.

Both hypotheses of the proposition are open. They are counted in prefixes of K. **[Change of law]** In the proof we pass to the only law of a member. Its frequencies hold uniformly in all long words of the member, so also in those that K contains.

*Proof.* *One law on each member.* Let Y₀, …, Y_{p−1} be a cycle in X_K whose members have one law each, with mean letters b_i. Let s ≥ s₀ and K(s, e] ∈ L(Y₀) be long, with x_k and y_k as in §4.3. The k-th image lies in L(Y_{k mod p}), so it has (b_{k mod p} − 1 + o(1))·x_k letters 2. By the rate this number is x_k/2 + O(y_k^θ) with θ = 0.9999. Hence |b_{k mod p} − 3/2 + o(1)|·x_k = O(y_k^θ). By the density 1/2, y_k = (3/2)^{k+o(k)}. By (A8) x_k ≥ c·1.499975^k, and log 1.499975/log(3/2) > 0.99995 > θ. (By hand log(13/9)/log(3/2) > 0.9069.) So all b_i are 3/2. By (4.1) 2^f(3/2)^p is an algebraic integer, as in §4.3. So f = p, and the cycle is {X} by (A1). Hence X = Y₀ ⊂ X_K.

*(a)* Suppose that a cycle has no free step. It is not {X}, since CX = X. By (A8) its members are linearly recurrent and have one law each. By the first part the cycle is {X}, a contradiction. So every cycle has a free step, and K is not morphic, by the proof of [FS, Proposition 1(b)]. If X_K = X, then X is minimal by [FS, Proposition 1(a)]. If X_K ≠ X, [FS, Lemma 2.2] gives p ≥ 3 and f < p/2 for every cycle, and by (A8) no member is linearly recurrent.

*(b)* By (a) the cycle has a free step. By Theorem 4 each of its members has one law. By the first part the cycle is {X} and X_K = X. So X is minimal and has one law, and this is ν. ∎

## 5. Products of mean letters

### 5.1 Statement

In this section the letter 2 has a frequency φ in K, that is #{i ≤ M : K_i = 2} = φM + o(M), and b = 1 + φ. This is not known. If all laws on X_K have the same mean letter, as for a uniform frequency, the statements on products are empty.

Write λ = ∫ξ dα(ξ) with a probability α on the ergodic laws on X_K, the *component law* of λ. An ergodic law ξ has *period p* if p ≥ 1 is the least number with D̂ᵖξ = ξ.

**Theorem 7.** *(a) Let λ be a limit law as in (P) or (R) with finitely many ergodic components, and let ξ₀, …, ξ_{p−1} be a cycle of D̂ among them. Then ∏b(ξ_i) = bᵖ.*

*(b) Let λ be a prefix limit. Almost every component ξ of λ that has a period p satisfies ∏_{i<p} b(D̂ⁱξ) ≥ bᵖ. If almost all components have periods, and these are bounded, then equality holds for almost all of them.*

*(c) Let φ = 1/2, let λ be as in (a), and let λ(A) > 0 for a minimal subsystem A of X_K. Then A = X, or some D^kA lies on a cycle with both free and locked steps, each member of which has infinitely many ergodic laws.*

For averages over levels, (c) sharpens Theorem 3(d). In (b) there may be uncountably many components. We do not know whether equality holds without a bound on the periods.

**Corollary 8.** *Suppose that b is not an algebraic integer, for instance φ = 1/2. Let Y₀, …, Y_{p−1} be a cycle of minimal subsystems of X_K without free step, and let a prefix limit λ have λ(Y_i) > 0 for some i. Then λ has infinitely many ergodic components, the mean letters m_i of the only laws on the Y_i have ∏m_i > bᵖ, some CY_l lies in X_K, and X_K has infinitely many minimal subsystems.*

### 5.2 Proofs

*Weights.* Put T = D̂ on ergodic laws. By (1.1) Λξ = Tξ/b(Tξ). So Λλ = ∫ Tξ/b(Tξ) dα(ξ), also without a frequency.  (5.1)

*Prefix limits.* Let λ be a limit of U_M, and let M_n be the number of cuts i with Pⁿ(i) < M. Then M/M_n → bⁿ, and the starts below M of n-fold expansions, read by their n-th derivatives, are the cuts below M_n. **[Change of law:** from a uniform cut below M to a uniform cut below M_n.**]** Up to a bounded number of cuts for each window this gives: λ⁽ⁿ⁾ = bⁿΛⁿλ is again a prefix limit, so it is a probability. By (5.1) its component law α_n satisfies

  α_n(G) = ∫_{T⁻ⁿG} ∏_{i=1}^{n} b/b(Tⁱξ) dα(ξ).  (5.2)

*(b)* Let G be a set of ergodic laws of period p, and put r(ξ) = bᵖ/∏_{i<p} b(Tⁱξ). As G ⊂ T^{−np}G, (5.2) gives 1 ≥ α_{np}(G) ≥ ∫_G r(ξ)ⁿ dα for all n. So r ≤ 1 almost surely on the laws of period p. Now let almost all components have periods, all at most N, and put l = N!. Then T^l ξ = ξ almost surely, and (5.2) with n = l gives ∫ r(ξ)^{l/p(ξ)} dα = 1, where p(ξ) is the period. The integrand is at most 1, so r = 1 almost surely.

*(a)* In case (P) the components of λ⁽ⁿ⁾ are the laws Tⁿξ. For n large all of them lie on cycles, and each cycle in F still has positive mass. So (b), applied to λ⁽ⁿ⁾, gives (a). In case (R) Λλ = λ/b by §1.2, and T permutes F by Theorem 3(a). Comparing the weights of Tξ in (5.1) and in λ/b, α{Tξ} = α{ξ}·b/b(Tξ). The product over the cycle gives (a).

*(c)* Some ξ ∈ F has ξ(A) = 1. For n large η = Tⁿξ lies on a cycle of T in F. Its support is DⁿA, as in the proof of Theorem 3(c). So Y₀ = DⁿA lies on a cycle Y₀, …, Y_{p−1} of minimal subsystems. If it is {X}, X is minimal and A = X. Suppose that it is not {X}, so f < p by (A1), and that one member has only finitely many ergodic laws. Then every member has exactly one law μ_i, by Theorem 4(b) if f ≥ 1, and by (A8) if f = 0. So the cycle of η consists of the μ_i, and (a) gives ∏b(μ_i) = (3/2)ᵖ. By (4.1), as in §4.3, 2^f(3/2)ᵖ = 3ᵖ/2^{p−f} is an algebraic integer, a contradiction. So each member has infinitely many ergodic laws, and f ≥ 1 by (A8). ∎

*Proof of Corollary 8.* By (A8) each Y_i has one law μ_i. So μ_i is a component of λ of positive mass, and it has the period p. By Theorem 7(b) ∏m_i ≥ bᵖ. By (4.1) with f = 0 ∏m_i is an algebraic integer, and bᵖ is not one. So ∏m_i > bᵖ. By Theorem 7(a) λ has infinitely many components. The rest is [BH, Proposition 4]. ∎

### 5.3 Compact families

Give the set of minimal subsystems the topology in which A_n → A if, for each length, L(A_n) and L(A) have the same words of this length for all large n.

**Proposition 9.** *Let 𝓝 be a nonempty compact set of minimal subsystems of X_K, with DA ∈ 𝓝 for A ∈ 𝓝, that contains every minimal Z ⊂ X_K with DZ ∈ 𝓝. Let E be the set of all laws that live on one member of 𝓝. Suppose that some prefix limit gives positive mass to the union U of the members of 𝓝. Then there are D̂-invariant probabilities ρ₋ and ρ₊ on E with*

  ∫ log b(μ) dρ₋(μ) ≤ log b ≤ ∫ log b(μ) dρ₊(μ).  (5.3)

*If moreover 𝓝 is countable, no cycle in 𝓝 has a free step, and b is not an algebraic integer, then 𝓝 contains a cycle with ∏m_i < bᵖ and another one with ∏m_i > bᵖ, p the length of the cycle.*

So at density 1/2 a countable 𝓝 as above whose only cycle has no free step has mass 0 in every prefix limit. No such 𝓝 is known. ρ₋ and ρ₊ are laws on laws, not limit laws of K.

*Proof.* *Topology.* The set of the pairs (x, A) with x ∈ A ∈ 𝓝 is compact. So U is compact, and x ↦ A is continuous on U and shift invariant. In the same way E is compact, and μ ↦ its support is continuous from E to 𝓝. The set of run starts is clopen with mass at least 1/2 under every law on X. So T = D̂ is continuous, and it maps E into E.

*An ergodic law ξ on X_K is in E if and only if Tξ is.* Let Tξ(A) = 1 with A ∈ 𝓝. The points of X whose derivative, after a move to a run start, lies in A form a set Z ∪ CZ with Z minimal [FS, Lemma 2.1(b)]. So ξ lives on Z or on CZ, and that set is its support. It lies in X_K, hence in 𝓝. The converse is clear.

*Two-sided families.* Let λ be the prefix limit of the hypothesis, along a sequence of M. For j ≥ 0 let λ_j be a limit of the uniform laws on the cuts below Pʲ(M), and λ_{−n} = λ⁽ⁿ⁾ as in §5.2, all along one subsequence. Then λ_j = bΛλ_{j+1} for all j ∈ ℤ. Let γ_j be the component law of λ_j restricted to E. So γ_j has mass at most 1, and γ₀ ≠ 0, since an ergodic law that charges U lives on one member. By the last paragraph no mass enters or leaves E. So (5.2) gives, with g(μ) = log b(μ) − log b,

  ‖γ_{j−n}‖ = ∫_E exp(−Σ_{i=1}^{n} g(Tⁱμ)) dγ_j(μ).  (5.4)

*(5.3).* g is continuous on E. If ∫g dρ > 0 for every T-invariant probability ρ on E, then by compactness there is ε > 0 with Σ_{i=1}^{n} g(Tⁱμ) ≥ εn for all μ ∈ E and all large n. By (5.4) with j = n, ‖γ₀‖ ≤ e^{−εn}, so γ₀ = 0, a contradiction. If ∫g dρ < 0 for every ρ, then in the same way ‖γ_{−n}‖ ≥ e^{εn}‖γ₀‖ → ∞, which is impossible.

*Countable 𝓝.* The image of ρ₋ under the support map is a D-invariant probability on a countable set. So it lives on cycles, with equal weights on the members of each. If no cycle has a free step, each member has one law. So ∫log b dρ₋ is a mean of the numbers (1/p)·log∏m_i, and one of these is at most log b. In the same way ρ₊ gives one that is at least log b. As in Corollary 8, equality is impossible. ∎

## 6. Reflected components

**Theorem 10.** *Suppose that K omits a smooth word. Let λ be a row average of K, and draw two independent sites from λ. Let e be the probability that they have the same ergodic component, and e′ the probability that the component of the second is the image under C of that of the first. Then, with u = b₋/b₊,*

  e′ ≤ R(u)·e, R(u) = u⁻² − 1 + 1/(1 + u²).

*By hand R(13/14) = 42979/61685 < 0.697. With the computation R(u) < 0.5003.*

*When it says something.* Always e′ ≤ e, by Cauchy and Schwarz. If no component has positive mass, both are 0. If there are finitely many components, Theorem 3(a) and the proof below give the better bound e′ ≤ e/(1 + u²). So the theorem is new only for a λ with infinitely many components, one of them of positive mass. No such λ is known. The two rows are drawn independently too.

*The extreme case.* If the support Z of a row average has CZ = Z, then K contains every smooth word, without a further argument on components. Indeed Λλ and λ have the same null sets by (1.2), so the derivatives of the run starts of Z fill Z. So E₁(y) and E₂(y) are in Z for each y ∈ Z, L(Z) contains all h-fold expansions of letters, and (A4) applies.

*Proof.* Let α be the component law of λ, T = D̂, and π the image of α under T. So α{ξ} is a mass of sites of λ, and π(dη)/b(η) is the component measure of Λλ, by (5.1). **[Change of law:** from a uniform site to a uniform run start.**]** By (1.2) and since b₋ ≤ b(η) ≤ b₊,

  u·α ≤ π ≤ α/u.  (6.1)

Write Cξ for C_*ξ. By (A2) Tξ = Tξ′ if and only if ξ′ is ξ or Cξ. Let F₀ be the set of the ergodic laws ξ with Cξ = ξ, and s = Σ_{ξ∈F₀} α{ξ}². Then e + e′ − s = Σ_η π{η}² ≤ e/u². If ξ and Tξ are both in F₀, then Tξ and T²ξ do not have the eigenvalue −1, by (A2). This contradicts [OM, Theorem C(b)] for the ergodic law Tξ on X_K, since K omits a smooth word. So T maps the atoms of α in F₀ to laws outside F₀, and it is injective on F₀. By (6.1) α{Tξ} ≥ u·π{Tξ} ≥ u·α{ξ}. Hence e − s ≥ u²s, so s ≤ e/(1 + u²), and e′ ≤ e/u² − e + s ≤ R(u)·e. ∎

## 7. What is open, and laws

- It is not known whether K has a limit law with finitely many ergodic components, or an ergodic one.
- Limits of single rows are not covered by Theorem 1(b) or Theorem 3: their derivative is a limit of other rows.
- We cannot exclude that a minimal A ≠ X has positive mass in a limit law. For DA = A Theorem 1 gives no bound.
- It is not known whether a cycle with 1 ≤ f < p exists, nor, if there is one, whether its members can have infinitely many ergodic laws.
- Nothing here decides whether X_K has finitely many minimal subsystems. Nothing is said about the existence or the value of the density of 2s.

**Laws.** (P): uniform cut of a prefix of K. (R): uniform row among H consecutive ones, then uniform cut in it. Limits are taken along any subsequence. All masses are masses of a uniform site. The change from a site to a run start is made in Λ and D̂, always with (1.1). In the proof of Theorem 1(c) the law of a prefix is split into the uniform laws of the layers [M_{n+1}, M_n). In (3.2) the letter that is expanded is fair at a uniform h-start; at a uniform site its ancestor is not fair. b₋, b₊, ℓ₋, ℓ₊ and the powers of T are worst case. No first letters of expansions in K are assumed to be fair or independent. In (3.2) they are fair by (A2), for laws without the eigenvalue −1. §§4.3, 4.4 and, through [BH], Corollary 8 change from a law on a member to counting in K. No other law on ancestors is used. In §5 prefixes of length M are compared with prefixes of length M_n, as marked, and in §5.3 also Pʲ(M). Component laws α are laws of the component of a uniform site. In Theorem 10 two sites are drawn independently, with independent rows.

**Tests.** `check.sh` runs `code/laws.py`. It prints the constants and tests, in small cases, the statements before (1.2), (1.4), (3.2), the counting property of T^k (every step free) and Theorem 10 on random models of (6.1). No proof uses a test.

## 8. Credits

- *Derivatives of limit laws.* Λλ ≤ λ for prefix limits, and that derivatives of prefix limits are prefix limits, is [BT, Lemma 1]. That D̂ maps limits of rows to limits of rows, and ergodic components to ergodic components, is [FG, Lemma 1.2].
- *The eigenvalue −1.* (A2) and (A3), and that an ergodic law all of whose derivatives are without the eigenvalue −1 is Dekking's measure, are in [IG, §2]. (3.2) gives a direct proof of the case that is needed here. Dekking's measure is from [De].
- *Integer matrices.* The matrices T_i, a fixed vector of their product, and the argument with 3^p/2^{p−f} are in [DZ, §9.8]. New in Theorem 4(a) are the uniqueness and the convergence.
- *One or infinitely many.* For X this is [SH, Theorem 3.5].
- *Lengths of expansions.* Condition (Σ) and Theorem 11 are from [DZ, §10]. The disjointness argument in Proposition 2 is new to us.
- *Invariant laws on minimal parts.* [FS, Theorem 3(a)] shows, under two open hypotheses, that all laws on X_K live on the minimal subsystems.
- *Products of mean letters.* For row averages the product along a cycle of subsystems is in the proof of Lemma 3.1. [DZ, Theorem 11(c)] bounds it by growth rates of expansions. The argument for CZ = Z is the usual one from closure under exchange of the letters to all smooth words.
- *New, to our knowledge:* Theorems 1, 3, 4, 7 and 10, Propositions 2, 6 and 9, Lemma 3.1 and Corollaries 5 and 8. For version 1 the searches were short: our notes and a few web searches, one of them by the blind reader. For §§5 and 6: our notes, and four web searches by the blind reader.

## References

Our notes (Johnny Paglino, this collection):
- [BD] *Block discrepancy of the Kolakoski sequence*, [results/density/block-discrepancy](../../density/block-discrepancy/NOTE.md). Lemma 3.
- [BH] *Two ways for the Kolakoski hull to have infinitely many minimal subsystems*, [results/structure/balanced-hull](../balanced-hull/NOTE.md). Proposition 4, for Corollary 8 only.
- [BT] *A barrier for the Kolakoski balance problem: uniform balance of smooth words is equivalent to balance of approximate self-readers*, [results/structure/barrier-theorem](../barrier-theorem/NOTE.md). Lemma 1.
- [CE] *The complexity exponent of the Kolakoski sequence exists*, [results/structure/complexity-exponent](../complexity-exponent/NOTE.md). Proof of Theorem 6(b).
- [DZ] *A zero-one law for opposite-parity repeats, and Dekking's conjecture*, [results/structure/dekking-zero-one](../dekking-zero-one/NOTE.md). Corollary 0.4(b), Lemma 9.4, Proposition 9.3, §§9.8, 10.1, Theorem 11.
- [FG] *Four guesses for three phase bits: a zero-or-one-half dichotomy for the Kolakoski sequence*, [results/density/four-guess-dichotomy](../../density/four-guess-dichotomy/NOTE.md). Lemma 1.2.
- [FS] *What follows if the Kolakoski sequence has finitely many minimal subsystems*, [results/structure/finitely-many-subsystems](../finitely-many-subsystems/NOTE.md), version 2. §§1, 3.2, Lemmas 1.1, 2.1, 2.2, Proposition 1, Theorems 2, 3(a), 8.
- [IG] *An information gap for the symmetric Kolakoski-type measure, and the exact rate of reverse branch entropy*, [results/entropy/information-gap](../../entropy/information-gap/NOTE.md). §1.1, Lemmas 2.1, 2.2, 2.3, Theorem 2.5(e).
- [OM] *If the Kolakoski sequence misses a phase type, every ergodic law or its derivative has a parity marker*, [results/structure/omission-markers](../omission-markers/NOTE.md). Lemma 3.1(a), (c), Theorem C(b).
- [SH] *The smooth Kolakoski hull: a discrepancy–irreversibility involution, an exact discrepancy transfer, and the invariant measures*, [results/structure/smooth-hull](../smooth-hull/NOTE.md). §0, Proposition 3.1(2), Theorem 3.5.

Literature:
- [De] F. M. Dekking, *What is the long range order in the Kolakoski sequence?*, in *The Mathematics of Long-Range Aperiodic Order* (R. V. Moody, ed.), NATO ASI Ser. C 489, Kluwer, 1997, 115–125.
- [Du] F. Durand, *Linearly recurrent subshifts have a finite number of non-periodic subshift factors*, Ergodic Theory Dynam. Systems 20 (2000), 1061–1078; arXiv:0807.4430. (Theorem 15: linearly recurrent subshifts are uniquely ergodic. Numbering of the arXiv version.)
