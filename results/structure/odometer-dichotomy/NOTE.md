# Letter frequency exactly 1/2, or a 2-adic odometer under every ergodic law on smooth sequences

*With an explicit balanced smooth sequence over {1,8}*

**Author:** Johnny Paglino

*Version 1.1 (23 December 2026): Proposition 12 added at the end of Section 7. No earlier statement or proof has changed.*

**Abstract.** A two-sided sequence over two positive integers a ≠ b is smooth if one can pass to its sequence of run lengths again and again without leaving the alphabet. For a = 1, b = 2 these are the sequences around the Kolakoski sequence K. Let X be the shift space of all smooth sequences, and let a + b be odd. We prove that exactly one of the following holds.
- (i) Some ergodic shift-invariant probability on X is invariant under exchange of the two letters. Then smooth sequences in which both letters have frequency exactly 1/2 exist.
- (ii) Every ergodic shift-invariant probability μ on X has all eigenvalues exp(2πi/2^k), so (X, μ, S) factors onto the 2-adic odometer. Moreover, for μ-almost every sequence and every k, the first letters of the k rows obtained by k expansions, carried along the sequence, are functions of the sequence, and the number of letters b in x₀…x_{n−1} is a coboundary mod 2^k. In this case X has uncountably many ergodic probabilities.

So a single ergodic probability on X without one of these eigenvalues, for instance a weakly mixing one, would give a smooth sequence with frequency exactly 1/2. Over {1,b} with b = 8, 24, 40, … (b ≡ 8 mod 16) case (i) holds, and we give an explicit morphic smooth sequence in which both letters have the uniform frequency exactly 1/2. For {1,2} we do not know which case holds. The frequency 1/2 is not excluded in case (ii). Nothing follows for the frequency of 2 in K.

**Status.** Proved here, by hand. The main theorem uses only standard ergodic theory; Propositions 10 and 11 also use the table of [UW]. The note, without these two propositions, was read line by line by an independent blind AI reader, who found no error in the stated theorems; the repairs of wording and credit that the reader asked for are applied. Proposition 10 was found and proved by that reader and was then read by a second independent AI reader, who proved it again and found no error. Proposition 11 and the remark on even k after it were found and proved by the second reader. They were read line by line by one further AI reader, who had first written out a proof of Proposition 11, knowing the statement and the opening lines of the steps, and found no error; this reader also wrote the text of the note. Proposition 12 (version 1.1) comes from an unpublished write-up; the statement and its proof there were read by a second AI reader, who found no error. It was written out again for this note, with more detail. An AI reader who had not written it proved it first and then read this text line by line; the reader found no error in the statement or the proof, and the repairs of wording that the reader asked for are applied. `check.sh` tests the finite parts of Propositions 10 and 11 and small cases of Lemma 4. No proof depends on it.

**Disclosure.** This result was discovered with AI research tools, directed by the author.

---

## 1. Setting and result

**Alphabet.** a ≠ b are positive integers and M = max(a, b). No order between a and b is assumed. For a letter c let c̄ be the other letter. For a sequence or word x let Cx be the result of exchanging the letters. S is the shift, (Sx)_n = x_{n+1}. In the main theorem a + b is odd, so one letter is even and one is odd; it does not matter which.

**Smooth sequences.** Let x ∈ {a,b}^ℤ have only finite runs (maximal blocks of equal letters). Its *derivative* Δx is the two-sided sequence of its run lengths, where the run that contains site 0 has index 0. X is the set of all x for which Δx, Δ²x, … can be formed without end and all lie in {a,b}^ℤ.

- *X is closed and invariant under S, S⁻¹ and C.* Runs in X have length at most M, so a limit of points of X has only runs of length a or b. Near the origin its derivative is the limit of the derivatives. Repeat this for all derivatives. The invariance is clear.
- *X is not empty.* Start with any sequence and form n times a sequence with prescribed run lengths. The result has n derivatives over {a,b}. Take a limit point as n → ∞.

So X is a compact shift space and carries shift-invariant probabilities. "Measure on X" means an S-invariant Borel probability on X. We write C_*μ for the image of μ under C.

**Expansion.** For y ∈ X and a letter c let E_c(y) be the sequence whose run number i has length y_i, whose run number 0 begins at site 0 and has the letter c, and whose letters alternate from run to run. Then E_c(y) ∈ X and Δ(E_c(y)) = y. For a *state* s = (s₁, …, s_k) ∈ {a,b}^k put

E_s(y) = E_{s_k}(… E_{s₂}(E_{s₁}(y)) …).

We think of y as a row, and of E_{s₁}(y), E_{s₂}(E_{s₁}(y)), … as the k rows below it. All of them begin a run at the origin, and s₁, …, s_k are their letters there.

**Crossing.** Now move the origin of y one site to the right. In each of the k rows below, the origin then moves across the piece produced by the letter y₀, and the letter at the new origin may differ. So the state s changes to a new state, which depends only on s and y₀. We write it g_k(y₀)s. The formal definition is in Section 3. Each g_k(c) is a permutation of {a,b}^k. Starting from any state s at y, crossing one letter after another defines a state at every S^n y.

**Eigenvalues and coboundaries.** Let μ be an ergodic measure on X. A complex number λ is an *eigenvalue* of μ if there is a measurable f ≠ 0 with f(Sx) = λf(x) for μ-almost every x. A measurable function r: X → ℤ/2^k is a *coboundary* if r(x) = H(Sx) − H(x) almost everywhere, for some measurable H: X → ℤ/2^k. Then r(x) + r(Sx) + … + r(S^{n−1}x) = H(S^n x) − H(x) for all n ≥ 1.

> **Theorem 1.** Let a + b be odd. Then exactly one of the following two statements is true.
>
> (i) There is an ergodic measure μ on X with C_*μ = μ.
>
> (ii) For every ergodic measure μ on X and every k ≥ 1:
> - (a) there are 2^k measurable maps F: X → {a,b}^k with F(Sy) = g_k(y₀)F(y) for μ-almost every y, and at almost every y their values are the 2^k different states. So every state, carried along the sequence, is at each place a function of the sequence;
> - (b) exp(2πi/2^k) is an eigenvalue of μ;
> - (c) the function r(x) = 1 if x₀ = b, r(x) = 0 if x₀ = a, is a coboundary mod 2^k. So the number of letters b in x₀…x_{n−1} is H(S^n x) − H(x) mod 2^k.
>
> In case (i), for μ-almost every x both letters have frequency exactly 1/2, to the right and to the left. In case (ii), for every ergodic μ, the system (X, μ, S) has the 2-adic odometer as a measurable factor.

*Sampling.* In (ii) the sequence is drawn from μ, so site 0 is a typical site. In (a) this sequence is the upper row, and the k rows are built below it. The changes of law in the proofs are marked **[law]** and collected in Section 8.

> **Corollary 2.** Let a + b be odd. Statement (i) holds in each of these cases:
> - some ergodic measure on X lacks one of the eigenvalues exp(2πi/2^k), k ≥ 1; for instance, some measure on X is weakly mixing or totally ergodic (all powers of S are ergodic). The measure that lacks an eigenvalue need not be invariant under C itself; Proposition 10 is an example;
> - X has only countably many ergodic measures; for instance, X is uniquely ergodic.
>
> So in case (ii) X has uncountably many ergodic measures.

*Remarks.*
1. The frequency 1/2 is a conclusion of (i). It is not excluded in case (ii): there an ergodic measure can still give both letters the mass 1/2 without being invariant under C.
2. A measure on X that is invariant under C always exists: take ½(μ + C_*μ). The point in (i) is ergodicity.
3. For {1,2}, Dekking [De] constructed an explicit measure on X that is invariant under C, and conjectured that it is the only measure on X. If it is ergodic, (i) holds. Its ergodicity is open.

## 2. Rows and measures

Let B = {x ∈ X : x₋₁ ≠ x₀} be the set of points with a run start at site 0. The map (y, c) ↦ E_c(y) is a homeomorphism from X × {a,b} onto B, with inverse x ↦ (Δx, x₀). The first return time of E_c(y) to B under S is y₀, and

S^{y₀}E_c(y) = E_{c̄}(Sy).  (1)

So the first return map on B is, in these coordinates, T(y, c) = (Sy, c̄). Every orbit in X meets B in both directions, with gaps at most M.

**Derivative of a measure.** Let μ be a measure on X. Then μ(B) ≥ 1/M. Let m be the law of (Δx, x₀) when x is drawn from μ(· | B); it is T-invariant. The first marginal of m is called D_*μ. It is an S-invariant probability on X. **[law]** D_*μ is the law of the row above *seen from a run start* (a Palm law). If instead x is drawn from μ, so that site 0 is a typical site, then Δx has the law with density y₀/E[y₀] with respect to D_*μ, where E is the mean under D_*μ, because a run of length y₀ contains y₀ sites. The density lies between 1/M and M. So the two laws have the same null sets. We shall transfer only null sets.

**Lifts.** Conversely let m be a T-invariant probability on X × {a,b}. Choose (y, c) with density y₀/E_m[y₀] with respect to m, then j uniformly in {0, …, y₀ − 1}. The law μ of S^jE_c(y) is an S-invariant probability on X (a tower with roof y₀ over T), and m is recovered from μ as above. So μ ↔ m is a bijection, and μ is ergodic if and only if m is ergodic for T. This gives:

(2) If μ is ergodic, then D_*μ is ergodic. For D_*μ is a factor of m.

An ergodic μ with D_*μ = θ is called a *lift* of θ. The exchange C acts on X × {a,b} as (y, c) ↦ (y, c̄).

**Lemma 3.** Let θ be an ergodic measure on X.
- (a) If −1 is not an eigenvalue of θ, then θ has a lift μ with C_*μ = μ.
- (b) If −1 is an eigenvalue of θ, then θ has exactly two lifts. They are different, and C exchanges them.

So an ergodic measure μ on X satisfies C_*μ = μ if and only if −1 is not an eigenvalue of D_*μ.

*Proof.* Put ε(a) = −1, ε(b) = 1. (a) Let m be the product of θ and the uniform law on {a,b}. It is invariant under T and under C. Let h be a bounded T-invariant function, h(y, c) = h₀(y) + h₁(y)ε(c). Then h₀(Sy) = h₀(y) and h₁(Sy) = −h₁(y) almost everywhere. So h₀ is constant, and h₁ = 0 because −1 is not an eigenvalue. Hence m is ergodic, and its tower μ is ergodic with C_*μ = μ.

(b) Let f(Sy) = −f(y), f ≠ 0. Then f² is invariant, hence a nonzero constant. After division by a square root of this constant, f = ±1. Let m be an ergodic T-invariant probability with first marginal θ. The function ε(c)f(y) is T-invariant, so it is constant, 1 or −1. So m is carried by one of the two graphs ε(c) = f(y), ε(c) = −f(y), and is determined by θ and the graph. Conversely, each graph is T-invariant and carries a copy of θ, which is ergodic. The graphs are disjoint and C exchanges them.

*Last statement.* If −1 is an eigenvalue of D_*μ, then C_*μ ≠ μ by (b). Suppose that −1 is not an eigenvalue of D_*μ, and let m be the T-invariant probability that belongs to μ. Let u(y) be the conditional mean of ε(c) given y under m. As m is T-invariant, u(Sy) = −u(y) almost everywhere, so u = 0. Hence c is uniform and independent of y, m is the product measure of (a), and C_*μ = μ. ∎

## 3. Crossing a word, and divisibility

For a finite word w over {a,b} and a letter c let I_c(w) be the word with run lengths w₁, w₂, … and first letter c, with alternating letters. So |I_c(w)| = Σw, the sum of the letters of w.

**Definition.** Let w be a word and s = (s₁, …, s_k) a state. Put W₀ = w and W_j = I_{s_j}(W_{j−1}). The state g_k(w)s has the j-th entry s_j if |W_{j−1}| is even, and s̄_j if it is odd.

The word W_j is the piece of the j-th row that lies below w. The letter changes at the end of each run, and |W_{j−1}| is the number of runs of W_j. So, with w = y₀…y_{n−1}, (1) gives by induction on k

S^{|W_k|}E_s(y) = E_{g_k(w)s}(S^n y).  (3)

Three facts follow from the definition.
- I_c(ww′) = I_c(w)I_{c′}(w′), where c′ = c if |w| is even and c′ = c̄ if |w| is odd. By induction g_k(ww′) = g_k(w′)g_k(w), and g_k(w) is a permutation.
- The first j entries of g_k(w)s are g_j(w)(s₁, …, s_j).
- g_{k+1}(w) = 1 if and only if |w| is even, g_k(I_a(w)) = 1 and g_k(I_b(w)) = 1.  (4)

**Lemma 4.** Let a + b be odd, k ≥ 0, and let w be a word over {a,b} with g_{2k}(w) = 1. Then 2^k divides Σw.

This is due to MacAulay: the homomorphism λ of Corollary 5 below is the restriction of his ψ_{2k} to G_{2k} [Mac, Definition 10, Theorems 1(b) and 2(b)]. We include a direct proof.

*Proof.* Induction on k. For k = 0 there is nothing to prove. Suppose the lemma holds for k, and let g_{2k+2}(w) = 1.

*Step 1.* Let v be a word with g_{2k+1}(v) = 1. Let O and E be the sums of the letters of v at the odd and at the even places. By (4) and the case k, 2^k divides Σ(I_a(v)) = aO + bE and Σ(I_b(v)) = bO + aE. The determinant of this system is a² − b² = (a − b)(a + b), an odd number. So 2^k divides O and E.

*Step 2.* Let v_c = I_c(w) for c = a, b. By (4), g_{2k+1}(v_c) = 1. Let O_c, E_c be the two sums of Step 1 for v_c. They are divisible by 2^k, so

Σv_c = O_c + E_c ≡ O_c − E_c mod 2^{k+1}.

*Step 3.* The length L = |v_a| = |v_b| is even, since g₁(v_c) = 1. The word v_b arises from v_a by exchanging the letters, so O_a + O_b = (a + b)L/2 = E_a + E_b. Hence (O_a − E_a) + (O_b − E_b) = 0. On the other hand Σv_a + Σv_b = (a + b)Σw, since each letter ℓ of w gives a run of length ℓ whose letter is a in one of the two words and b in the other. So (a + b)Σw ≡ 0 mod 2^{k+1}, and a + b is odd. ∎

**Corollary 5.** Let G_{2k} be the finite group generated by the permutations g_{2k}(a) and g_{2k}(b). There is a homomorphism λ: G_{2k} → ℤ/2^k with λ(g_{2k}(a)) = a and λ(g_{2k}(b)) = b.

*Proof.* G_{2k} is finite, so each of its elements is g_{2k}(w) for some word w. Put λ(g_{2k}(w)) = Σw mod 2^k. This is well defined: let g_{2k}(w) = g_{2k}(w′), and choose v with g_{2k}(v) = g_{2k}(w)⁻¹. By Lemma 4, Σw + Σv ≡ 0 ≡ Σw′ + Σv. It is a homomorphism because Σ is additive and ℤ/2^k is commutative. ∎

## 4. If (i) fails, all states are functions of the sequence

Let θ be an ergodic measure on X. A *section of depth k* over θ is a measurable F: X → {a,b}^k with F(Sy) = g_k(y₀)F(y) for θ-almost every y.

**Proposition 6.** Let a ≠ b be any positive integers, and suppose that no ergodic measure μ on X satisfies C_*μ = μ. Then over every ergodic measure θ on X and for every k there are 2^k sections of depth k whose values at θ-almost every y are the 2^k different states.

*Proof.* By Lemma 3(a), −1 is an eigenvalue of *every* ergodic measure on X. We use induction on k. For k = 0 there is one state, the empty one.

Let F be a section of depth k over θ. Put x(y) = E_{F(y)}(y), and let ℓ(y) ≤ M^k be the length of the piece of this row below y₀, that is |W_k| for w = y₀ and s = F(y). By (3) and the section property,

S^{ℓ(y)}x(y) = E_{g_k(y₀)F(y)}(Sy) = x(Sy) for θ-almost every y.  (5)

Consider the tower with roof ℓ over (X, θ, S). It is ergodic, since θ is. By (5) the map (y, j) ↦ S^jx(y), 0 ≤ j < ℓ(y), carries the map of the tower to S. Let η be the image of the normalised measure of the tower. So η is an ergodic measure on X. **[law]** Under η the site is typical in the lower row, while x(y) with y drawn from θ is seen from the start of a piece. The law of x(y) is absolutely continuous with respect to η, with density at most M^k. So what holds η-almost everywhere holds at x(y) for θ-almost every y. As η is S-invariant, it then also holds at all points S^jx(y), j ≥ 0.

By hypothesis η has the eigenvalue −1. As in the proof of Lemma 3(b) there is f = ±1 with f(Sx) = −f(x) η-almost everywhere. Put A(y) = f(x(y)). By (5), A(Sy) = (−1)^{ℓ(y)}A(y) for θ-almost every y. Let F′(y) be the letter with ε(F′(y)) = A(y). Then F′(Sy) = F′(y) if ℓ(y) is even, and it is the other letter if ℓ(y) is odd. By the definition of g_{k+1} this is the rule for the entry number k + 1 of the state. So (F, F′) and (F, F̄′) are two sections of depth k + 1.

If F runs through the 2^k sections of depth k, we get 2^{k+1} sections of depth k + 1. At almost every y their values are different, so they are all the states. ∎

The measure η depends on θ, on k and on F. This is why the hypothesis is needed for all ergodic measures on X, and why we get the conclusion for all of them.

**Lemma 7.** Let a + b be odd and suppose that no ergodic measure on X is invariant under C. Then for every ergodic measure θ on X and every k ≥ 1 there is a measurable h: X → ℤ/2^k with

h(Sy) − h(y) = y₀ mod 2^k for θ-almost every y.

*Proof.* Number the sections of depth 2k from Proposition 6 by the elements of {a,b}^{2k}. At almost every y this gives a permutation φ(y) of {a,b}^{2k}: it maps a number to the value at y of the section with this number. Then φ(Sy) = g_{2k}(y₀)φ(y). So the coset G_{2k}φ(y) is an S-invariant function of y, hence constant, say G_{2k}π. Put ψ(y) = φ(y)π⁻¹ ∈ G_{2k}. Then ψ(Sy) = g_{2k}(y₀)ψ(y). With λ from Corollary 5 let h(y) = λ(ψ(y)). ∎

## 5. Proof of Theorem 1

**(i) and (ii) exclude each other.** Let μ be an ergodic measure with C_*μ = μ. By (2), D_*μ is an ergodic measure on X, and by Lemma 3 it does not have the eigenvalue −1. This contradicts (ii)(b) for k = 1.

**If (i) fails, (ii) holds.** Let μ be an ergodic measure on X and k ≥ 1.

(a) This is Proposition 6 with θ = μ.

(b) Let θ = D_*μ, which is ergodic by (2), and let h be the function of Lemma 7 for θ. For x ∈ X let j(x) be the number of sites between the start of the run that contains site 0 and site 0; so 0 ≤ j(x) < (Δx)₀. Put

φ_k(x) = h(Δx) + j(x) mod 2^k.

**[law]** Lemma 7 holds for D_*μ-almost every y. By Section 2 it holds at y = Δx for μ-almost every x. If S does not leave the run, Δx stays and j grows by 1. If it does, j falls from (Δx)₀ − 1 to 0, and h(Δx) grows by (Δx)₀ mod 2^k. In both cases

φ_k(Sx) = φ_k(x) + 1 mod 2^k for μ-almost every x.  (6)

So exp(2πiφ_k/2^k) is an eigenfunction for the eigenvalue exp(2πi/2^k).

(c) Apply Lemma 7 to θ = μ itself: x₀ = h(Sx) − h(x) mod 2^k for μ-almost every x. Let r(x) = 1 if x₀ = b, and 0 if x₀ = a. Then x₀ = a + (b − a)r(x). By (6) the constant 1 is a coboundary, so (b − a)r is one. Since b − a is odd, it has an inverse mod 2^k, and r is a coboundary.

**The odometer.** φ_{k+1} mod 2^k − φ_k is S-invariant by (6), hence constant almost everywhere. Add constants to φ₂, φ₃, … one after the other so that φ_{k+1} ≡ φ_k mod 2^k for all k. The sequence (φ_k)_k is then a measurable map φ from X to the 2-adic integers with φ(Sx) = φ(x) + 1. The image of μ is invariant under z ↦ z + 1, so it is Haar measure.

**The frequency in case (i).** If C_*μ = μ, then μ(x₀ = a) = μ(x₀ = b) = 1/2. By Birkhoff's theorem for S and S⁻¹, μ-almost every x has the frequencies 1/2 in both directions. ∎

**Remark (return times).** Assume (ii), let μ be ergodic, and fix k and δ > 0. For μ-almost every z the following holds for all large n. Let u be the word that z shows at the sites −n, …, n. Draw x from μ, conditioned to show u at the sites −n, …, n, and let R ≥ 1 be the first time at which S^Rx shows u there again. Then, with probability at least 1 − δ, both R and the number of letters b in x₀…x_{R−1} are divisible by 2^k. *Proof.* Let H be the function of (ii)(c) and Φ = (φ_k, H), with finitely many values. By Lévy's 0–1 law, for almost every z the conditional probability of Φ(x) = Φ(z) is at least 1 − δ/2 for large n. The map x ↦ S^Rx preserves the conditional law. So with probability at least 1 − δ, Φ(x) = Φ(S^Rx) = Φ(z). Now use (6) and (ii)(c). ∎

## 6. Proof of Corollary 2

The first item is clear, since (ii)(b) fails. A weakly mixing measure has no eigenvalue except 1. If μ is ergodic with the eigenvalue −1, then S² is not ergodic for μ; so a totally ergodic measure does not have the eigenvalue −1.

For the second item assume (ii). We show that some measure ν on X has an ergodic decomposition without atoms. Then there are uncountably many ergodic measures.

For a measure θ on X let L(θ) be the measure on X that belongs to m = θ × (uniform law on {a,b}) by Section 2. (θ need not be ergodic here; then L(θ) need not be ergodic either.) It is invariant under C. With e(θ) = E_θ[y₀], a function F on X has the L(θ)-mean

e(θ)⁻¹ · E_θ[ ½ Σ_{c} Σ_{0≤j<y₀} F(S^jE_c(y)) ],

so L is continuous for weak* convergence.

*A fixed point.* Let 𝓜 be the set of measures θ on X with C_*θ = θ. It is convex, compact and not empty. On 𝓜 the mean e(θ) has the constant value (a + b)/2. So L maps 𝓜 into 𝓜 and is affine and continuous there. By the Markov–Kakutani theorem there is ν ∈ 𝓜 with L(ν) = ν. (For {1,2} Dekking's measure has this property.)

*No atoms.* Suppose the ergodic decomposition of ν has atoms, that is, ν = Σ_i w_iξ_i + w′ν′ with finitely or countably many different ergodic ξ_i, w_i > 0, and ν′ a measure whose decomposition has no atoms (w′ may be 0). Each ξ_i has the eigenvalue −1, so by Lemma 3(b) it has exactly two lifts ξ_i⁺ and ξ_i⁻, and L(ξ_i) = ½(ξ_i⁺ + ξ_i⁻): the product measure is the mean of the copies of ξ_i on the two graphs, and the towers over both graphs have the same mass. Hence

ν = L(ν) = Σ_i w_i · (2e(ξ_i)/(a + b)) · ½(ξ_i⁺ + ξ_i⁻) + (a multiple of L(ν′)).

An atom of the decomposition of L(ν′) would be an ergodic ζ with positive mass t. Then D_*ζ would be an atom of the decomposition of ν′, because D_* maps L(ν′) to ν′ and, by (7) below, positive masses to positive masses. So L(ν′) gives no atoms. The measures ξ_i⁺, ξ_i⁻ are all different, since D_*ξ_i^± = ξ_i. So the atoms of ν are exactly these measures, with the masses

w_i e(ξ_i)/(a + b) ≤ w_i M/(a + b) < w_i.

So the largest atom of ν has a mass smaller than max_i w_i, which is itself. This is a contradiction.

(7) If ρ = tζ + (1 − t)ζ′ with measures ρ, ζ, ζ′ on X and 0 < t ≤ 1, then D_*ρ is a convex combination of D_*ζ and D_*ζ′ with the weights tζ(B)/ρ(B) and (1 − t)ζ′(B)/ρ(B), and the first weight is positive. This is clear from the definition of D_*. ∎

For {1,2}, "Dekking's measure is ergodic or its ergodic decomposition has no atoms" is proved in [IG, Theorem A(1)].

## 7. Controls, a topological companion, and the alphabets {1,8k}

**Both letters odd or both even.** For these alphabets (i) is false for a simple reason, and the frequencies are understood.

**Proposition 8.** Let a + b be even. Then every ergodic measure on X has the eigenvalue −1, with a continuous eigenfunction on X. So (i) is false, and X has uncountably many ergodic measures. Moreover, for every x ∈ X, with d_N(x) the number of letters b minus the number of letters a in x₀…x_{N−1}:
- (a) if a and b are odd, then liminf_N |d_N(x)|/N ≥ |b − a|/(2M²). So neither letter has frequency 1/2 in any smooth sequence;
- (b) if a and b are even, then d_N(x) is bounded. So both letters have frequency 1/2 in every smooth sequence.

*Proof.* Let j(x) be as in Section 5. If a, b are odd, let f(x) = ε(x₀)(−1)^{j(x)}. If a, b are even, let f(x) = (−1)^{j(x)}. Within a run f changes its sign at each step. At the last site of a run of length ℓ, f is ε(x₀)(−1)^{ℓ−1} = ε(x₀) in the odd case, and at the next site it is ε(x̄₀) = −ε(x₀). In the even case it is −1 at the last site and 1 at the next. So f(Sx) = −f(x) for every x ∈ X, and f is continuous. By Lemma 3 no ergodic measure is invariant under C. The proof of Corollary 2 in Section 6 used only that every ergodic measure on X has the eigenvalue −1, so it applies.

(a) Let y = Δx, z = Δ²x, and cut x into blocks, where block i consists of the runs of x that belong to run i of y. So block i consists of z_i runs of the same length β_i, with alternating letters, the first of them α_i. Since z_i is odd, the block contributes ε(α_i)β_i to d. Since z_i is odd, α_{i+1} = ᾱ_i; and β_{i+1} = β̄_i. So two consecutive blocks contribute ε(α_i)(β_i − β̄_i) = ε(α_i)ε(β_i)(b − a), and the sign ε(α_i)ε(β_i) is the same for all i. A block has at most M² sites. So |d_N(x)| ≥ (N/(2M²))|b − a| − O(1).

(b) The runs of y have even length. So the runs of x come in pairs of consecutive runs with equal length and different letters. ∎

Part (b) is [CH, Theorem 1.42(i)]; see also [JMPR, Introduction]. That (i) is false for a + b even also follows from the work of Cassaigne and Henry on one-sided sequences. By [CH, Proposition 1.33] a one-sided smooth sequence over such an alphabet never contains both a long word u and its exchange Cu; so its language is not invariant under exchange [CH, Corollary 1.34(i)]. Let μ be ergodic with C_*μ = μ. For μ-almost every x the words in x are the words of positive measure, so x contains a long word u and Cu, both in one finite factor of x. This factor is a smooth word, hence a factor of a one-sided smooth sequence [CH, Theorem 1.17], a contradiction. Frequencies different from 1/2 for some smooth sequences over two odd letters are known too ([CH, Theorem 1.42] and the references there). For {1,3}, Jamet, Marcovici, Poirier and de la Rue [JMPR] prove much more: X is a disjoint union of uniquely ergodic subshifts, indexed by the sequences in {0,1}^ℕ, so all pattern frequencies exist. That −1 is an eigenvalue there is immediate from the alternating parity of the run starts [JMPR, Proposition 2.7]. For the self-reading sequences over two even letters, Sing [Si] proves pure point spectrum of a limit-periodic kind.

What fails over {1,3} in the proof of (ii) is Lemma 4. Proposition 6 holds, and there the states can be read off continuously. But crossing depends only on the parity of |w|, because |I_c(w)| = Σw ≡ |w| mod 2. The word w = 11 acts trivially at every depth, and Σw = 2 is not divisible by 4. So our argument gives the eigenvalue −1 and no other.

**A topological companion.** Statement (i) concerns almost every point of one measure. For the set of all points Baire's theorem gives a similar, weaker alternative. It holds for all a ≠ b, and d_N is as in Proposition 8.

**Proposition 9.** Exactly one of the following holds.
- (A) The set of x ∈ X with liminf_N |d_N(x)|/N = 0 is residual in X (it contains a dense G_δ set).
- (B) There are a word u that occurs in X, a position for it, a number n and a sign κ = ±1 such that κd_N(x) ≥ N/n for all N ≥ n and all x ∈ X that show u at this position.

If X is topologically transitive, then (A) holds.

*Proof.* Let V be the set in (A), and X_n^κ = {x ∈ X : κd_N(x) ≥ N/n for all N ≥ n}. These sets are closed. If liminf |d_N(x)|/N > 0, there is an n with |d_N(x)| ≥ N/n ≥ 1 for all N ≥ n. As d_N changes by ±1 from N to N + 1, it keeps its sign from n on. So the complement of V is the union of all X_n^κ. V is a G_δ set. If no X_n^κ has an interior point, the complement of V is meagre, and (A) holds by Baire's theorem. If some X_n^κ has an interior point, then it contains a nonempty open set of the form in (B). This set does not meet V, so V is not dense, and (A) fails.

Let X be transitive and suppose (B). Then there is a point x whose two-sided orbit meets every nonempty open set. Being in ∪_nX_n^κ is invariant under S and S⁻¹: d_N(Sx) = d_{N+1}(x) − d_1(x) and d_N(S⁻¹x) = d_{N−1}(x) + d_1(S⁻¹x), so a bound κd_N ≥ N/n for all N ≥ n becomes κd_N ≥ N/(2n) for all N ≥ 2n + 2. So d_N(x) has the sign κ for large N, and |d_N(x)|/N stays away from 0. The orbit also meets the image under C of the set in (B). There d_N has the sign −κ. This is a contradiction. ∎

Over two odd letters (B) holds for every word u that occurs in X and is long enough to determine the sign in Proposition 8(a). For {1,2} the transitivity of X is open. (It was claimed in the first version of [MWW]; the second version withdraws this and proves chain mixing.) We do not know whether (i) implies (A), or conversely.

**The alphabets {1,b} with b divisible by 8.** Here universal balance is false: there is an explicit smooth sequence x over {1,8} in which 8 has the uniform frequency 0.46496…, and similar ones over {1,8k} [UW, Theorem 1]. Its hull carries a single measure μ_x, which is not invariant under C. So a proof of (i) for all a + b odd cannot go through the statement that *every* ergodic measure on X is invariant under C. But for odd k the measure μ_x decides the alternative.

**Proposition 10.** Let b = 8k with k odd. Then exp(2πi/4) is not an eigenvalue of μ_x. So statement (i) of Theorem 1 holds over {1,b}: some ergodic measure on X is invariant under C, and there are smooth sequences over {1,b} in which both letters have frequency exactly 1/2.

*Proof.* We use the table of [UW, Section 2]: 24 symbols A, …, J and a, …, n, the maps σ and τ (τ(t) is σ(t) read backwards), the letter map π, and the one-sided sequences u = τ(v), v = σ(u), x = π(u). In this proof A, …, J and a, …, n are these symbols; only b = 8k and k are numbers. Put ϱ = τσ; it is a primitive substitution with ϱ(u) = u.

*Step 1: lengths mod 4.* Let M_σ be the matrix whose entry (t, s) is the number of symbols s in σ(t); τ has the same matrix. Let L_n(t) be the sum of the entries in row t of M_σⁿ. So L₀ = 1, L_{n+1}(t) = Σ L_n(s) over the symbols s of σ(t), with multiplicity, and |ϱ^m(t)| = L_{2m}(t). For a capital t the word σ(t) is the k-th power of a word of eight symbols, for a small t it is one symbol. As k is odd, the table gives the following list of all symbols t with L_n(t) not divisible by 4, with the residue:

| n | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---|---|---|---|---|---|---|---|---|
| symbols | all small letters | b, d, f, h, j, l, m, n | f, h, j, l, m | h, l | B, I | c | n | j | B, I |
| residue | 1 | 1 | 1 | 1 | 2 | 2 | 2 | 2 | 2 |

The residues at n + 1 depend only on those at n. So from n = 5 on the list has period 4. Hence for even m ≥ 4 we have L_{2m}(j) ≡ 2 mod 4, and L_{2m}(t) ≡ 0 mod 4 for all other symbols t.

*Step 2: a near return.* The symbol D occurs in u, so v contains σ(D) = (BGBGBGBG)^k, hence GBG, and u contains τ(G)τ(B)τ(G) = (CACACACA)^k (elkjihgf)^k (CACACACA)^k. So pC occurs in u, where p = CA(elkjihgf)^k. The word p begins with the symbol C and contains the symbol j exactly k times. By Step 1, q_m := |ϱ^m(p)| ≡ 2k ≡ 2 mod 4 for all even m ≥ 4.

*Step 3.* Let Y be the set of two-sided sequences whose factors all occur in u, and ρ its unique invariant probability. Then μ_x is the image of ρ under π. Suppose that μ_x has the eigenvalue exp(2πi/4), the imaginary unit. Then there is f: Y → ℂ with |f| = 1 and f(Sz) = exp(2πi/4)·f(z) for ρ-almost every z. For r ≥ 1 and even m let A_m be the set of all z ∈ Y in which the word ϱ^m(pC) occurs at a place such that site 0 is among its first |ϱ^m(C)| sites, at distance more than r from both ends of this piece. The word ϱ^m(p) begins with ϱ^m(C), and ϱ^m(pC) ends with it. So z and S^{q_m}z agree on the sites −r, …, r if z ∈ A_m.

There is a δ > 0 that does not depend on r, with ρ(A_m) ≥ δ for all large even m. For pC has a positive frequency in u, and u = ϱ^m(u) is cut into the pieces ϱ^m(t). Each occurrence of pC gives a piece ϱ^m(C) of its own at which ϱ^m(pC) begins, and the quotients |ϱ^m(t)|/|ϱ^m(C)| are bounded. The at most 2r + 2 sites near the ends of a piece do not matter for large m. Whether z lies in A_m depends on finitely many sites, so ρ(A_m) is the frequency of such places in u.

Choose r and a function G of the sites −r, …, r with ∫|f − G| dρ < δ. For large even m we have G(S^{q_m}z) = G(z) on A_m, and f(S^{q_m}z) = −f(z) almost everywhere, because q_m ≡ 2 mod 4. Hence 2δ ≤ ∫_{A_m} |f∘S^{q_m} − f| dρ ≤ 2∫|f − G| dρ < 2δ, a contradiction.

So (ii)(b) fails for μ_x and the eigenvalue exp(2πi/2²), and (i) holds by Theorem 1. ∎

An ergodic measure that is invariant under C is not μ_x, since b has the frequency f_b < 1/2 under μ_x. It gives mass 0 to the hull of x: otherwise it would give it mass 1, by ergodicity, and μ_x is the only measure there. For even k the argument gives nothing, and μ_x has all the eigenvalues exp(2πi/2^r). To see this, note that in the table every small letter leads to a capital after at most four steps, and that row t of M_σ is divisible by k for a capital t. So all entries of M_σ⁵ are even, and L_n(t) is divisible by 2^r for n ≥ 5r. Cut a point of the hull of x into the pieces below the single letters of its derivative of order 2m, with 2m ≥ 5r. Their lengths are divisible by 2^r, so the place of site 0 in its piece, mod 2^r, gives an eigenfunction. We do not know which case holds over {1,8k} with k even.

**An explicit balanced sequence.** For odd k one can also write down a sequence as in (i). This does not use Theorem 1 or Proposition 10. We now need one-sided sequences. Such a sequence is smooth if one can take run lengths again and again without leaving the alphabet, the first run included; 𝒟 is this derivative. E_c(y) and E_s(y) are defined as in Section 1 and start at site 0. A bar denotes the exchange of the letters. Let y = 𝒟(x) = π(v); it starts with 1, and 𝒟(y) = x [UW, Section 2]. So ȳ starts with b, and ȳ = E_b(x).

**Proposition 11.** Let b = 8k with k odd, and let x be the sequence of [UW]. Let s ∈ {1,b}³ be any state, and let z = E_s(x̄) be the sequence three rows below x̄. Then z is smooth, morphic and linearly recurrent. A word occurs in z if and only if its exchange occurs in z, and both letters have in z the uniform frequency exactly 1/2. The two-sided sequences whose factors all occur in z form a closed set in X that is invariant under S and C and carries exactly one measure; this measure is ergodic and invariant under C.

The same holds for z = E_s(ȳ). So E_{(b,1,1,1)}(x) = E_{(1,1,1)}(ȳ) is an example four rows below x.

For b = 8 the first 60 letters are, with exponents for repeated letters:

E_{(1,1,1)}(x̄) = 1 8⁸ 1⁸ 8⁸ 1⁸ 8⁸ 1⁸ 8⁸ 1³…,  E_{(b,1,1,1)}(x) = 1 8⁸ 1 8⁸ 1 8⁸ 1 8⁸ 1 8 1 8 1 8 1 8 1⁸ 8⁸….

*Proof.* As in the proof of Proposition 10, A, …, J and a, …, n are symbols of the table. The exchange of letters is written with a bar only. A capital stands for b in x, so for 1 in x̄; a small letter stands for b in x̄.

*Step 1: three rows.* Let α = g₃(1), β = g₃(b), and let ι be the exchange of the third entry of a state. In the definition of g₃ take for w a single letter c. Then |W₀| = 1, |W₁| = c and |W₂| = c·s₁. As b is even, β changes only s₁. And α changes s₁ and s₂, and it changes s₃ if and only if s₁ = 1. So ι commutes with α and β, and ι² = 1, β² = 1. Also α² = ι, since s₁ = 1 before exactly one of the two crossings. "First α, then β" and "first β, then α" differ by ι. Hence crossing with αβαβ or βαβα in a row is the identity: αβαβ = ι·ααββ = ι² = 1.

*Step 2: the pieces.* Put γ₀(t) = α for a capital t and γ₀(t) = β for a small t. Let γ_{n+1}(t) be the product of the γ_n(r) over the symbols r of τ(t) if n is even, of σ(t) if n is odd, in the order of crossing. As ϱ = τσ, γ_{2m}(t) is the crossing map of the word of x̄ below ϱ^m(t). The table gives the following list; all maps that are not listed are the identity.

| n | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---|---|---|---|---|---|---|---|---|
| α | a, c, e, g, i, k | b, d, n | f, j, m | h, l | | | | | |
| β | b, d, f, h, j, l, m, n | f, h, j, l, m | h, l | | | | | | |
| ι | | | | | B, I | c | n | j | B, I |

For a small letter one looks up one symbol. A capital has the k-th power of a word of eight symbols.
- *C, …, H.* This word is the fourth power of a word of two capitals. It gives α⁸ = 1 for n = 1. Later capitals have only the maps 1 and ι, and ι occurs an even number of times.
- *The symbols A and J.* The word contains a, b, c, d twice each. It gives β⁸ for n = 1; α and β alternately, eight factors in all, for n = 2; α⁴ for n = 3; no factor for n = 4, 5, 6; ι² for n = 7; no factor for n = 8, 9.
- *B and I.* The word contains e, …, l once each. It gives β⁸ for n = 1; α and β alternately, eight factors in all, for n = 2; β⁴ for n = 3; αβαβ or βαβα for n = 4 (from f, h, j, l); α² = ι for n = 5 (from h, l), and ι^k = ι because k is odd; no factor for n = 6, 7, 8; ι^k = ι for n = 9 (from j).

So from n = 5 on the list has period 4. Reading the words backwards changes nothing in this argument.

*Step 3: one bit.* By Step 2, γ₈ = γ₁₂, with γ₈(j) = ι and γ₈(t) = 1 for t ≠ j. As γ₁₂(t) is the product of the γ₈(r) over the symbols r of ϱ²(t), we get

(8) the number of symbols j in ϱ²(t) is odd for t = j and even for all other t.

Let c_i ∈ ℤ/2 be the number of symbols j in u₀…u_{i−1} mod 2, and û = (u_i, c_i)_{i≥0}. On the 48 pairs (t, ε), ε ∈ ℤ/2, define a substitution ω: ω(t, ε) is the word ϱ²(t) in which each symbol carries the bit ε plus the number of symbols j before it in ϱ²(t). Since u = ϱ²(u), (8) gives ω(û) = û. The map F(t, ε) = (t, ε + 1) commutes with ω.

*ω is primitive.* Let p be the word of Step 2 of Proposition 10. It begins with the symbol C and contains j exactly k times, an odd number, and pC occurs in u. As ϱ is primitive, pC occurs in ϱ^{2n}(t) for every t and all large n. So ωⁿ(t, ε) contains both (C, 0) and (C, 1), for all large n and all (t, ε). For all large n′ and each symbol t′, ω^{n′}(C, 0) contains (t′, 0) or (t′, 1), and ω^{n′}(C, 1) = Fω^{n′}(C, 0) contains the other one. So ω^{n+n′}(t, ε) contains all 48 pairs.

*Step 4: end of the proof.* Let V(t, ε) be the lowest of the three rows below the word of x̄ that belongs to ϱ⁴(t), started in the state s if ε = 0 and in ιs if ε = 1. It is not empty. Since u = ϱ⁴(u), and by the values of γ₈, the state before the piece of u_i is s if c_i = 0 and ιs if c_i = 1. Hence z = V(û), by (3) for one-sided sequences. Changing the last entry of the state exchanges the letters of the lowest row and changes nothing else. So V(F(t, ε)) is the exchange of V(t, ε), and z̄ = V(Fû).

û is a fixed point of the primitive substitution ω, and Fû is another, since ω(Fû) = Fω(û) = Fû. All fixed points of a primitive substitution have the same factors, so z and z̄ have the same factors. As the image of û under V, z is morphic and linearly recurrent, its words have uniform frequencies, and its hull carries exactly one measure [DHS, Q]. This measure is ergodic; its image under the exchange lives on the same hull, so it is the same measure. The frequency of b in z is therefore the frequency of b in z̄, that is, of 1 in z. So it is 1/2. Finally 𝒟³(z) = x̄ is smooth, so z is smooth, and limits of shifts of z lie in X.

*The sequence ȳ.* Here v = στ(v) takes the place of u, and σ and τ exchange their places. Step 1 and the list of Step 2 are the same, as the order inside the words did not matter. Instead of pC take p′A with p′ = AC(fghijkle)^k. It occurs in v: the symbol D occurs in v, so GBG occurs in u and σ(G)σ(B)σ(G) in v. ∎

So over {1,8k}, k odd, there are smooth sequences in which b has the uniform frequency f_b < 1/2 (0.46496… for b = 8), others with 1 − f_b, and others with exactly 1/2. The three hulls are pairwise disjoint. The approach to 1/2 is slow. The prefix of E_{(1,1,1)}(x̄) of length 2,481,816 for b = 8 still has the share 0.528 of letters 8. Along prefixes of this kind the difference of the numbers of letters 8 and 1 grows like N^{0.987…}, N the length (numerical value).

**Even k.** For even k no finite number of rows below x or x̄ gives such a sequence: for every state s of any length, E_s(x) and E_s(x̄) are morphic, and the only measure on the hull is not invariant under C. *Proof.* Let d be the length of s. For d = 0 this is [UW, Theorem 1], so let d ≥ 1. Define γ_n(t) as in Step 2, with g_d in place of g₃ (and with the letters of x or of x̄), and let K_n be the group generated by the maps γ_n(t) of the 24 symbols. Then K_{n+1} ⊂ K_n. If t is a capital, γ_{n+1}(t) is a k-th power, hence a square, of an element of K_n. A small letter leads to a capital after at most four steps. So K_{n+5} lies in the group generated by the squares of the elements of K_n. K_n is a 2-group, since g_d(1) and g_d(b) are automorphisms of a finite binary tree. In a finite 2-group with more than one element the squares generate a proper subgroup. So K_n = 1 for all large n. Take such an n = 2m. The state before each piece below a word ϱ^m(t) is then always s. So E_s(x) is the image of u when each symbol t is replaced by one word, and it is morphic with one measure on its hull. The row above it, E_{s′}(x) with s′ = (s₁, …, s_{d−1}), is cut in the same way, and its pieces have even length, because the last entry of the state does not change. The cut can be read off from a two-sided sequence, by its derivatives. So the parity of the place of site 0 in its piece gives an eigenfunction for the eigenvalue −1 on the hull of this row. By Lemma 3 the measure on the hull of E_s(x) is not invariant under C. For x̄ the proof is the same. ∎

**How far from symmetric is a measure at a finite depth?** The following holds for all a ≠ b. It says that symmetry under exchange, measured in the finite pieces, is an all-or-nothing matter in the limit of large depth.

Let x ∈ X and k ≥ 1. The *piece of depth k* of site 0 is the word of x below the letter c = (Δ^k x)₀. Its *type* is (s, c), where s = (s₁, …, s_k) lists the letters at which it starts in the rows Δ^{k−1}x, …, Δx, x. The type determines the piece as a word. Let Js be s with the last entry exchanged. The piece of type (Js, c) is the exchange of the piece of type (s, c). For a measure μ on X put

A_k(μ) = ½ Σ_{(s,c)} |μ(site 0 has type (s, c)) − μ(site 0 has type (Js, c))|.

**[law]** Here and in Proposition 12 x is drawn from μ, so site 0 is a typical site of x. Types are weighted by sites, not by pieces. A_k(μ) lies between 0 and 1. It is the share of the sites that is left over when each type (s, c) is paired with (Js, c) as far as possible.

**Proposition 12.** Let μ be an ergodic measure on X. Then A_k(μ) does not decrease as k grows. If C_*μ = μ, then A_k(μ) = 0 for all k; otherwise A_k(μ) → 1.

So if, for one ergodic μ and some θ > 0, at least the share θ of the sites is paired at infinitely many depths, that is A_k(μ) ≤ 1 − θ, then C_*μ = μ, and for a + b odd case (i) of Theorem 1 holds. In case (ii) A_k(μ) → 1 for every ergodic μ.

*Proof.* Let p be the position of site 0 in its piece of depth k, and F_k the finite σ-algebra generated by (s, c, p). By invariance under S all positions in a piece of a given type have the same probability. The exchange C changes x and no derivative of x, so it maps (s, c, p) to (Js, c, p). Hence A_k(μ) = ½ Σ_{(s,c,p)} |μ(s, c, p) − C_*μ(s, c, p)|, which is the total variation distance of μ and C_*μ on F_k. A piece of depth k + 1 is a concatenation of pieces of depth k, whose types are determined by its own type. So F_k ⊂ F_{k+1}, and A_k does not decrease. Its limit is the distance of μ and C_*μ on the σ-algebra F generated by all F_k.

*F contains all Borel sets up to null sets.* The triple (s, c, p) determines x on the piece. So it is enough that for μ-almost every x the pieces of site 0 grow to all of ℤ; the same then holds for C_*μ. If they do not, some place n is the start of a piece of depth k for every k. Call such a place persistent. Let n < n′ be persistent, and let L_k ≥ 1 be the number of letters of Δ^k x between them. The sum of the letters of Δ^{k+1}x between them is L_k, so L_{k+1} ≤ L_k. If both letters are at least 2, then L_{k+1} ≤ L_k/2 for all k, which is impossible; so there is at most one persistent place. Let one letter be 1. For large k L_k is constant, and all these letters are 1. If L_k ≥ 2, they lie in one run, which begins at n and ends at n′; so L_{k+1} = 1, a contradiction. So for large k exactly one letter, a 1, lies between n and n′. Three persistent places would give two neighbouring letters 1 in one row with the start of a run between them, which is impossible. So x has at most two persistent places. If x had one with positive probability, then, as the first one moves by −1 under S, conditioning on this invariant event would give a random integer whose law is invariant under translation. There is none.

So A_k(μ) tends to the total variation distance of μ and C_*μ. Both are ergodic, so they are equal or mutually singular, and the distance is 0 or 1. If it is 0, all A_k(μ) are 0. ∎

*What this does not give.* We know no lower bound for the paired share over {1,2} at any sequence of depths, and nothing follows for K. A paired share θ_k that tends to 0 along the depths is not enough.

## 8. Where the law changes

| Place | Row that is sampled | Law |
|---|---|---|
| Theorem 1, Corollary 2, Remark in Section 5 | x | μ: a typical site of x. In the remark, conditioned on a word around the site |
| D_*μ | row above x | seen from a typical run start of x |
| Δx for x drawn from μ | row above x | seen from a typical site of x; density y₀/E[y₀] with respect to D_*μ |
| Proposition 6 | y above, k-th row below | y from θ; the lower row x(y) is seen from the start of a piece, η is its law at a typical site; density at most M^k |
| Proposition 10 | u, and x = π(u) | ρ: a typical site of u. Its image under π has the law μ_x, a typical site of x. No change of law |
| Proposition 11 | û, and z = V(û) | no random choice. The unique measure on the hull of z is the law of a typical site of z |
| Proposition 12 | x | μ: a typical site of x. No change of law |
| Section 6 | ergodic components | masses of components change by the factor 2e(ξ)/(a + b) from ν to L(ν) |

In all steps except the last only null sets are carried from one law to the other. No mean or frequency is transferred. In the last step the change of the masses is computed. No statement about a random state is made: a state is a function of the sequence or a free choice.

## 9. What the theorem does not say

- *Which case holds.* For b ≡ 8 mod 16 case (i) holds over {1,b} (Propositions 10 and 11). We do not know the answer for any other pair a, b with a + b odd, in particular not for {1,2}.
- *K.* Nothing follows for the Kolakoski sequence K. In case (i) the symmetric measure may give mass 0 to the hull of K, and almost every point of one measure says nothing about the single point K. In case (ii) the eigenvalues are also present for every ergodic measure on the hull of K, but this gives neither existence nor value of the frequency of 2 in K. Neither case is known to be related to the questions whether K is recurrent, contains every smooth word, or is morphic.
- *A frequency.* That smooth sequences with *some* frequency exist is trivial, by the ergodic theorem. The value 1/2 is what (i) adds.

## 10. Earlier work

The run-length derivative and shift spaces of smooth sequences go back to Dekking; the measure of Remark 3 and the conjecture on it are in [De]. The permutations g_k(w) generate the run-length decoding groups of MacAulay [Mac], who also has Lemma 4 and Corollary 5. That an ergodic μ is invariant under C exactly when −1 is not an eigenvalue of D_*μ is Lemma 2.2 of our note [IG], and Lemma 3 is [IG, Lemma 2.1] for all alphabets. The standard facts on towers and two-point extensions behind it are classical. What we did not find elsewhere is Proposition 6, that is, the step from the eigenvalue −1 of all ergodic measures to all states at all depths, and with it the alternative of Theorem 1. A related criterion of a topological kind for {1,2} is [DZ, Theorem 8]: X is minimal if and only if no minimal subshift of X has a continuous eigenfunction for the eigenvalue −1.

Mitchell, Walton and Whittaker [MWW] prove that X is chain mixing for {1,2}. So X has no finite factor except the trivial one, and no odometer factor, *in the topological sense* [MWW, Theorem A and the text after it]. This does not contradict (ii). There the factor map is only measurable, it is defined almost everywhere, and it depends on μ. What follows is that over {1,2} it cannot come from one continuous map on X. They also show that there are smooth words of every even length in which 1 and 2 occur equally often [MWW, Corollary C]; this concerns finite words. Cassaigne and Henry [CH, Conjecture 1.20(ii)] conjecture unique ergodicity for all a + b odd. By [UW] this fails over {1,8k}; for {1,2} it is open and would give (i).

A smooth sequence with frequency exactly 1/2 over an alphabet with a + b odd, as in Proposition 11, we did not find in [CH], in the companion preprint of the same authors (arXiv:2603.10733v6) or in [UW]. The sequence of Proposition 11 has a language that is invariant under exchange, as [CH, Conjecture 1.21(iv)] asks for every smooth sequence over such alphabets, but it is morphic, against part (viii).

## References

- [CH] J. Cassaigne, R. Henry, *Smooth sequences over two letters of same parity*, arXiv:2611.38850v2 (preprint).
- [De] F. M. Dekking, *What is the long range order in the Kolakoski sequence?*, in: The Mathematics of Long-Range Aperiodic Order, Kluwer, 1997, 115–125 (Delft Report 95-100, 1995).
- [DHS] F. Durand, B. Host, C. Skau, *Substitutional dynamical systems, Bratteli diagrams and dimension groups*, Ergodic Theory Dynam. Systems 19 (1999), 953–993.
- [DZ] J. Paglino, *A zero-one law for opposite-parity repeats, and Dekking's conjecture*, this repository, [structure/dekking-zero-one](../dekking-zero-one/NOTE.md).
- [IG] J. Paglino, *An information gap for the symmetric Kolakoski-type measure*, this repository, [entropy/information-gap](../../entropy/information-gap/NOTE.md).
- [JMPR] D. Jamet, I. Marcovici, L. Poirier, T. de la Rue, *Frequency of patterns in smooth sequences over the alphabet {1,3}*, arXiv:2604.11387 (preprint).
- [Mac] N. MacAulay, *Group Theory of the Kolakoski Sequence*, arXiv:2605.14234 (preprint).
- [MWW] A. C. Mitchell, J. J. Walton, M. F. Whittaker, *Self-similarity and chain mixing of the full Kolakoski shift*, arXiv:2611.06878v2 (preprint).
- [Q] M. Queffélec, *Substitution Dynamical Systems – Spectral Analysis*, Lecture Notes in Mathematics 1294, Springer, 1987.
- [Si] B. Sing, *Kolakoski-(2m,2n) are limit-periodic model sets*, J. Math. Phys. 44 (2003), 899–912; arXiv:math-ph/0207037.
- [UW] J. Paglino, *Unbalanced smooth words over {1,8}*, this repository, [relatives/mixed-alphabets](../../relatives/mixed-alphabets/NOTE.md).
