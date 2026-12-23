# The complexity exponent of the Kolakoski sequence as an entropy

**Author:** Johnny Paglino

**Abstract.** Let K = 1221121221221… be the Kolakoski sequence, X_K its two-sided hull, and 1 + d_K the growth exponent of the number of its factors of length n. At a cut of K, note the letters of the runs that this place opens in k successive expansions. Let h be the growth rate, in bits per level, of the number of these strings of k letters. We prove a formula for h by the strings that one point of X_K allows, and compare h with an entropy: how uncertain is the letter of a run if all run lengths are known?

1. *Without hypothesis.* Taking run lengths maps ergodic laws on X_K to ergodic laws. For a probability on them that is invariant under this map, a conditional entropy is at most h, and at most d_K times the mean of log₂ of the mean letter. Whether such a probability exists is not known without a hypothesis.
2. *Under a uniform frequency of the letter 2.* Then all laws have one mean letter b, and d_K·log₂ b = h is the largest entropy of the letter of a run given all run lengths, over the shift-invariant laws that are fixed under taking run lengths. The maximum is attained.
3. *Maximising laws.* Under the same hypothesis, if K omits a smooth word and h > 1/2, a law that attains the maximum has no ergodic component of positive mass.
4. *Without hypothesis again (version 2).* d_K is the maximum of a quotient over the stationary laws on the space of **all** laws on X_K. Here "stationary" means invariant under taking run lengths. The numerator is an entropy: draw a law, let a fair coin decide whether it or its image under exchange of the letters is shown, and take the entropy of the coin given what is shown. On ergodic laws this is the entropy in 1. The denominator is the mean of log₂ of the mean letter. The maximum is attained, but we cannot exclude that this needs laws that are not ergodic. h itself is the maximum of the same coin entropy over the stationary laws on the subshifts of X_K.
5. *Conditional (version 2).* If weak limits of ergodic laws have only components with one mean letter, the maximum in 4 is attained on ergodic laws. This would follow from a rate for the difference e_m between the two sides of a cut, for instance e_m ≤ c/m with c < 2. No such rate is proved.

Whether the maximum in 4 is attained on ergodic laws without a condition is open.

**It is not known whether the letter 2 has a uniform frequency in K. If it has one different from 1/2, then K is morphic and both sides of the formula in 2 are 0. So the formula in 2 has content only for the frequency 1/2.** That some fixed law leaves the letter of a run undetermined is a necessary condition for Dekking's conjecture (K contains every smooth word), not a route to it: we have no estimate that produces such a law. The formulas in 4 translate the conjecture and do not decide it. d_K = 0 is not excluded. Nothing follows for the density of 2s in K or for Dekking's conjecture.

**Status.** Everything is proved here from the inputs in §1.4. Computer-assisted is only the constant 1.709 after Theorem 2.

*Version 1 (Theorems 1 to 3, Proposition 4, §§2 to 6).* Two independent readers besides the writer, one of an earlier write-up and one of the whole text of version 1, rebuilt the proofs and found no gap. The statements and proofs are unchanged.

*Version 2 (Theorems 5, 7, 9, Propositions 6, 8, §§7 to 10).* Theorem 5, Proposition 6 and Theorem 7 are from a second write-up. An independent reader rebuilt their proofs, found no gap, and added (a) and (b) of Theorem 5 and the remark on existence in §8.2. Proposition 8 under (E1), and (1.11) in a more general form, are from the same write-up and were each rebuilt by an independent reader; the proof of Proposition 8 by single heights is due to its reader, and so is (E3). The writer of this note rebuilt all proofs again. New in this text are: (9.5) with its proof, and with it the constant 2 in (E2); the proof that a maximising law exists in Theorem 9; the proof of (7.1). The additions of the readers, and these new parts, had no other reader before the writer of this note finished. A further blind reader then read all text that is new in version 2, rebuilt the proofs in §§7 to 10 line by line, these new parts among them, compared the main inputs with the notes they are quoted from, and tested finite cases of (7.1), (7.2), (9.2) to (9.5) and of the inequality behind (10.2) with a separate program. This reader read §§4 to 6 and the counting proof of Theorem 1, but did not rebuild them. No gap was found. The repairs asked for, to the description of the entropy in the summaries, to notation and to wording, are applied.

`check.sh` tests identities on small cases; no proof depends on it.

**Disclosure.** Developed with the assistance of AI research tools, directed by the author. For the checking of the proofs see the status above.

---

## 1. Results

### 1.1 Setting

**The sequence.** K = K₁K₂… starts with 1, and its j-th run has length K_j. Cut i ≥ 0 is the place before K_{i+1}, and P(i) = K₁ + … + K_i. Run number i + 1 starts at the cut P(i) and has the letter 1 + (i mod 2). L(K) is the set of factors of K. K contains no 111, so three consecutive letters add up to at least 4.

**The hull.** X_K is the set of two-sided sequences all of whose factors are in L(K). It is compact and invariant under the shift S. Every factor of a point of X_K occurs in K at arbitrarily late cuts [FM, §1.1]. X ⊃ X_K is the set of the sequences all of whose factors are smooth; X_K = X if and only if K contains every smooth word. C exchanges the letters 1 and 2.

**Derivative and expansions.** For x in B = {x : x₋₁ ≠ x₀}, the set of *run starts*, let Dx be the sequence of its run lengths, where the run that starts at place 0 gets the number 0. D maps B ∩ X_K continuously into X_K. E_c(y) is the sequence with run lengths y_j, j ∈ ℤ, whose run number 0 starts at place 0 and has the letter c. So D(E_c(y)) = y.

**Strings.** For y ∈ X_K and k ≥ 1 let F_k(y) be the set of the strings c = c₁…c_k over {1, 2} for which

  E_{c_k}(… E_{c₂}(E_{c₁}(y)) …) ∈ X_K.

Put m_k = max |F_k(y)| over y ∈ X_K. The *string of length k at the cut i* of K is c₁…c_k with c_t = 1 + (P^{t−1}(i) mod 2). These are the letters of the first runs in the successive expansions of K_{i+1}. Let κ_k be the number of strings of length k that occur at cuts of K. (These are the parity columns of [FM, §5].)

**Laws.** A *law* is a shift-invariant probability on X_K. Its *mean letter* is b(μ) = 1 + μ[2]. For a law μ let D̂μ be the law of Dx, where x is drawn from μ(·|B). It is again a law, ergodic if μ is, and

  μ(B) = 1/b(D̂μ),  (1.1)

because the run at a run start x has (Dx)₀ letters. **[Change of law]** μ is the law of a uniform site, and D̂μ belongs to a uniform run start. A law with D̂μ = μ is called *fixed*. Put

  J(μ) = H(x₀ | Dx), x drawn from μ(·|B).

Entropies are in bits. So J(μ) ≤ 1.

**Laws on laws.** Let 𝓔 be the set of ergodic laws on X_K. For a Borel probability α on 𝓔 and ξ drawn from α put

  F(α) = α{ξ : C_*ξ = ξ}, G(α) = H(ξ | D̂ξ).

By (In2) below at most two laws of 𝓔 have the same image under D̂. So G(α), a mean of entropies of laws on at most two points, makes sense also if α has no atoms. α is *stationary* if D̂_*α = α. The *mixture* of α is the law λ = ∫ξ dα(ξ), and α is the *component law* of λ. TV is the largest difference of the masses of one event.

### 1.2 Statements

**Theorem 1.** *The limit h of (1/k)·log₂ κ_k exists, and*

  h = lim_k (1/k)·log₂ m_k = inf_{k≥1} (1/k)·log₂ m_k.  (1.2)

**Theorem 2 (no hypothesis).** *Let α be a Borel probability on 𝓔, and let α_i be the image of α under D̂ⁱ.*
- (a) *For every k ≥ 1*

  Σ_{0≤i<k} (F(α_i) + G(α_i)) ≤ log₂ m_k.  (1.3)

 *If λ_i is the mixture of α_i, then 1 − TV(λ_i, C_*λ_i) ≤ F(α_i) + G(α_i). So if α is stationary with the mixture λ,*

  1 − TV(λ, C_*λ) ≤ F(α) + G(α) ≤ h.  (1.4)

- (b) *If α is stationary, then F(α) + G(α) ≤ d_K·∫ log₂ b(ξ) dα(ξ).*

The λ_i in (a) are mixtures of images with unchanged weights. They need not be the laws D̂ⁱλ, because D̂ changes the weights of components with different mean letters.

*Meaning of (b).* As b(ξ) ≤ 5/3, d_K ≥ 1.356·(F(α) + G(α)) for every stationary α. With the computer-assisted bound b(ξ) ≤ 1.500075 of [BD, Lemma 3] the constant is 1.709. So a stationary α with F(α) + G(α) > 0 would give d_K > 0. None is known. Without a further hypothesis we do not even know that a stationary α exists; an ergodic law that returns to itself under D̂ gives one.

**Theorem 3 (uniform frequency).** *Suppose that the letter 2 has a uniform frequency in the factors of K. Equivalently, all laws on X_K have the same mean letter b. Then*

  d_K·log₂ b = h = max{J(μ) : D̂μ = μ} = max{F(α) + G(α) : α stationary},  (1.5)

*and both maxima are attained. If μ has the component law α, then J(μ) = F(α) + G(α), and μ is fixed if and only if α is stationary.*

*What it says.* The hypothesis is open. By [FM, Theorem 8] it decides whether K is morphic (the image, letter by letter, of a sequence generated by a substitution on a finite alphabet). If b ≠ 3/2, then K is morphic, d_K = 0, and all terms of (1.5) are 0. If b = 3/2, then K is not morphic, and with γ = log 2/log(3/2) = 1.7095… the formula is

  d_K = γ·max{J(μ) : D̂μ = μ}.

So d_K = 0 if and only if in every fixed law the letter of a run is a function of the run lengths. This cannot help to decide whether K is morphic: the hypothesis decides it.

*Dekking's conjecture.* Without any hypothesis, h = 1 if and only if K contains every smooth word. If K omits one, [OM, Lemma 7.5(a)] gives an H with h ≤ H^{−1}·log₂(2^H − 1) < 1. If K omits none, all records of §1.3 occur and h = 1; moreover Dekking's measure ν is a law on X_K with D̂ν = ν and J(ν) = 1 [IG, Theorem 2.5(a) and its proof]. So a fixed law with J > 0 is necessary for the conjecture. We cannot show that one exists.

**Proposition 4 (laws that attain h).** *Let α be stationary.*
- (a) *The atoms of α lie on cycles of D̂, with equal masses on each cycle. The part of α on the atoms and the part without atoms, each divided by its mass, are stationary. If F(α) + G(α) = h, each part of positive mass also attains h.*
- (b) *If K omits a smooth word, then F(α) ≤ 1/2. If moreover h > 1/2 and F(α) + G(α) = h, then α has no atoms, and G(α) ≥ h − 1/2 > 0.*

So, by Theorem 3, if 2 has a uniform frequency, K omits a smooth word and h > 1/2, then a fixed law μ with J(μ) = h has uncountably many ergodic components, and none has positive mass. This restricts a counterexample to Dekking's conjecture; it does not exclude one.

**Laws on all laws (version 2).** Let 𝓟 be the space of all laws on X_K, ergodic or not, with the weak topology. It is compact, and D̂ is continuous on it (§7.1). For a Borel probability ρ on 𝓟 draw μ from ρ and toss a fair coin I ∈ {0, 1}. Show V = μ if I = 0 and V = C_*μ if I = 1. Put

  U(ρ) = H(I | V), Λ(ρ) = ∫ log₂ b(μ) dρ(μ).  (1.6)

**[Law:** a law μ from ρ, then a coin that is fair by construction; no site is drawn.**]** So 0 ≤ U(ρ) ≤ 1. U(ρ) = 1 if and only if C_*ρ = ρ, and U(ρ) = 0 if and only if ρ and C_*ρ are mutually singular. (In other words, 1 − U(ρ) is the Jensen–Shannon divergence of ρ and C_*ρ.) ρ is *stationary* if D̂_*ρ = ρ. For ρ carried by 𝓔 this is the old definition, and U(ρ) = F(ρ) + G(ρ), see (7.3).

*Two meanings.* A fixed law μ, D̂μ = μ, gives the stationary ρ = δ_μ. But we do not know that the component law of a fixed law is stationary, because D̂ changes the weights of components with different mean letters. For a fixed μ, U(δ_μ) is 1 or 0, according as C_*μ = μ or not. It is not J(μ).

For an ergodic η ∈ 𝓔, k ≥ 1 and s ≥ 0 let 𝓔_k(η) be the set of the ξ ∈ 𝓔 with D̂^kξ = η. By (In2) it has at most 2^k elements. Put

  N_k(ξ) = #{0 ≤ i < k : C_*D̂ⁱξ = D̂ⁱξ}, Π_k(ξ) = ∏_{i=1}^k b(D̂ⁱξ),
  A_k(η, s) = Σ_{ξ∈𝓔_k(η)} 2^{N_k(ξ)}·Π_k(ξ)^{−s}, a_k(s) = sup_{η∈𝓔} A_k(η, s).

Let f be the limit of §1.3, with natural logarithms: f(0) = h·log 2 and f(d_K) = 0.

**Theorem 5 (the exponent without a common mean letter; no hypothesis).** *For every s ≥ 0*

  f(s)/log 2 = max{U(ρ) − s·Λ(ρ) : ρ a stationary probability on 𝓟},  (1.7)

*and the maximum is attained. So*

  h = max U(ρ), d_K = max U(ρ)/Λ(ρ),  (1.8)

*over the stationary probabilities ρ on 𝓟, and both maxima are attained. In particular:*
- (a) *d_K > 0 if and only if some stationary ρ on 𝓟 is not singular to C_*ρ;*
- (b) *K contains every smooth word if and only if some stationary ρ on 𝓟 satisfies C_*ρ = ρ.*

*Moreover, for all k ≥ 1 and s ≥ 0,*

  2^{k·f(s)/log 2} ≤ a_k(s) ≤ 10^s·Z_k(s), *so f(s)/log 2 = lim_k (1/k)·log₂ a_k(s) = inf_k (1/k)·log₂ a_k(s).*  (1.9)

*What is unconditional here, and what is not.* The maximum in (1.7) runs over laws on the space of **all** laws, and this needs no hypothesis. A maximising ρ may give positive mass to laws that are not ergodic. It is **open** whether the maximum is attained by a ρ on 𝓔, whether the supremum over such ρ is d_K, and even whether a stationary ρ on 𝓔 exists. A maximising ρ is chosen on the hull and has no known relation to the rows or prefixes of K.

**Proposition 6 (what a maximising law pays).** *Let d_K > 0, and let ρ be stationary on 𝓟 with U(ρ) = d_K·Λ(ρ). Draw μ from ρ, and then a uniform k-start of μ (§3). Let α_k be the law of the ergodic component of this k-start. Let Δ_k be the mean over μ of the relative entropy, in bits, of the component law at a uniform k-start of μ with respect to the component law of μ.*
- (a) *D̂_*α_k = α_{k−1}, U(α_k) ≥ U(ρ), and d_K·Δ_k ≤ log₂ a_k(d_K) = o(k).*
- (b) *The maximum of U/Λ is attained by a stationary probability on 𝓔 if and only if for some maximising ρ some weak limit of the averages (1/n)·Σ_{1≤j≤n} α_j gives 𝓔 positive mass.*
- (c) *It is enough that, for one maximising ρ, Δ_j is bounded on a set of j of positive upper density, or that ρ gives positive mass to the set of laws with finitely many ergodic components.*

So if d_K > 0 and the maximum is not attained on 𝓔, then for every maximising ρ we have Δ_k = o(k), but for every κ the set of k with Δ_k ≤ κ has density 0. We cannot exclude this case.

**Theorem 7 (attainment on ergodic laws; conditional).** *Suppose:*

> **(M)** *If μ is a weak limit of laws in 𝓔, then almost all ergodic components of μ have the mean letter b(μ).*

*Then for every s ≥ 0 the maximum in (1.7) is attained by a stationary probability on 𝓔. In particular such a probability exists, and*

  d_K = max{(F(α) + G(α))/∫ log₂ b(ξ) dα(ξ) : α a stationary probability on 𝓔}.  (1.10)

The number b(μ) in (M) may depend on μ. A uniform frequency of the letter 2 implies (M); then (1.10) is a part of Theorem 3. **(M) is not proved.** It follows from a rate for the cancellation at one cut. For a string w over {1, 2} let ℓ₀ℓ₁ℓ₂… be the row that arises from a letter 2 by |w| expansions with the first letters w, and put

  r(w) = Σ_i(−1)^iℓ_i/Σ_iℓ_i, e_m = max_{|w|=m} |r(w) + r(Cw)|.

These are the numbers e_m of [LC, §9].

**Proposition 8 (a condition on e_m).** *(M) holds, also for weak limits of ergodic laws on X in place of X_K, if one of the following holds:*
- (E1) *Σ_{i≥0} (Σ_{2^i≤m<2^{i+1}} e_m)² < ∞;*
- (E2) *e_m ≤ c/m for all large m, with a constant c < 2;*
- (E3) *Σ e_m² < ∞, and (CR): there is an R such that, for all n and all first letters x, the n-fold expansion of a 2 with first letters x is at most R times as long as the one with first letters Cx.*

**None of (E1), (E2), (E3) is proved. It is not even known whether e_m → 0** [LC, §9.5]. They are worst-case statements on all first letters. (E1) holds for instance if e_m = O(1/(m·log m)).

**Theorem 9 (subshifts; no hypothesis).** *Let 𝓢 be the compact space of the nonempty closed shift-invariant subsets of X_K, with the Hausdorff metric. For Z ∈ 𝓢 let DZ = {Dx : x ∈ Z ∩ B} ∈ 𝓢, and for a probability λ on 𝓢 define U(λ) as in (1.6), with a random set Z in place of μ. Then*

  h = max{U(λ) : λ a probability on 𝓢 with D_*λ = λ}.  (1.11)

*So d_K = 0 if and only if every D-stationary probability λ on 𝓢 is singular to C_*λ.*

Here no mean letter occurs, because a subshift carries no weights. The price is that (1.11) gives h and not d_K. **[Law:** a random subshift; no site and no point is drawn.**]** As a check: DX_K = X_K, since F₁(y) is not empty for y ∈ X_K. So δ_{X_K} is stationary, and (1.11) contains the known fact that K contains every smooth word if CX_K = X_K.

### 1.3 Records

We recall the coding of [CE, §§1.1, 2]. For a word w over {1, 2} and e ∈ {1, 2} let J_e(w) consist of one letter, different from the next one, then runs of lengths w₁, …, w_{|w|} with alternating letters, the last run having the letter 3 − e, and then the letter e. Put J_e(ε) = (3−e)e. A *record* of depth k is a word p = e_k…e₂e₁, and M(p) = J_{e_k}(… J_{e₁}(ε) …). New letters are added on the left. Put Y(p) = |M(p)| + 4. 𝓡_k is the set of records p of depth k with M(p) ∈ L(K). For s ≥ 0 let Z_k(s) = Σ_{p∈𝓡_k} Y(p)^{−s} and f(s) = lim_k (1/k)·log Z_k(s). The limit exists, and f(d_K) = 0 [CE, Theorem 1, §4.1].

For a cut g ≥ 2 let I₀(g) be the empty block at g, and let I_{t+1}(g) be the block of K that consists of the runs whose lengths are the letters of I_t(g), and one letter more on each side. K carries on I_k(g) a word M(p) with p ∈ 𝓡_k, called the *record at g*. For k ≥ 1 every occurrence of M(p), |p| = k, is a block I_k(g) with g ≥ 2, except the word 12 at the start of K.

### 1.4 Inputs

- **(In1)** [OM, Lemma 3.1(a), (c)]: D(B ∩ X_K) ⊂ X_K, and D̂ maps 𝓔 into 𝓔.
- **(In2)** [IG, Lemmas 2.1 and 2.2]. Let ξ be an ergodic shift-invariant probability on X, and draw x from ξ(·|B). If C_*ξ = ξ, then x₀ is fair and independent of Dx. If C_*ξ ≠ ξ, then x₀ is almost surely a function of Dx. An ergodic ξ′ on X with D̂ξ′ = D̂ξ is ξ or C_*ξ. And C_*ξ = ξ if and only if D̂ξ does not have the eigenvalue −1. (An ergodic law η has the eigenvalue −1 if there is a measurable f with values ±1 and f∘S = −f η-almost surely.)
- **(In3)** [CE, (2.1), Lemmas 2.1(ii), 2.2, 2.3, §4.1]: the facts on records just recalled; the block of M(e_{j+k}…e₁) comes, k steps earlier, from one of M(e_j…e₁); 4(4/3)^k ≤ Y(p) for |p| = k.
- **(In4)** [FM, Lemma 5.1 and its proof]: there is a bijection ρ_k from the strings of length k onto the records of depth k such that the record at each cut g ≥ 2 is ρ_k(string at g). And #𝓡_k ≤ κ_k ≤ #𝓡_k + 2.
- **(In5)** [OM, Corollary 0.3, Theorem C(b)]: if K omits a smooth word and ξ ∈ 𝓔, then ξ or D̂ξ has the eigenvalue −1. Only for Proposition 4(b).
- [FM, Theorem 8, Corollary 5] only for the text after Theorem 3.
- **(In6)** [FM, (In6)], [IG, §1.1]: D(B ∩ X) ⊂ X. If ξ is an ergodic law on X, so is D̂ξ. No point of X contains 111 or 222. Used from §7 on.
- **(In7)** [LC, (2.2), Lemma 1, (9.1), Lemma 7(a)]: the facts on expansions of a 2 that are listed in (9.2). Only for Proposition 8.

## 2. Strings, and the proof of Theorem 1

**Lemma 2.1.** *Let y ∈ X_K and let c be a string of length k. Then c ∈ F_k(y) if and only if for every r there are arbitrarily late cuts i of K with the string c at which K reads y_{−r}…y_{r−1} (the cut being before y₀).*

*Proof.* If there are such cuts for every r, K reads around P^k(i) the k-fold expansion of y_{−r}…y_{r−1} with the letters c. Its two sides grow with r. So all factors of the expansion of y are in L(K), and c ∈ F_k(y).

Let c ∈ F_k(y), and let x be the expansion of y with the letters c. A long block of x around place 0 occurs in K at arbitrarily late places. Let j be the cut there that corresponds to place 0. As x₋₁ ≠ x₀, a run of K starts at j. So j = P(j₁), and c_k = 1 + (j₁ mod 2). Around j₁, K reads the lengths of the complete runs, a long block of Dx. After k steps we have a late cut i with the string c, and around it a long block of D^kx = y. ∎

**Moving by one letter.** Let c ∈ F_k(y), and let n_t be the length of the t-fold expansion of the letter y₀ with the letters c; n₀ = 1. The expansion of y₁ in the t-th sequence starts n_t places after that of y₀, and n_{t−1} runs lie between. So its first letter is c′_t = c_t if n_{t−1} is even, and c′_t = 3 − c_t otherwise. Here n_{t−1} depends on y₀ and c₁, …, c_{t−1} only. So

  τ_y : c ↦ c′ is a bijection of {1, 2}^k with τ_y(F_k(y)) = F_k(Sy).  (2.1)

For fixed c the set {y ∈ X_K : c ∈ F_k(y)} is closed, because expansion with fixed letters is continuous. So Y_k = {y ∈ X_K : |F_k(y)| = m_k} is closed, not empty, and shift invariant. Also F_k(y) is not empty: among the strings at late cuts where K reads y_{−r}…y_{r−1}, one serves for infinitely many r.

**Lemma 2.2.** *Let c ∈ F_k(y), and let ℓ_j be the length of the k-fold expansion of the letter y_j, in the expansion of y with the letters c. Then ρ_k(c) ∈ 𝓡_k and Y(ρ_k(c)) ≤ 4 + ℓ₋₃ + ℓ₋₂ + ℓ₋₁ + ℓ₀ + ℓ₁ + ℓ₂.*

*Proof.* By Lemma 2.1 c occurs at a late cut g at which K reads y₋₃…y₂. The record there is ρ_k(c). Let r_t be the right end of I_t(g), so r₀ = g and r_{t+1} = P(r_t) + 1. Then P^t(g+3) − r_t ≥ 3 for all t: this holds for t = 0, and if it holds for t, then P^{t+1}(g+3) − r_{t+1} is a sum of at least 3 consecutive letters, minus 1, so it is at least 3. The left end is the same. So I_k(g) lies between the cuts P^k(g−3) and P^k(g+3). ∎

**Proof of Theorem 1.** By (In4) κ_k and #𝓡_k differ by at most 2, and (1/k)·log₂ #𝓡_k converges, to f(0)/log 2. So h exists.

*m_k ≤ κ_k.* Take y with |F_k(y)| = m_k. By Lemma 2.1 all its strings occur in K. So limsup (1/k)·log₂ m_k ≤ h.

*h ≤ (1/k)·log₂ m_k for each k.* Fix k. **Claim:** *there is an r such that, for every word w of length 2r, at most m_k strings of length k occur at the cuts i ≥ r of K at which K reads w around i.* Otherwise there are for every r a word w_r and m_k + 1 different strings at such cuts. Along a subsequence of r these strings are the same, and the centred words w_r converge to some y ∈ X_K. By Lemma 2.1 all m_k + 1 strings are in F_k(y), a contradiction.

By (In3) there is a j₀ with |M(v)| ≥ 2r for all records v of depth j ≥ j₀. Let v ∈ 𝓡_j, j ≥ j₀, and mark the place in M(v) after its first r letters. Let q be a record of depth k with qv ∈ 𝓡, and take an occurrence of M(qv) in K. By (In3) it comes from an occurrence of M(v). Let i be the marked cut there. Then i ≥ r, and K reads around i a word of length 2r that depends only on v. So for given v at most m_k strings occur at i. *The string at i determines q.* Its first letter is that of the run which expands the letter of M(v) after the mark. As runs alternate, this gives the last letter e of the block M(ev), so M(ev) and the place of P(i) in it. The second letter gives the next step, and so on. So v has at most m_k continuations q.

By (In3) qv ∈ 𝓡 implies v ∈ 𝓡. So #𝓡_{j+k} ≤ m_k·#𝓡_j for j ≥ j₀. Repeated for j₀, j₀ + k, j₀ + 2k, …, this gives h ≤ (1/k)·log₂ m_k. ∎

## 3. Proof of Theorem 2

**k-starts.** Put B₀ = X_K and B_k = {x ∈ B ∩ X_K : Dx ∈ B_{k−1}}. For x ∈ B_k let c(x) = c₁…c_k be the string with c_k = x₀, c_{k−1} = (Dx)₀, …, c₁ = (D^{k−1}x)₀. Then x is the expansion of y = D^kx with the letters c(x). So

  c(x) ∈ F_k(D^kx), and x is determined by D^kx and c(x).  (3.1)

Let ξ ∈ 𝓔 and ξ_i = D̂ⁱξ. For x drawn from ξ(·|B), Dx has the law ξ₁. The condition x ∈ B_k is, inside B, the condition Dx ∈ B_{k−1}. So for x drawn from ξ(·|B_k), Dx has the law ξ₁(·|B_{k−1}). By induction Dⁱx has the law ξ_i(·|B_{k−i}), and D^kx has the law ξ_k. By (1.1) also ξ(B_k) = ξ(B)·ξ₁(B_{k−1}) = ∏_{i=1}^k 1/b(ξ_i).

**The experiment.** Draw ξ from α, and then x from ξ(·|B_k). **[Law:** a component from α, then a uniform k-start of it; not a uniform k-start under the mixture of α, if the mean letters differ.**]** Let y = D^kx, c = c(x) and η = ξ_k. We show

  H(c | y) = Σ_{0≤i<k} (F(α_i) + G(α_i)).  (3.2)

*The components can be read off.* For almost every point z of an ergodic law the frequencies of all words in z give back the law; call it e(z). So η = e(y) almost surely. The law ξ(·|B_k) has a density with respect to ξ, so also ξ = e(x) almost surely. By (3.1) ξ is then a function of (y, c).

*Conditional independence.* Given ξ, y has the law η, a function of ξ. So ξ and y are independent given η, and H(ξ | y) = H(ξ | η).

*Chain rule.* Given y there are finitely many values of c, and so of ξ. Hence H(c | y) = H(c, ξ | y) = H(ξ | η) + H(c | ξ, y).

*First term.* ξ_{i+2}, …, ξ_k are functions of ξ_{i+1}. So H(ξ | ξ_k) = Σ_{0≤i<k} H(ξ_i | ξ_{i+1}) = Σ_{0≤i<k} G(α_i).

*Second term.* Fix ξ. Given D^kx, we learn the letters (D^{k−1}x)₀, …, (Dx)₀, x₀ in this order. When (Dⁱx)₀ is learnt, D^{i+1}x is known. Dⁱx has the law ξ_i(·|B) under the condition D^{i+1}x ∈ B_{k−i−1}, which is on D^{i+1}x only. So by (In2) this letter has the entropy 1 if C_*ξ_i = ξ_i, and 0 otherwise. The mean of the sum is Σ F(α_i). This proves (3.2).

**(a)** Given y, c lies in F_k(y), which has at most m_k elements. So (3.2) gives (1.3). If α is stationary, all α_i are α. Divide by k and use Theorem 1.

*The overlap.* Let λ be the mixture of any α on 𝓔. 1 − TV(λ, C_*λ) is the total mass of the minimum of λ and C_*λ. The map e sends λ to α and C_*λ to C_*α, and "draw a point from ξ" sends α to λ and C_*α to C_*λ. Neither increases TV, so TV(λ, C_*λ) = TV(α, C_*α). As D̂(C_*ξ) = D̂ξ, α and C_*α have the same image under D̂, and the overlap can be computed for each value of D̂ξ. If ξ is the only law of positive conditional probability there, the overlap is 1 if C_*ξ = ξ and 0 otherwise. If ξ and C_*ξ ≠ ξ have the conditional probabilities t and 1 − t, it is 2·min(t, 1−t), at most the binary entropy of t, which is concave and has the same values at 0, 1/2 and 1. The mean is at most F(α) + G(α). ∎

**(b)** Let s ≥ 0. By Lemma 2.2 the numbers Y(ρ_k(c))^{−s}/Z_k(s) are weights of total mass at most 1 on the possible strings c. An entropy is at most the mean of −log₂ of such weights. Hence

  H(c | y) ≤ s·E log₂ Y(ρ_k(c)) + log₂ Z_k(s).  (3.3)

*The mean of Y.* Fix ξ. The k-starts of x correspond to the letters of D^kx: from x ∈ B_k the next k-start is reached after ℓ₀ places, where ℓ_j is as in Lemma 2.2. The map from a k-start to the next one preserves ξ(·|B_k). So all ℓ_j have the same mean, which by Kac's formula is 1/ξ(B_k) = ∏_{i=1}^k b(ξ_i). By Lemma 2.2 the mean of Y(ρ_k(c)) given ξ is at most 4 + 6∏b(ξ_i) ≤ 10·∏_{i=1}^k b(ξ_i). As log₂ is concave and α is stationary,

  E log₂ Y(ρ_k(c)) ≤ log₂ 10 + k·∫ log₂ b(ξ) dα(ξ).

Put s = d_K. Then log₂ Z_k(d_K) = o(k), because f(d_K) = 0. By (3.2) the left side of (3.3) is k·(F(α) + G(α)). Divide by k and let k → ∞. ∎

## 4. Proof of Theorem 3

*The hypothesis.* If the share of 2s in the factors of K of length n tends to φ uniformly, then μ[2] = φ for every law. The converse is in [CE, proof of Theorem 6(a)]. **[Change of law:** between the worst factor of K and a uniform site under a law, by compactness.**]** From now on all laws on X_K have the mean letter b.

**The exponent.** Let ep and p be records in 𝓡. Then Y(ep) = Y(p) + 2 + #₂(M(p)) [CE, (2.1)]. M(p) is a factor of K, and its length tends to infinity uniformly in the depth. So Y(ep)/Y(p) → b uniformly as the depth grows, and log Y(p) = k·log b + o(k) uniformly for p ∈ 𝓡_k. Hence f(s) = h·log 2 − s·log b, and its zero is d_K = h/log₂ b.

**Lemma 4.1.** *Under the hypothesis:*
- (a) *D̂ is continuous and affine on the compact convex set of laws. J is concave and upper semicontinuous on it.*
- (b) *If μ has the component law α, then D̂μ has the component law D̂_*α, and J(μ) = F(α) + G(α).*
- (c) *For k ≥ 1 and x drawn from μ(·|B_k),*

  H(c(x) | D^kx) = Σ_{0≤i<k} J(D̂ⁱμ).  (4.1)

*Proof.* (a) By (1.1) μ(B) = 1/b for every law. So D̂μ is the image of b·μ restricted to B under D. B is open and closed and D is continuous on B ∩ X_K, so D̂ is continuous and affine. Let J_r(μ) be the entropy of x₀ given (Dx)₋ᵣ, …, (Dx)ᵣ, for x drawn from μ(·|B). The joint law of these letters is continuous and affine in μ, and conditional entropy is continuous and concave in a joint law on a finite set. So J_r is continuous and concave, and J = inf_r J_r.

(b), (c) By affinity D̂μ = ∫D̂ξ dα(ξ), and the D̂ξ are ergodic. In the experiment of §3 now ξ(B_k) = b^{−k} for all ξ. So the point x there has the law ∫ξ(·|B_k)dα = b^k·μ(· ∩ B_k) = μ(·|B_k). For k = 1, (3.2) is J(μ) = F(α) + G(α). For general k, (3.2) and this formula for the laws D̂ⁱμ give (4.1). ∎

**Upper bound.** Let μ be fixed, with the component law α. By Lemma 4.1(b) α is stationary, since component laws are unique, and J(μ) = F(α) + G(α) ≤ h by (1.4). Conversely, the mixture of a stationary α is fixed. So the two maxima in (1.5) are over the same numbers.

**Lemma 4.2.** *For every k there is a law μ_k with Σ_{0≤i<k} J(D̂ⁱμ_k) = log₂ m_k.*

*Proof.* Y_k is closed, not empty and shift invariant. So it carries a law η. Draw y from η and c uniformly from F_k(y). By (2.1) the joint law is preserved by (y, c) ↦ (Sy, τ_y(c)). Let x be the expansion of y with the letters c. It lies in B_k, and by (3.1) (y, c) ↦ x is one-to-one. The map (y, c) ↦ (Sy, τ_y(c)) becomes the passage from x to the next k-start. So the law θ of x is invariant under the first return map to B_k. Let μ_k be the tower over θ: give x a weight proportional to its return time n(x) ≤ 2^k, and then move the origin to a uniform place among 0, …, n(x) − 1. This is a law on X_K, and μ_k(·|B_k) = θ. **[Change of law:** a k-start under θ, a site under μ_k; conditioning on B_k leads back.**]** For x drawn from θ, c(x) is uniform on F_k(D^kx), which has m_k elements. So H(c(x) | D^kx) = log₂ m_k, and (4.1) applies. ∎

**The maximum is attained.** Let λ_k = (1/k)·Σ_{0≤i<k} D̂ⁱμ_k. As J is concave, Lemma 4.2 and Theorem 1 give J(λ_k) ≥ (1/k)·log₂ m_k ≥ h. Let μ be a limit of the λ_k along a subsequence. As D̂λ_k − λ_k = (D̂^kμ_k − μ_k)/k and D̂ is continuous, D̂μ = μ. By upper semicontinuity J(μ) ≥ h, and by the upper bound J(μ) = h. ∎

**A consequence for K.** *Under the hypothesis let d_K = 0. Then every row average λ of K is singular to C_*λ.* Here a row average is a limit law as in [LL, §1.2]: first a uniform row among many consecutive rows of the self-reading of K, then a uniform cut of this row. By [LL, (1.2)] such a λ is fixed, so by Lemma 4.1(b) its component law is stationary, and (1.4) gives 1 − TV(λ, C_*λ) ≤ h = d_K·log₂ b = 0.

## 5. Proof of Proposition 4

*(a)* Every atom ξ has α{D̂ξ} ≥ α{ξ}, as α is stationary. Let A be the finite set of the atoms of largest mass m. Then D̂ maps A into A. Two elements of A with the same image would give an atom of mass at least 2m. So D̂ permutes A, and all other laws with an image in A have together the mass 0. So α restricted to A is invariant under D̂_*, and so is the rest of α. Repeat this with the rest. This proves the first two statements.

Let w be the mass of the atomic part α₁ (normalised), and α₂ the normalised rest, 0 < w < 1. The image of α₁ is α₁, which is carried by a countable set, and the image of α₂ is α₂, which gives this set the mass 0. So the law of ξ given D̂ξ under α is that under α₁ if D̂ξ is in this set, and that under α₂ otherwise. Hence G(α) = w·G(α₁) + (1−w)·G(α₂), and the same is true for F. Both values F + G are at most h by (1.4). If their weighted mean is h, both are h.

*(b)* Suppose that C_*ζ = ζ and that ξ = D̂ζ also has C_*ξ = ξ. By (In2) neither ξ nor D̂ξ has the eigenvalue −1. This contradicts (In5). So the events {C_*ζ = ζ} and {C_*(D̂ζ) = D̂ζ} are disjoint under α. By stationarity both have the probability F(α). So F(α) ≤ 1/2.

On atoms G vanishes: by the proof of (a) each atom has only one preimage of positive mass. So if α attains h and has atoms, then h = F(α₁) ≤ 1/2 by (a). For h > 1/2 there are no atoms, and G(α) = h − F(α) ≥ h − 1/2. ∎

## 6. The common mean letter cannot be dropped in (4.1)

This is a test of formulas over {1, 3} in place of {1, 2}; it says nothing about K. All run lengths are odd. So moving by one letter of y exchanges 1 and 3 in the whole string c. Call a string *golden* if it contains neither 131 nor 313. Golden strings stay golden when we move along y, so the construction of Lemma 4.2 works for them.

- For y with the period 1331 there are 16 golden strings of length 5, but for the law built as in Lemma 4.2 the sum in (4.1) is 3.9720 and not log₂ 16 = 4. For the period 1113 and length 6 it is 4.6542 and not 4.7004. Components with different mean letters change their weights under D̂.
- The number of golden strings grows with the rate h = log₂((1+√5)/2) = 0.6942…. The zero of the pressure for the expansions of the letter 3 with golden strings, the analogue of d_K, is 0.6511. It is not h/log₂ 2, where 2 is the mean letter of every law that is invariant under the exchange of 1 and 3.
- If the changes in the string form a stationary Markov chain, the largest quotient G(α)/∫log₂ b dα that we found is 0.6510. It is just below the zero 0.6511; the analogue of Theorem 2(b) says that it cannot be above.

These numbers are numerical (`code/entropy.py`).

## 7. Proof of Theorem 5

### 7.1 The function U, and laws on X

*Laws on X.* For ρ on 𝓟, C_*ρ is a probability on the space 𝓟(X) of all laws on X. For laws on X define B_k, D̂, Π_k and the component law β_μ as for X_K; by (In6) this makes sense. For every law μ on X, ergodic or not, the definition of D̂ gives μ(B_k) = μ(B)·D̂μ(B_{k−1}), and (1.1) holds. So

  μ(B_k) = 1/Π_k(μ), Π_k(μ) = ∏_{i=1}^k b(D̂ⁱμ), and D^kx has the law D̂^kμ if x is drawn from μ(·|B_k).

As in §3, Dx is a point drawn from D̂μ(·|B_{k−1}). C exchanges the letters and does not change run lengths. So CB_k = B_k, D̂(C_*μ) = D̂μ and Π_k(C_*μ) = Π_k(μ).

*Continuity.* B is open and closed, D is continuous on B ∩ X, and μ(B) = 1/b(D̂μ) ≥ 3/5. So D̂ is continuous on 𝓟(X). So is b, with values in [4/3, 5/3]. Hence ρ ↦ Λ(ρ) and ρ ↦ D̂_*ρ are continuous and affine.

*U is concave and upper semicontinuous.* Let w be a continuous function on 𝓟(X) with values in (0, 1). If V is known, w(V) is a guess for the probability of I = 0. By Gibbs' inequality

  U(ρ) ≤ ½∫ −log₂ w(μ) dρ(μ) + ½∫ −log₂(1 − w(C_*μ)) dρ(μ).  (7.1)

The right side is continuous and affine in ρ. *U(ρ) is the infimum of the right sides over w.* Equality holds for the true conditional probability w = p(V). Replace p by the nearest number in [ε, 1−ε]; this changes the right side by a quantity that tends to 0 with ε, because t·log₂(1/ε) ≤ ε·log₂(1/ε) for t ≤ ε. Then approximate this function, in L¹ of the law of V, by continuous functions with values in [ε, 1−ε], where the logarithms are Lipschitz. An infimum of continuous affine functions is concave and upper semicontinuous.

*Kernels.* Let Q be a probability kernel on 𝓟(X), or from 𝓟(X) to another space on which C acts, with Q(C_*μ, ·) = C_*Q(μ, ·). Then

  U(ρQ) ≥ U(ρ), where ρQ = ∫Q(μ, ·) dρ(μ).  (7.2)

*Proof.* Draw μ, I and V as in (1.6), and then V′ from Q(V, ·). Given V, V′ is independent of I. So H(I | V′) ≥ H(I | V, V′) = H(I | V) = U(ρ). Given I = 0, V′ has the law ρQ, and given I = 1 the law C_*(ρQ). So H(I | V′) = U(ρQ). ∎

*On ergodic laws.* For a probability α on 𝓔

  U(α) = F(α) + G(α).  (7.3)

*Proof.* D̂ξ is a function of V, since D̂(C_*ξ) = D̂ξ. By (In2), given D̂ξ, ξ is one of two laws ξ₁ and C_*ξ₁. If C_*ξ₁ = ξ₁, V does not depend on I and the conditional entropy of I is 1; the contribution to G is 0. If C_*ξ₁ ≠ ξ₁ and they have the conditional probabilities t and 1 − t, then V = ξ₁ has the probability t/2 + (1−t)/2 = 1/2, and given V = ξ₁ we have I = 0 with the probability t; for V = C_*ξ₁ it is 1 − t. So I has the conditional entropy of a coin with the probability t. This is the contribution to G. ∎ (Here ergodicity is used. For laws that are not ergodic D̂μ need not determine the pair {μ, C_*μ}.)

### 7.2 The inequality for k steps

Let α be a probability on 𝓔, not necessarily stationary, and α_i its image under D̂ⁱ. **For all k ≥ 1 and s ≥ 0**

  Σ_{0≤i<k} U(α_i) − s·∫ log₂ Π_k(ξ) dα(ξ) ≤ log₂ a_k(s).  (7.4)

*For η ∈ 𝓔 with A_k(η, s) > 0 let α be the law on 𝓔_k(η) with weights proportional to 2^{N_k(ξ)}Π_k(ξ)^{−s}. Then the left side is log₂ A_k(η, s).*

*Proof.* By (7.3) and the proof of (3.2) the sum is H(ξ | D̂^kξ) + ∫N_k dα. Condition on D̂^kξ = η. For probabilities t_ξ on the finite set 𝓔_k(η) concavity of the logarithm gives

  Σ_ξ t_ξ·log₂(2^{N_k(ξ)}Π_k(ξ)^{−s}/t_ξ) ≤ log₂ A_k(η, s),

with equality if t_ξ is proportional to the weights. Take the mean over η. ∎

**The upper bound in (1.9).** Let A_k(η, s) > 0 and take α as in the second statement. In the experiment of §3 **[Law:** ξ from α, then a uniform k-start of ξ**]** (3.2) and (3.3) give

  Σ_{0≤i<k} U(α_i) = H(c | y) ≤ s·E log₂ Y(ρ_k(c)) + log₂ Z_k(s).

The proof of Theorem 2(b) shows that the mean of Y(ρ_k(c)) given ξ is at most 10·Π_k(ξ). As log₂ is concave, E log₂ Y(ρ_k(c)) ≤ log₂ 10 + ∫log₂ Π_k dα. So log₂ A_k(η, s) ≤ s·log₂ 10 + log₂ Z_k(s). ∎

### 7.3 The lower bound in (1.9): one marked place for all continuations

Fix k and s. For v ∈ 𝓡 let T(v) be the set of the records p of depth k with pv ∈ 𝓡, and

  R(v) = Σ_{p∈T(v)} (Y(pv)/Y(v))^{−s}.

**Lemma 7.1.** *limsup_{j→∞} max_{v∈𝓡_j} R(v) ≤ a_k(s).*

*The lemma gives (1.9).* pv ∈ 𝓡 implies v ∈ 𝓡, so Z_{j+k}(s) = Σ_{v∈𝓡_j} Y(v)^{−s}R(v). Let ε > 0. For j ≥ j₁(ε) this is at most (a_k(s) + ε)·Z_j(s). Repeat this for j₁, j₁ + k, j₁ + 2k, …. It follows that f(s)/log 2 ≤ (1/k)·log₂(a_k(s) + ε), and ε → 0 gives the first inequality in (1.9). As (1/k)·log₂ Z_k(s) tends to f(s)/log 2, the rest of (1.9) follows from the upper bound.

*Proof of the lemma.*

*Step 1 (the experiment).* Choose records v_n of increasing depth along which R(v_n) tends to the limsup. As there are finitely many sets of records of depth k, we may assume that T(v_n) = T for all n. Let w = M(v_n), and let W be its length. For p = e_k…e₁ ∈ T the word M(pv_n) arises from w by k expansions, each followed by one more letter on each side. Let m be uniform in {0, …, W − 1}, and consider the cut of w before its letter number m + 1. For p ∈ T let c^p = c^p₁…c^p_k be the string at this cut in M(pv_n): c^p₁ is the letter of the run that expands the letter after the cut, the next cut is the start of this run, and so on. Let y be w with the origin at the cut, continued outside of w by letters 1. **[Law:** a uniform site of the word M(v_n), one site for all p; the word is a worst case.**]** Let θ_n be the joint law of y and of all c^p, p ∈ T.

*Step 2 (different p give different strings at the same cut).* w is given. The letter c^p₁ determines the letters of all runs that expand w, because they alternate, and so the last letter e₁ of M(e₁v_n). So it determines M(e₁v_n) and the next cut in it. In the same way c^p₂ determines e₂, and so on. So c^p determines p.

*Step 3 (the limit).* By §2 the string at the next cut is τ(c^p), where τ is a bijection that depends on the letter y₀ only. So the map Φ(y, (c^p)_p) = (Sy, (τ_{y₀}(c^p))_p) is a homeomorphism, and it takes the situation at m to that at m + 1. Hence the total variation distance of Φ_*θ_n and θ_n is at most 1/W, and a weak limit θ of the θ_n along a subsequence is Φ-invariant. Let x^p be the expansion of y with the letters c^p. A block of radius r of x^p around place 0 is a factor of M(pv_n), and so of K, unless m < r or m > W − r. So θ-almost surely all factors of x^p are in L(K). That is, x^p ∈ X_K for all p, and y = D^kx^p ∈ X_K. By Step 2 the strings c^p, p ∈ T, are θ-almost surely different.

*Step 4 (ergodic components of the joint law).* Let ω be an ergodic component of θ under Φ; what follows holds for almost all of them. Let η be the law of y under ω. η is ergodic, so η ∈ 𝓔. Let p ∈ T. As in the proof of Lemma 4.2, the law of x^p under ω is invariant and ergodic under the passage to the next k-start. So it is ξ_p(·|B_k) for an ergodic law ξ_p ∈ 𝓔, the tower over it. **[Change of law:** a uniform site of w is a k-start of ξ_p; it is not a uniform site of M(pv_n) or of ξ_p.**]** By §3, D^kx^p has the law D̂^kξ_p. So

  D̂^kξ_p = η for all p ∈ T.

This is why the joint law is used: η is the same for all p. The return time from x^p to the next k-start is the length ℓ^p of the k-fold expansion of y₀ with the letters c^p. By Kac's formula its mean under ω is 1/ξ_p(B_k) = Π_k(ξ_p).

*Step 5 (how often a law occurs).* Let ξ ∈ 𝓔_k(η). *For almost every y there is a set of at most 2^{N_k(ξ)} strings, depending on ξ and y only, that contains c^p for all p ∈ T with ξ_p = ξ.* To see this, read the letters of the string from the first to the last, for a point x drawn from ξ(·|B_k) with D^kx = y. When (Dⁱx)₀ is read, D^{i+1}x is known, and Dⁱx has a law that is absolutely continuous with respect to D̂ⁱξ(·|B). If C_*D̂ⁱξ ≠ D̂ⁱξ, the letter is almost surely given by a fixed function of D^{i+1}x, by (In2). This happens k − N_k(ξ) times, and at the other steps there are at most two possibilities. The strings c^p are different for different p. So at most 2^{N_k(ξ)} of the p ∈ T have ξ_p = ξ. Hence

  Σ_{p∈T} Π_k(ξ_p)^{−s} ≤ A_k(η, s) ≤ a_k(s).  (7.5)

*Step 6 (lengths).* All letters of M(pv_n) are descendants of letters of w, except those that come from the added letters. The latter are at most k·2^{k+1} in number. So |M(pv_n)|/W is the mean of ℓ^p under θ_n, up to k·2^{k+1}/W. As ℓ^p is a function of y₀ and c^p, Y(pv_n)/Y(v_n) → ∫ℓ^p dθ. This is the mean over the components ω of Π_k(ξ_p). The function t ↦ t^{−s} is convex on (0, ∞). So

  lim R(v_n) = Σ_{p∈T} (∫ℓ^p dθ)^{−s} ≤ the mean over ω of Σ_{p∈T} Π_k(ξ_p)^{−s} ≤ a_k(s). ∎

### 7.4 A maximising law exists

*There is a stationary ρ on 𝓟 with U(ρ) − s·Λ(ρ) ≥ f(s)/log 2, and it is carried by the closure of 𝓔.* For k ≥ 1 choose η ∈ 𝓔 with log₂ A_k(η, s) ≥ log₂ a_k(s) − 1, let α be the law of the second statement of §7.2, and put σ_k = (1/k)·Σ_{0≤i<k} α_i. As log₂ Π_k(ξ) = Σ_{i=1}^k log₂ b(D̂ⁱξ), we have ∫log₂ Π_k dα = k·Λ(σ_k) + Λ(α_k) − Λ(α₀), and the last difference is at most 1 in absolute value. With (7.4), (1.9) and the concavity of U,

  U(σ_k) − s·Λ(σ_k) ≥ f(s)/log 2 − (1 + s)/k.

The probabilities on 𝓟 form a compact set. Let ρ be a limit along a subsequence. As D̂_*σ_k − σ_k = (α_k − α₀)/k, ρ is stationary. U is upper semicontinuous and Λ is continuous. ∎

### 7.5 No stationary law on 𝓟 has a larger value

*The component at a k-start.* For a law μ on X with the component law β_μ, and x drawn from μ(·|B_k), let Q_k(μ, ·) be the law of the component e(x). (Q_k(μ, ·) is the image of μ(·|B_k) under the Borel map e, so it is a Borel function of μ.) As μ(· ∩ B_k) = ∫ξ(· ∩ B_k) dβ_μ(ξ),

  Q_k(μ, dξ) = (Π_k(μ)/Π_k(ξ))·β_μ(dξ).

**[Change of law:** β_μ is the component law at a uniform site of μ, Q_k(μ, ·) that at a uniform k-start of μ. They differ if the products Π_k(ξ) differ.**]** Given the component ξ, Dx has a law that is absolutely continuous with respect to D̂ξ. So e(Dx) = D̂e(x) almost surely, and Dx is drawn from D̂μ(·|B_{k−1}). Hence for k ≥ 1

  D̂_*Q_k(μ, ·) = Q_{k−1}(D̂μ, ·).  (7.6)

By §7.1, Q_k(C_*μ, ·) = C_*Q_k(μ, ·).

Now let ρ be any stationary probability on 𝓟, and α_k = ∫Q_k(μ, ·) dρ(μ) for k ≥ 0 (not the images α_i of §7.2). These are probabilities on 𝓔. By (7.6) and stationarity D̂_*α_k = α_{k−1} for k ≥ 1. By (7.2) U(α_k) ≥ U(ρ). Let

  Δ_k = ∫ KL(Q_k(μ, ·) ‖ β_μ) dρ(μ) ≥ 0

be the mean relative entropy, in bits. The density of Q_k(μ, ·) is Π_k(μ)/Π_k(ξ), and by stationarity ∫log₂ Π_k(μ) dρ = k·Λ(ρ). So

  ∫ log₂ Π_k(ξ) dα_k(ξ) = k·Λ(ρ) − Δ_k.  (7.7)

Use (7.4) for α_k. Its images under D̂⁰, …, D̂^{k−1} are α_k, …, α₁. We get

  k·(U(ρ) − s·Λ(ρ)) + s·Δ_k + Σ_{1≤j≤k} (U(α_j) − U(ρ)) ≤ log₂ a_k(s).  (7.8)

The second and the third term are not negative. Divide by k and let k → ∞. By (1.9), U(ρ) − s·Λ(ρ) ≤ f(s)/log 2. With §7.4 this proves (1.7). ∎

*The rest of Theorem 5.* s = 0 gives the first formula in (1.8). For s = d_K the maximum in (1.7) is 0, and Λ(ρ) ≥ log₂(4/3) > 0. So U(ρ)/Λ(ρ) ≤ d_K for every stationary ρ, with equality for a maximising one. (a) f is strictly decreasing with the zero d_K ≥ 0 [CE, §4.1], and f(0) = h·log 2. So d_K = 0 if and only if h = 0, and h = max U is positive if and only if some stationary ρ is not singular to C_*ρ. (b) K contains every smooth word if and only if h = 1 (§1.2, after Theorem 3), and U(ρ) = 1 means C_*ρ = ρ. ∎

## 8. When is the maximum attained on ergodic laws?

### 8.1 Proof of Proposition 6

*(a)* The first two statements are in §7.5. For s = d_K and a maximising ρ the first term of (7.8) is 0, and the third is not negative. So d_K·Δ_k ≤ log₂ a_k(d_K), and by (1.9) this is o(k), because f(d_K) = 0.

*(b)* If ρ is a maximising law on 𝓔, then Q_k(ξ, ·) = δ_ξ, so α_j = ρ for all j, and the averages have mass 1 on 𝓔.

Conversely let ρ be maximising, and let ρ′ be a limit of the averages (1/n)Σ_{1≤j≤n}α_j along a subsequence. As D̂_*α_j = α_{j−1}, ρ′ is stationary. *It is maximising.* As U is concave and upper semicontinuous, U(ρ′) ≥ U(ρ). Since log₂ Π_n(ξ) = Σ_{i=1}^n log₂ b(D̂ⁱξ), and the image of α_n under D̂ⁱ is α_{n−i}, (7.7) reads

  Σ_{0≤j<n} Λ(α_j) = n·Λ(ρ) − Δ_n.

By (a), Δ_n = o(n). So Λ(ρ′) = Λ(ρ), and U(ρ′) − d_K·Λ(ρ′) ≥ 0. By (1.7) this is an equality.

*The part on 𝓔.* 𝓔 is a Borel set, and D̂ maps 𝓔 into 𝓔. As ρ′ is stationary, D̂^{−1}(𝓔) and 𝓔 have the same mass, so they are equal up to a ρ′-null set. Hence ρ′ restricted to 𝓔 is invariant under D̂_*, and so is the rest. C exchanges ergodic laws with ergodic laws on X. So V in (1.6) shows whether μ is in 𝓔, and U(ρ′) is the weighted mean of the values of U for the two normalised parts; the same is true for Λ. For both parts U − d_K·Λ ≤ 0, and the weighted mean is 0. So each part of positive mass is maximising. If ρ′(𝓔) > 0, the part on 𝓔 is a maximising law on 𝓔.

*(c)* *First condition.* Let Δ_j ≤ κ for all j in a set of upper density δ > 0. Relative entropy is jointly convex, so KL(α_j ‖ α₀) ≤ Δ_j. As α₀(𝓔) = 1, there are compact sets 𝓠 ⊂ 𝓔 for which ε = 1 − α₀(𝓠) is as small as we like. Let a = 1 − α_j(𝓠). Relative entropy does not increase if we only observe whether the law is in 𝓠. So for ε > 0

  Δ_j ≥ a·log₂(a/ε) + (1−a)·log₂((1−a)/(1−ε)) ≥ a·log₂(1/ε) − 1,

and a = 0 if ε = 0. For small ε this gives a ≤ 1/2 for all j with Δ_j ≤ κ. So along a subsequence the averages in (b) give 𝓠 at least the mass δ/3, and so does a limit, because 𝓠 is closed. Use (b).

*Second condition.* Choose compact sets 𝓠₁ ⊂ 𝓠₂ ⊂ … in 𝓔 whose union has mass 1 under α₀. So β_μ(∪𝓠_i) = 1 for ρ-almost every μ. If μ has finitely many components, all of them are in one 𝓠_i. So for some i the set of the μ with β_μ(𝓠_i) = 1 has a mass δ > 0. As Q_j(μ, ·) has a density with respect to β_μ, α_j(𝓠_i) ≥ δ for all j. Use (b). ∎

*Remark.* For d_K = 0 every stationary probability on 𝓔 has U = 0 by Theorem 2(b). Then the only question is whether one exists.

### 8.2 Proof of Theorem 7

Let s ≥ 0. By §7.4 there is a maximising ρ that is carried by the closure of 𝓔. By (M), for ρ-almost every μ almost all components of μ have the mean letter b(μ). *The rest of the proof uses only this.* As ρ is stationary, the same is true for D̂μ, for ρ-almost every μ.

*D̂ does not change the weights.* Take such a μ. By (7.6) with k = 1 the component law of D̂μ is the image under D̂ of

  Q₁(μ, dξ) = (b(D̂μ)/b(D̂ξ))·β_μ(dξ).

Almost all components of D̂μ have the mean letter b(D̂μ). So b(D̂ξ) = b(D̂μ) for Q₁(μ, ·)-almost every ξ, and hence for β_μ-almost every ξ, as the density is positive. So Q₁(μ, ·) = β_μ, and D̂_*β_μ = β_{D̂μ}.

*The law α = ∫β_μ dρ(μ) on 𝓔.* By the last formula and stationarity of ρ, D̂_*α = ∫β_{D̂μ} dρ(μ) = α. As almost all components of μ have the mean letter b(μ), Λ(α) = Λ(ρ). As β_{C_*μ} = C_*β_μ, (7.2) gives U(α) ≥ U(ρ). So α is stationary, and U(α) − s·Λ(α) ≥ f(s)/log 2. By Theorem 5 this is an equality. For s = d_K, (7.3) gives (1.10). ∎

*Remark (existence only).* If K contains every smooth word, a stationary α on 𝓔 exists without (M). *Proof.* Let ν be Dekking's measure: D̂ν = ν, C_*ν = ν, b(ν) = 3/2. Let α = D̂_*β_ν. By (7.6), β_ν is the image under D̂ of (3/2)·b(D̂ξ)^{−1}β_ν(dξ); so α(dξ) = (2b(ξ)/3)·β_ν(dξ). For a bounded Borel function g, D̂(C_*ξ) = D̂ξ, b(ξ) + b(C_*ξ) = 3 and the invariance of β_ν under C_* give ∫g(D̂ξ) dα(ξ) = ∫g(D̂ξ)·(2b(ξ)/3) dβ_ν(ξ) = ∫g(D̂ξ) dβ_ν(ξ) = ∫g dα. ∎

## 9. Proof of Proposition 8

The proof compares the mean of the letters over nested blocks around a uniform site. It works for all ergodic laws on X at once. *Bias* of a word means (#2 − #1)/length.

### 9.1 Nested blocks

Let x ∈ X. The *ancestor at height 1* of place 0 is the run of x that contains it. It is a letter of x⁽¹⁾ = Dx′, where x′ is x with the origin moved to the start of this run. Repeat this: x⁽ʲ⁾ is a point of X whose letter at place 0 is the ancestor of place 0 of x at height j. Let T_j(x) be the set of all places of x that have the same ancestor at height j as the place 0. These *blocks of height j* divide ℤ into intervals of length at most 2^j. A block of height j + 1 consists of one block of height j, or of two neighbours. Let M_j(x) be the bias of x on T_j(x). M_j(x) depends on a finite window of x, so M_j is continuous on X. **[Change of law:** below x is drawn from a law ξ, that is, place 0 is a uniform site. Its ancestor at height j is not a uniform site under D̂ʲξ: letters with long expansions have a larger weight. E and P below are under ξ, for a uniform site. They are bounded block by block, by shares of the sites inside a given block of x.**]**

*Conditional means.* Let ξ be an ergodic law on X, and let 𝒢_j be the σ-algebra of the events that contain, with x, all points Sⁱx with i ∈ T_j(x). Then M_j is the conditional mean of 2x₀ − 3 given 𝒢_j. Indeed, let g be bounded and 𝒢_j-measurable. By shift invariance

  E[g·M_j] = Σ_i E[1{i ∈ T_j(x)}·|T_j(x)|^{−1}·g(x)·(2x_i − 3)] = Σ_i E[1{−i ∈ T_j(x)}·|T_j(x)|^{−1}·g(x)·(2x₀ − 3)] = E[g·(2x₀ − 3)].

(Put Sⁱx for x; g and |T_j| do not change if i ∈ T_j(x).) The blocks grow with j, so the 𝒢_j decrease. By the reverse martingale theorem M_j converges in L² to a limit M_∞, and the increments M_{j+1} − M_j are orthogonal. We have M_j(Sx) = M_j(x) unless a block of height j starts at place 1. This has the probability ξ(B_j) ≤ (3/4)^j. So M_∞ is shift invariant, hence constant, and it equals the mean of 2x₀ − 3. So for every ergodic law ξ on X, without hypothesis,

  E_ξ|M_j − (2b(ξ) − 3)|² = Σ_{i≥j} E_ξ|M_{i+1} − M_i|² → 0 as j → ∞.  (9.1)

**Lemma 9.1.** *Suppose that there are ε_j → 0 with E_ξ|M_j − (2b(ξ) − 3)|² ≤ ε_j for all ergodic laws ξ on X. Then almost all ergodic components of a weak limit μ of ergodic laws on X have the mean letter b(μ).*

*Proof.* M_j and b are continuous. So E_μ|M_j − (2b(μ) − 3)|² ≤ ε_j. By (9.1), under almost every component ξ of μ, M_j tends to 2b(ξ) − 3 in L²(ξ). So ∫4(b(ξ) − b(μ))² dβ_μ(ξ) = lim_j E_μ|M_j − (2b(μ) − 3)|² = 0. ∎

So we have to bound the sum in (9.1) uniformly in ξ.

### 9.2 Two blocks in one run

*Notation of* [LC]. For first letters y let L_n(y) and S_n(y) be the lengths of the n-fold expansions of a 2 and of a 1, and ψ_n(y) the bias of that of the 2. L_n and S_n depend on the first n − 1 letters of y if n ≥ 1. We use [LC, (2.2), Lemma 1, (9.1), Lemma 7(a)]:

  S_n(1u) = S_{n−1}(u), S_n(2u) = L_{n−1}(u), L_n(2u) = L_{n−1}(u) + L_{n−1}(g₂u), L_n(Cg₂u) = L_n(u),
  |ψ_n(y) − ψ_n(Cy)| ≤ e_{n−1} (n ≥ 1), |ψ_n(iu) − ψ_{n−1}(u)| ≤ e_{n−1} + 2e_{n−2} (n ≥ 2, i = 1, 2).  (9.2)

(g₂ is a bijection on first letters.)

*The ratio at a cut.* Let R_n be the largest value of L_n(y)/L_n(Cy), and

  R̄_n = exp(½·Σ_{0≤a≤n} e_a). Then R_n ≤ R̄_n.  (9.3)

*Proof.* R₀ = R₁ = 1. Let n ≥ 2, |w| = n − 2, and i ∈ {1, 2}. The length of a row is the sum of the letters of the row before, that is, length·(3 + bias)/2. The row of height n − 1 with first letters wi has the bias r(w) if i = 2 and −r(w) if i = 1. So L_n(wi…)/L_n(C(wi)…) is L_{n−1}(w)/L_{n−1}(Cw) times (3 ± r(w))/(3 ∓ r(Cw)). Both numbers in this fraction are at least 2, and they differ by at most e_{n−2}. So |log| of the fraction is at most e_{n−2}/2. ∎

*Two neighbours.* Let a block of height j + 1, j ≥ 1, consist of two blocks of height j. They come from a run 22 or 11 of x⁽ʲ⁾. Let z = z₁…z_j be the letters to the right of the cut between them, in the rows of heights j − 1, …, 0. At this cut the letters on the two sides belong to different runs in every lower row. So the right block is an expansion with first letters z, and the left one, read backwards, one with first letters Cz. Reading backwards does not change length and bias.

- *A run 22.* By (9.2) the two biases differ by at most e_{j−1}.
- *A run 11.* One of the first letters z₁, 3 − z₁ is a 1. We may assume that z₁ = 1; otherwise exchange the sides. We say that the right letter *waits* at height j. Its *wait* l is the number of expansions until it is a letter 2: z = 1^{l−1}2u, 2 ≤ l ≤ j; put l = j + 1 if z = 1^j. The left letter, its *sibling*, has the first letters Cz = 2^{l−1}1Cu, and it is a 2 after one expansion.

*Biases in a run 11, for l ≤ j − 1.* The waiting letter has the bias ψ_{j−l}(u). The sibling has the bias ψ_{j−1}(z′) with z′ = 2^{l−2}1Cu, and Cz′ = 1^{l−2}2u. By (9.2) ψ_{j−1}(z′) and ψ_{j−1}(Cz′) differ by at most e_{j−2}. Remove the first l − 1 letters of Cz′ one after the other. This leads from ψ_{j−1}(Cz′) to ψ_{j−l}(u) and costs at most Σ_{n=j−l+1}^{j−1}(e_{n−1} + 2e_{n−2}). So the two biases differ by at most

  3·Σ_{j−l−1≤a≤j−2} e_a.  (9.4)

*Lengths in a run 11.* Let m_w and m_s be the lengths of the blocks of the waiting letter and of its sibling. For 2 ≤ l ≤ j + 1

  m_w/m_s ≤ R̄_j·exp(−(l − 3)/(2R̄_j)).  (9.5)

*Proof.* As L_{n−1}(u) = L_{n−1}(Cg₂u) ≤ R_{n−1}·L_{n−1}(g₂u), (9.2) gives L_n(2u) ≥ (1 + 1/R_{n−1})·L_{n−1}(u) for all u. Since R_{n−1} ≤ R̄_j and log(1 + t) ≥ t/2 for 0 ≤ t ≤ 1, the factor is at least q = exp(1/(2R̄_j)) if n − 1 ≤ j. First let l ≤ j. Then m_s = L_{j−1}(2^{l−2}1Cu) ≥ q^{l−2}·L_{j−l+1}(1Cu). And m_w = L_{j−l}(u) ≤ L_{j−l+1}(2u) ≤ R̄_j·L_{j−l+1}(1Cu), by the formula for L_n(2u) in (9.2) and by (9.3). Now let l = j + 1. Then m_w = 1 and m_s = L_{j−1}(2^{j−1}) ≥ q^{j−2} = q^{l−3}. ∎

### 9.3 The sum over the heights

Let x be drawn from an ergodic law ξ on X. Let W_j be the event that the ancestor of place 0 at height j waits, and l_j its wait. If a block of height j + 1 consists of two blocks with lengths m₁, m₂ and biases B₁, B₂, the mean of |M_{j+1} − M_j|² over its sites is m₁m₂(B₁ − B₂)²/(m₁ + m₂)². For a run 22 this is at most e_{j−1}²/4. For a run 11 it is at most (B₁ − B₂)² times the share m_w/(m_w + m_s) of the sites in the waiting block, and (B₁ − B₂)² ≤ 4. Let λ_j ≤ j − 1 be any numbers. With (9.4)

  E|M_{j+1} − M_j|² ≤ e_{j−1}²/4 + 9·E[1{W_j, l_j ≤ λ_j}·(Σ_{a∈ran(j)} e_a)²] + 4·P(W_j, l_j > λ_j),  (9.6)

where ran(j) = {a : j − l_j − 1 ≤ a ≤ j − 2} has l_j elements. By (9.5) the last probability is at most R̄_j·exp(−(λ_j − 3)/(2R̄_j)).

*Along one path the sets ran(j) are disjoint.* Suppose that the ancestor waits at height j with the wait l ≤ j − 1. At the heights j − 1, …, j − l + 1 the ancestor of place 0 is a 1 that fills its run, and at height j − l it is a 2 that fills its run. So the next height j′ at which it waits is at most j − l − 1. The elements of ran(j′) are at most j′ − 2 < j − l − 1.

Let j₀ ≥ 4, and sum (9.6) over j ≥ j₀. We choose λ_j ≤ j/2. Then a ≥ j/2 − 1 for a ∈ ran(j). We have to show that each of the three sums tends to 0 as j₀ → ∞, uniformly in ξ. In all three cases Σe_a² < ∞, and this settles the first sum.

*(E1).* Let d_i be the sum of the e_m over the dyadic block 2^i ≤ m < 2^{i+1}, and λ_j = j/2.
- *Second sum.* ran(j) lies in [A, 2A] with A = j/2 − 1 ≥ 1. So it meets at most two dyadic blocks, and the square of its sum is at most twice the sum of the squares of the two partial sums. For one dyadic block the pieces from different j are disjoint, so the sum of the squares is at most d_i². So on every path the second sum is at most 18·Σd_i², over the blocks that meet [j₀/2 − 1, ∞).
- *Third sum.* By the Cauchy–Schwarz inequality Σ_{a≤n}e_a = O(√log n). So R̄_n ≤ exp(O(√log n)), which is smaller than any fixed positive power of n for large n. The bounds R̄_j·exp(−(j/2 − 3)/(2R̄_j)) have a finite sum over j.

*(E2).* Now R̄_n ≤ C₁·n^{c/2}. Choose θ with c/2 < θ < 1, and λ_j = j^θ, which is at most j/2 for large j.
- *Second sum.* By the Cauchy–Schwarz inequality the square is at most l_j·Σ_{a∈ran(j)}e_a², and l_j ≤ j^θ ≤ (2a + 2)^θ. As the sets ran(j) are disjoint, the second sum is at most 9·Σ_{a≥j₀/2−1}(2a + 2)^θe_a² = O(Σ_{a≥j₀/2−1}a^{θ−2}).
- *Third sum.* The bounds C₁·j^{c/2}·exp(−(j^θ − 3)/(2C₁·j^{c/2})) have a finite sum, as θ > c/2.

*(E3).* Now R_n ≤ R. (9.5) holds with R in place of R̄_j, by the same proof. Let λ_j = j/2.
- *Second sum.* It is at most 9·E Σ_j l_j·Σ_{a∈ran(j)}e_a². For given a and l there are at most l heights j with l_j = l and a ∈ ran(j). So it is at most 9·Σ_{a≥j₀/2−1}e_a²·Σ_{l≥2}l²·R·exp(−(l − 3)/(2R)).
- *Third sum.* The bounds R·exp(−(j/2 − 3)/(2R)) have a finite sum.

All bounds depend on the e_m, c, θ and R only, and not on ξ. With (9.1) and Lemma 9.1 this proves Proposition 8. ∎

## 10. Proof of Theorem 9

*The space.* Let 𝓢(X) be the space of the nonempty closed shift-invariant subsets of X (see also [DZ, §0.4], where stationary laws on it are used). It is compact, and 𝓢 is a closed subset. X contains no constant sequence, so Z ∩ B is not empty, and it is compact. So DZ is compact and not empty, and it is shift invariant, since the passage to the next run start becomes S. It lies in X_K if Z does, by (In1). B is open and closed and D is continuous on B ∩ X, so Z ↦ DZ is continuous. D(CZ) = DZ.

**Upper bound.** For Y ∈ 𝓢 and j ≥ 0 let v_j(Y) = min{|F_j(y)| : y ∈ Y}, with |F₀(y)| = 1. For fixed c the set {y : c ∈ F_j(y)} is closed (§2). So {y : |F_j(y)| ≥ m} is closed, and the sets Y contained in it form a closed set. So v_j is a Borel function. *For Z ∈ 𝓢*

  v_{j+1}(DZ) ≥ v_j(Z), and v_{j+1}(DZ) ≥ v_j(Z) + v_j(CZ) if CZ ∈ 𝓢.  (10.1)

*Proof.* Let y ∈ DZ, y = Dx with x ∈ Z ∩ B. If c′ ∈ F_j(x), the string that starts with x₀ and continues with c′ is in F_{j+1}(y). If CZ ⊂ X_K, then Cx ∈ CZ, D(Cx) = y, and the strings from Cx start with the other letter 3 − x₀. ∎

Let D_*λ = λ, and draw Z from λ. *Then*

  E log₂ v_j(Z) + U(λ) ≤ E log₂ v_{j+1}(DZ).  (10.2)

*Proof.* Condition on the pair {Z, CZ}. It determines DZ, and it is a function of V in (1.6). If CZ = Z, the conditional entropy of I is 1, and (10.1) gives v_{j+1}(DZ) ≥ 2v_j(Z). Otherwise let the two sets have the conditional probabilities t and 1 − t. As in the proof of (7.3), the conditional entropy of I is that of a coin with the probability t. If 0 < t < 1, both sets are in 𝓢, and concavity of the logarithm gives, with v = v_j(Z) and v′ = v_j(CZ),

  t·log₂ v + (1−t)·log₂ v′ + t·log₂(1/t) + (1−t)·log₂(1/(1−t)) ≤ log₂(v + v′) ≤ log₂ v_{j+1}(DZ).

If t is 0 or 1, use the first part of (10.1). ∎

By stationarity E log₂ v_{j+1}(DZ) = E log₂ v_{j+1}(Z). Add (10.2) for j = 0, …, k − 1. This gives k·U(λ) ≤ E log₂ v_k(Z) ≤ log₂ m_k. With Theorem 1, U(λ) ≤ h.

**A maximising law.** For a law μ on X let supp μ ∈ 𝓢(X) be its support. The set of the μ whose support meets a given open set is open, and the sets of the Z ∈ 𝓢(X) that meet a given open set generate the Borel sets of 𝓢(X). So μ ↦ supp μ is a Borel map. We have supp C_*μ = C·supp μ. As B is open and closed, the support of μ restricted to B is B ∩ supp μ, and as D is continuous and this set is compact, supp D̂μ = D(supp μ). By Theorem 5 there is a stationary ρ on 𝓟 with U(ρ) = h. Its image λ under μ ↦ supp μ is a probability on 𝓢 with D_*λ = λ. By (7.2), for the kernel given by this map, U(λ) ≥ U(ρ) = h. This proves (1.11). The last statement of Theorem 9 follows, since d_K = 0 if and only if h = 0. ∎

## 11. What is open

- **A fixed law with a random letter.** If 2 has the uniform frequency 1/2, is there a fixed law with J > 0? This is then the question whether d_K > 0. An estimate for windows of one size is not enough, since J is an infimum over all windows. Without a hypothesis the same question is whether some stationary ρ on 𝓟 is not singular to C_*ρ (Theorem 5(a)).
- **Row averages.** Under the hypothesis every row average of K is a fixed law. We do not know whether one of them attains h. The laws μ_k in Lemma 4.2 are built from chosen strings, and their sites need not fill a positive share of the rows of K.
- **Ergodic laws.** Without a hypothesis three questions are open, in increasing strength. Is there a stationary α on 𝓔? Is d_K the supremum of (F(α) + G(α))/∫log₂ b dα over the stationary α on 𝓔? Is it a maximum? For {1, 3} the numbers in §6 agree with a positive answer to the second one; they say nothing about K.
- **The rate of e_m.** Does one of (E1), (E2), (E3) hold? We do not know whether e_m → 0.

**Laws.** The marks in the proofs show each change of law. In short:
- Theorem 1 counts strings at cuts of K; m_k is a worst case over X_K.
- Theorem 2: a component from α, then a uniform k-start of it.
- Theorem 3: a uniform site under μ, conditioned on a run start; the hypothesis is worst case. In Lemma 4.2 we pass from the worst case to a law: y is drawn from an invariant η on Y_k, and the string is uniform on F_k(y) by construction.
- Theorem 5 and Proposition 6: μ from a law on laws. Z_k counts records of K, and a_k is a worst case.
- Proposition 8: a uniform site under an ergodic law; the conditions are worst case.
- Theorem 9: a random subshift, then a worst case over its points.

Only the row averages in §4 are laws of cuts of K itself. No string of K is assumed to be random.

**Tests.** `code/entropy.py` tests the coding by records in K, (3.2) on periodic sequences, and (4.1) for the law of Lemma 4.2, and prints the numbers of §6. `code/formula.py` tests (7.3), (7.4), (7.6), (7.7) and (9.3) to (9.6) on finite and periodic examples. (1.7) and (1.11) were not tested on K, since no law on X_K is known explicitly.

## 12. Credits

- *The exponent.* That d_K exists and is the zero of a pressure is [CE, Theorem 1]. The comparison of strings and records is [FM, Lemma 5.1]. For finitely many minimal subsystems h is computed in [FM, Corollary 5(c)].
- *Entropy.* The chain rule along D̂ and the entropy G are in [IG, Theorem B], for the components of Dekking's measure. New in version 1 was the comparison with a count.
- *Entropy of preimages.* G and J are entropies of a point given its image, like Ruelle's folding entropy [Ru]. That a rate of growth in fibres is a supremum of conditional entropies is the relative variational principle [LW]. For pre-image entropy it was stated in [CN], is reported to fail in general [Wa], and holds pointwise if preimages are uniformly separated [WZ]. There the entropy is that of a map per unit of time; here D̂ acts on laws. We did not derive Theorem 3 from these results. (We did not open these five papers; [Wa] and [WZ] are quoted from secondary sources.)
- *Pressure.* Variational principles for pressures, also relative ones and with subadditive potentials, are a large subject and the general background of Theorem 5. That a dimension is the zero of a pressure is Bowen's formula in dimension theory (see [Rug], of which we read only the abstract); Theorem 5 has the same form. For preimage pressure see [WY], whose abstract says that there, too, the invariant measures cannot in general be replaced by the ergodic ones. We read only its abstract too, and we did not derive Theorem 5 from such results.
- *Nested means.* That the mean square of the bias over blocks decreases with their height is used for the rows of K in [KC, §3]. The numbers e_m, the bound for a change of the first letters, and (CR) are from [LC]. The way from Σe_m to a bound for the ratio at a cut is in the proof of [LC, Corollary 10].
- *New, to our knowledge:* in version 1 the formula (1.2), Theorems 2 and 3, and Proposition 4; in version 2 Theorems 5, 7 and 9 and Propositions 6 and 8. The searches were short: our notes and a few web searches for each version.

## References

Our notes (Johnny Paglino, this collection):
- [BD] *Block discrepancy of the Kolakoski sequence*, [results/density/block-discrepancy](../../density/block-discrepancy/NOTE.md). Lemma 3 (computer-assisted).
- [CE] *The complexity exponent of the Kolakoski sequence exists*, [results/structure/complexity-exponent](../complexity-exponent/NOTE.md). Theorem 1, §§1.1, 1.2, 2, 4.1, Lemmas 2.1–2.3, proof of Theorem 6(a).
- [DZ] *A zero-one law for opposite-parity repeats, and Dekking's conjecture*, [results/structure/dekking-zero-one](../dekking-zero-one/NOTE.md). §0.4, for a comparison only.
- [FM] *What follows if the Kolakoski sequence has finitely many minimal subsystems*, [results/structure/finitely-many-subsystems](../finitely-many-subsystems/NOTE.md), version 2. §1.1, (In6), Lemma 5.1, Corollary 5, Theorem 8.
- [IG] *An information gap for the symmetric Kolakoski-type measure, and the exact rate of reverse branch entropy*, [results/entropy/information-gap](../../entropy/information-gap/NOTE.md). §1.1, Lemmas 2.1, 2.2, Theorem 2.5(a), Theorem B.
- [KC] *Conditional criteria for Keane's question about the Kolakoski sequence: ergodicity of Dekking's measure, and switch tests*, [results/measures/keane-criteria](../../measures/keane-criteria/NOTE.md). §3.
- [LC] *Comparing the two sides of a cut in iterated run-length expansions*, [results/structure/local-comparison](../local-comparison/NOTE.md), version 3. §2.1, Lemma 1, §9, Lemma 7(a), Corollary 10.
- [LL] *Limit laws of the Kolakoski sequence and its minimal subsystems*, [results/structure/limit-laws](../limit-laws/NOTE.md). §1.2.
- [OM] *If the Kolakoski sequence misses a phase type, every ergodic law or its derivative has a parity marker*, [results/structure/omission-markers](../omission-markers/NOTE.md), version 5. Corollary 0.3, Lemmas 3.1, 7.5(a), Theorem C(b).

Literature:
- [CN] W.-C. Cheng, S. Newhouse, *Pre-image entropy*, Ergodic Theory Dynam. Systems 25 (2005), 1091–1113.
- [LW] F. Ledrappier, P. Walters, *A relativised variational principle for continuous transformations*, J. London Math. Soc. (2) 16 (1977), 568–576.
- [Ru] D. Ruelle, *Positivity of entropy production in nonequilibrium statistical mechanics*, J. Stat. Phys. 85 (1996), 1–23.
- [Rug] H. H. Rugh, *On the dimensions of conformal repellers. Randomness and parameter dependency*, Ann. of Math. (2) 168 (2008), 695–748, arXiv:math/0406114.
- [Wa] T. Wang, *A note on preimage entropy*, Ergodic Theory Dynam. Systems 44 (2024), 1468–1472.
- [WZ] W. Wu, Y. Zhu, *On preimage entropy, folding entropy and stable entropy*, Ergodic Theory Dynam. Systems 41 (2021), 1217–1249.
- [WY] T. Wang, Y. Yang, *Empirical variational principles for preimage entropies*, arXiv:2609.00655 (2026), preprint.
