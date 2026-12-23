# The complexity exponent of the Kolakoski sequence as an entropy

**Author:** Johnny Paglino

**Abstract.** Let K = 1221121221221… be the Kolakoski sequence, X_K its two-sided hull, and 1 + d_K the growth exponent of the number of its factors of length n. At a cut of K, note the letters of the runs that this place opens in k successive expansions. Let h be the growth rate, in bits per level, of the number of these strings of k letters. We prove a formula for h by the strings that one point of X_K allows, and compare h with an entropy: how uncertain is the letter of a run if all run lengths are known?

1. *Without hypothesis.* Taking run lengths maps ergodic laws on X_K to ergodic laws. For a probability on them that is invariant under this map, a conditional entropy is at most h, and at most d_K times the mean of log₂ of the mean letter. Whether such a probability exists is not known without a hypothesis.
2. *Under a uniform frequency of the letter 2.* Then all laws have one mean letter b, and d_K·log₂ b = h is the largest entropy of the letter of a run given all run lengths, over the shift-invariant laws that are fixed under taking run lengths. The maximum is attained.
3. *Maximising laws.* Under the same hypothesis, if K omits a smooth word and h > 1/2, a law that attains the maximum has no ergodic component of positive mass.

**It is not known whether the letter 2 has a uniform frequency in K. If it has one different from 1/2, then K is morphic and both sides of the formula in 2 are 0. So the formula has content only for the frequency 1/2.** That some fixed law leaves the letter of a run undetermined is a necessary condition for Dekking's conjecture (K contains every smooth word), not a route to it: we have no estimate that produces such a law. d_K = 0 is not excluded. Nothing follows for the density of 2s in K.

**Status.** Proved here from the inputs in §1.4. Computer-assisted is only the constant 1.709 after Theorem 2. The results are from an earlier write-up. An independent reader rebuilt its proofs step by step, found no gap, and added Theorem 2(b) and the present form of Proposition 4. The writer of this note rebuilt all proofs again. The proof of (3.2), the derivation of (4.1) from it and Lemma 2.2 with six letters are new in this text. A further blind reader read the whole text, rebuilt its proofs, these three among them, and found no gap; the repairs asked for, to one credit, to the scope of the summaries and to definitions, are applied. `check.sh` tests identities on small cases; no proof depends on it.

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

## 7. What is open

- **A fixed law with a random letter.** If 2 has the uniform frequency 1/2, is there a fixed law with J > 0? This is then the question whether d_K > 0. An estimate for windows of one size is not enough, since J is an infimum over all windows.
- **Row averages.** Under the hypothesis every row average of K is a fixed law. We do not know whether one of them attains h. The laws μ_k in Lemma 4.2 are built from chosen strings, and their sites need not fill a positive share of the rows of K.
- **Theorem 2(b).** Is d_K the supremum of (F(α) + G(α))/∫log₂ b dα over the stationary α, without a common mean letter? The numbers in §6 suggest it. Our lower bound uses that D̂ is affine.

**Laws.** Theorem 1 counts strings at all cuts of K; m_k is a worst case over the points of X_K. In Theorem 2 a component is drawn from α, then a uniform k-start of it; TV compares laws of a uniform site. In Theorem 3 μ is the law of a uniform site, conditioned on a run start in J; the hypothesis is worst case over the factors of K. In Lemma 4.2 we pass from the worst case to a law: y is drawn from a shift-invariant probability η on the set Y_k of the points with the most strings, and the string is uniform on F_k(y) by construction. A letter is fair only where (In2) says so. Only the row averages in §4 are laws of cuts of K itself; no string of K is assumed to be random. No law on ancestors of a uniform site is used.

**Tests.** `code/entropy.py` tests the coding by records in K, (3.2) on periodic sequences, and (4.1) for the law of Lemma 4.2, and prints the numbers of §6.

## 8. Credits

- *The exponent.* That d_K exists and is the zero of a pressure is [CE, Theorem 1]. The comparison of strings and records is [FM, Lemma 5.1]. For finitely many minimal subsystems h is computed in [FM, Corollary 5(c)].
- *Entropy.* The chain rule along D̂ and the entropy G are in [IG, Theorem B], for the components of Dekking's measure. New is the comparison with a count.
- *Entropy of preimages.* G and J are entropies of a point given its image, like Ruelle's folding entropy [Ru]. That a rate of growth in fibres is a supremum of conditional entropies is the relative variational principle [LW]. For pre-image entropy such a principle was stated in [CN]; it is reported to fail in general [Wa], and a pointwise version holds if preimages are uniformly separated [WZ]. There the entropy is that of a map per unit of time; here D̂ acts on laws. We did not derive Theorem 3 from these results. (We did not open these five papers; [Wa] and [WZ] are quoted from secondary sources.)
- *New, to our knowledge:* the formula (1.2), Theorems 2 and 3, and Proposition 4. The search was short: our notes and a few web searches.

## References

Our notes (Johnny Paglino, this collection):
- [BD] *Block discrepancy of the Kolakoski sequence*, [results/density/block-discrepancy](../../density/block-discrepancy/NOTE.md). Lemma 3 (computer-assisted).
- [CE] *The complexity exponent of the Kolakoski sequence exists*, [results/structure/complexity-exponent](../complexity-exponent/NOTE.md). Theorem 1, §§1.1, 1.2, 2, 4.1, Lemmas 2.1–2.3, proof of Theorem 6(a).
- [FM] *What follows if the Kolakoski sequence has finitely many minimal subsystems*, [results/structure/finitely-many-subsystems](../finitely-many-subsystems/NOTE.md), version 2. §1.1, Lemma 5.1, Corollary 5, Theorem 8.
- [IG] *An information gap for the symmetric Kolakoski-type measure, and the exact rate of reverse branch entropy*, [results/entropy/information-gap](../../entropy/information-gap/NOTE.md). Lemmas 2.1, 2.2, Theorem 2.5(a), Theorem B.
- [LL] *Limit laws of the Kolakoski sequence and its minimal subsystems*, [results/structure/limit-laws](../limit-laws/NOTE.md). §1.2.
- [OM] *If the Kolakoski sequence misses a phase type, every ergodic law or its derivative has a parity marker*, [results/structure/omission-markers](../omission-markers/NOTE.md), version 5. Corollary 0.3, Lemmas 3.1, 7.5(a), Theorem C(b).

Literature:
- [CN] W.-C. Cheng, S. Newhouse, *Pre-image entropy*, Ergodic Theory Dynam. Systems 25 (2005), 1091–1113.
- [LW] F. Ledrappier, P. Walters, *A relativised variational principle for continuous transformations*, J. London Math. Soc. (2) 16 (1977), 568–576.
- [Ru] D. Ruelle, *Positivity of entropy production in nonequilibrium statistical mechanics*, J. Stat. Phys. 85 (1996), 1–23.
- [Wa] T. Wang, *A note on preimage entropy*, Ergodic Theory Dynam. Systems 44 (2024), 1468–1472.
- [WZ] W. Wu, Y. Zhu, *On preimage entropy, folding entropy and stable entropy*, Ergodic Theory Dynam. Systems 41 (2021), 1217–1249.
