# Four guesses for three phase bits: a zero-or-one-half dichotomy for the Kolakoski sequence

**Author:** Johnny Paglino

**Abstract.** Let K = 1221121221221… be the Kolakoski sequence and ν = ν_sym the symmetric law on its smooth hull (Dekking's Kolakoski measure). Sample a site of a late row of K, show the type y of a fixed lower tile containing it, show all but the last three phase bits of a much older ancestor tile, hide that ancestor's seed letter, and allow four guesses for the three missing bits. We prove:

1. **Theorem 1 (dichotomy).** Either the limiting miss rate is 1/2 for every fixed selector y, or for every ε > 0 one fixed selector of positive limiting mass has miss rate ≤ ε at every sufficiently large depth, along one row limit. The first alternative holds exactly when **G**: K is generic for ν *and* ν is ergodic. Consequently a one-line finite-table statement (L4), for any one constant 0 < δ < 1/2, is equivalent to G.
2. **Theorem 1a.** A single charge-weighted version (W4) of the same test, which needs only one old depth for each of arbitrarily many selector heights, implies Keane's conjecture that the letters 1 and 2 have density 1/2 in K. It uses no fair-coin or graph hypothesis.

No rate of finite-window prediction is assumed anywhere. Both (L4) and (W4) are open for K.

*Version 1.1 (22 December 2026): one credit corrected. Version 1.2 (22 December 2026): one clause of Lemma 1.5 narrowed. Version 1.3 (23 December 2026): this line is brought up to date.*

**Status.** Every result is proved here. The proofs were refereed blind by an independent referee, who found no gap; the referee's repairs (the precise form "(L4) ⟺ G", the factor 2 in Step 1, the definition and continuity of the derivative map D, the uniform constant in (W4), and the marking of one paragraph as a remark) are applied. §4 reports a finite computation as numerical context only; it plays no role in the proofs.

**Disclosure.** Developed with the assistance of AI research tools; all proofs were checked by independent blind review and all computations rerun.

**Prior art.**
- **The measure ν** is Dekking's Kolakoski measure [De, Theorem p. 8]; that it is ergodic, and the unique invariant measure on the smooth words, is part of Dekking's conjecture [De, p. 9].
- **Lemma 1.5** (a law whose every derivative is complement-symmetric equals ν) is a measure-level form of Dekking's Proposition [De, Proposition p. 10], which says that if all frequencies of K exist and are complement-symmetric, they are the ν-masses. Our version applies to ergodic components of row limits and assumes no frequencies.
- **Condition G at the level of keys** is essentially Shen's generalised uniformness conjecture [Sh, Conjecture 2.1]: the types (letter, k-level phase vector) have density 2^{−k−1} among run indices. G is this for every k, counted at sites rather than at source cuts (the two differ by the length weight L_n), together with ergodicity of ν.
- **Nearest Keane-sufficient conditions in print:** Della Corte [DC, Theorem 5] shows that existence of the letter frequency, arbitrarily long normal prefixes and a "relaxed uniformity" of blocks imply density 1/2; his "history of parity of integrals" [DC, Definition 7, Conjecture 2] is the phase column used here. These do not overlap the statements below.
- **The lock dictionary** (Lemma 1.3) is a standard skew-product computation. It and **the no-LFF lemma** (Lemma 1.4) are also Lemmas 2.1–2.3 of our note [information gap](../../entropy/information-gap/NOTE.md). Complete proofs are given here.
- **New, to our knowledge:** a prediction (list-decoding) characterisation of genericity of K, the zero-or-one-half dichotomy through a fixed positive-mass selector, and the weighted test (W4).

---

## 0. Setting and notation

**The sequence.** K = K₁K₂K₃… = 1 2 2 1 1 2 1 2 2 1 2 2 1 1 2 … is the Kolakoski sequence [Ko]: the unique sequence over {1, 2} starting with 1 whose j-th run has length K_j; runs alternate in letter, the j-th run consisting of the letter 1 for odd j and 2 for even j. We use *cut coordinates*: cut i ≥ 0 sits just before K_{i+1}. Put

  P(i) = K₁ + … + K_i,  u_r = P^r(2),  I_r = [u_r, u_{r+1}),  N_r = |I_r|.

The (i+1)-st run of K occupies the cuts [P(i), P(i+1)); it has length K_{i+1} and letter 1 + (i mod 2). Thus P maps the row I_{r−1} onto the run starts of the row I_r, and the rows have lengths N = 1, 2, 2, 3, 5, … All logarithms are natural.

**Keys and tiles.** For n ≥ 1, the *n-key* at a cut i is

  Y = (c, w),  c = K_{i+1},  w = (i, P(i), …, P^{n−1}(i)) mod 2.

We call c the *seed* and the n bits b₁, …, b_n of w the *phases*, listed from the source towards the terminal word. The *n-tile* of i is the cut interval [P^n(i), P^n(i+1)). Applying the run rule n times shows that its word W_n, length L_n and signed mean e_n = (#2 − #1)/L_n are functions of Y: the tile one level down is the run of c copies of the letter 1 + b₁, and in general the first letter of the tile k levels below the source is 1 + b_k. In particular the last phase b_n fixes the first letter of the terminal word. Summing over all 2^{n+1} keys gives Σ_Y L_n(Y) = 2·3^n (the total length triples at each step, and the two values of each phase give equal lengths at that step).

In a terminal row I_r with r ≥ n, the n-tiles come from the cuts i ∈ I_{r−n} and partition I_r. A terminal site s has an *n-record*: the n-key Y_n of the n-tile containing s and the offset of s in it. *Q_r* is the uniform law on the sites of I_r; under Q_r the n-key has law C_{r,n}(Y)·L_n(Y)/N_r, where C_{r,n}(Y) counts the cuts of I_{r−n} with key Y, and the offset is uniform given the key. For h ≤ n the h-key Y_h of a site is a function of its n-record.

**The smooth hull and invariant laws.** A finite word over {1, 2} is *smooth* (a C^∞-word in Dekking's terminology [De]) if it and all its iterated run-length derivatives, with incomplete boundary runs dropped, are words over {1, 2}. Let Ω ⊂ {1, 2}^ℤ be the set of two-sided sequences all of whose finite factors are smooth; every factor of K is smooth. An *invariant smooth law* is a shift-invariant Borel probability measure on Ω. S is the shift and C the letter complement 1 ↔ 2.

For such a law the objects above are defined almost surely from the point x: the runs of x are readable from x and give the derived sequence Dx (pointed at the run containing the origin), and so on through all levels; the n-tile of the origin is the set of sites descended from the letter of the n-th derivative at its origin, its seed is that letter, and its phase b_k is read from the first letter of the tile k levels below, as above. [This explicit description of keys under an invariant law is a clarification, not in the refereed version; for K it agrees with the cut definition because the run emitted by cut i has letter 1 + (i mod 2).]

**The symmetric law.** ν = ν_sym is the shift-invariant law on Ω under which, for every n, the n-key of the origin has law

  H_n(Y) = L_n(Y) / (2·3^n)

and the offset is uniform given the key. It is Dekking's Kolakoski measure [De, Theorem p. 8] (extended to two-sided sequences); by Lemma 1.1 below, these record laws determine it. ν is complement-invariant.

**Genericity, Keane.** K is *generic* for ν if the empirical laws of the prefixes K₁…K_M (seen from a uniform site) converge weakly to ν. *Keane's conjecture* [Ke] is that the letter 2 has density 1/2 in K.

**Row limits.** Seen from a uniform site of I_r, K gives a pointed configuration; every fixed window is defined once r is large. Let L be the set of weak limits of these laws as r → ∞. L is compact and nonempty, and every μ ∈ L is an invariant smooth law. For μ ∈ L, π_μ denotes its ergodic decomposition, and ξ an ergodic component.

## 1. Foundations

**Lemma 1.1 (records).** Let μ be an invariant smooth law.
(a) Given the n-key, the offset is uniform, also after conditioning on any shift-invariant event of positive mass.
(b) The n-records increase with n and determine the point μ-almost surely. A fixed record is recognised from a finite collar.

*Proof.* (a) Each occupied n-tile contributes exactly one site at each of its offsets; by invariance (mass transport over the tile partition) the offsets are uniform given the key. Restricting μ to an invariant event gives again an invariant law, so the same count applies.

(b) Splitting a tile with a specified offset gives all younger records, so records increase. Every derivative of a point of Ω is again in Ω, so it avoids 111 and at least a third of its letters are 2; hence its mean run length is at least 4/3, and each run expansion multiplies the intensity of starts by at most 3/4. The intensity of n-tile starts is therefore at most (3/4)^n, and the probability that the origin lies within R positions of an n-tile boundary is at most 2R(3/4)^n. The distance to the boundary is monotone in n, so it tends to infinity almost surely: the nested tiles grow on both sides and the records determine x. A fixed record is recognised by repeated parsing of runs of length at most two, which needs a finite collar. ∎

**The derivative map D.** Let B = {x : x_{−1} ≠ x₀} be the set of points with a run start at the origin, and Δ: B → Ω the map to the run-length sequence. For an invariant smooth law μ,

  Dμ = Δ_*(μ|_B) / μ(B)

is the run-start Palm law pushed to the run lengths. It is not the push-forward of μ under a shift-commuting map. On B write a point as (q, y): q is the letter of the run at the origin and y = Δx. The first-return map to B is T(q, y) = (3 − q, Sy), with return time y₀; the base measure m = μ|_B/μ(B) is T-invariant and Dμ is its y-marginal. Since every run has length at most 2, μ(B) ≥ 1/2; as B is clopen and Δ is continuous on B, **D is weak-* continuous** on invariant smooth laws.

**Lemma 1.2 (D on row limits and components).**
(a) D maps L into L.
(b) If ξ is ergodic, so are the base system (m, T) and Dξ. If μ = ∫ ξ dπ_μ(ξ), then Dμ = ∫ (ξ(B)/μ(B)) Dξ dπ_μ(ξ), and this is the ergodic decomposition of Dμ. Since the weight ξ(B)/μ(B) is strictly positive, a π_{Dμ}-null set of components pulls back to a π_μ-null set.

*Proof.* (a) The runs of K inside I_r correspond one-to-one to the cuts of I_{r−1}, and the run-length sequence read at the run emitted by cut i is K read from cut i. So the run-start Palm law of the row-r law is the row-(r−1) law, up to boundary terms O(1/N_r). By continuity of D, the image of a limit along r_i is the limit along r_i − 1.
(b) μ ergodic ⟺ (m, T) ergodic, since μ is the tower over (m, T) with roof y₀ ≤ 2; its factor Dξ is then ergodic. The formula is linear in μ|_B, and the decomposition is the ergodic one by uniqueness. ∎

A **lock** of an invariant law η is a measurable f: Ω → {±1} with f∘S = −f η-a.s. (equivalently, −1 is an eigenvalue). η is **locked** if it has a lock and **free** otherwise.

**Lemma 1.3 (lock dictionary).** Let ξ be an ergodic invariant smooth law.
(a) If Dξ is free, the base measure is m = u ⊗ Dξ with u uniform on the letter q, and ξ = Cξ.
(b) If Dξ is locked, the letter q is m-a.s. a function of y, and ξ ≠ Cξ.
Hence ξ = Cξ ⟺ Dξ free. In case (b), the letter of the run emitted by a position of the derived sequence is a measurable function of the derived point.

*Proof.* Disintegrate m = ∫ (p(y)δ₁ + (1 − p(y))δ₂) dDξ(y) and put β = 2p − 1, the conditional colour bias. T-invariance of m gives p∘S = 1 − p, so β∘S = −β. Then |β| is S-invariant, hence a constant c ≥ 0.
(a) If c > 0, β/c is a lock of Dξ. So c = 0, p = 1/2 a.s., m = u ⊗ Dξ. This m is invariant under the flip σ(q, y) = (3 − q, y), which is the action of C on the base; since ξ is the tower over m, ξ = Cξ.
(b) Let g be a lock of Dξ and q̃ = ±1 the sign of q. Then q̃·g(y) is T-invariant, hence constant by ergodicity of (m, T); so q is a function of y. If ξ = Cξ, then m is σ-invariant, which is impossible when q is a.s. a function of y. ∎

**Lemma 1.4 (no LFF: no locked–free–free).** Let μ₀ be an ergodic invariant smooth law, μ₁ = Dμ₀, μ₂ = Dμ₁. It is impossible that μ₀ is locked while μ₁ and μ₂ are both free.

*Proof.* Suppose μ₀ has a lock f, and μ₁, μ₂ are free. On the base of μ₀ put F = f|_B. Since the return time is y₀ and f∘S = −f,
  F(T(q, y)) = (−1)^{y₀} F(q, y).
As μ₁ is free, Lemma 1.3(a) gives m = u ⊗ μ₁. The flip σ preserves m and commutes with T, so F∘σ solves the same equation and F∘σ/F is T-invariant; (m, T) is ergodic because μ₀ is, so F∘σ = εF with ε = ±1. If ε = +1, F = g(y) with g(Sy) = (−1)^{y₀} g(y). If ε = −1, F = l(q)g(y) with l(1) = −l(2), and g(Sy) = (−1)^{y₀+1} g(y). In both cases there is a sign g with
  g∘S = (−1)^{y₀ + s} g  μ₁-a.s., s ∈ {0, 1}.
As μ₂ = Dμ₁ is free, Lemma 1.3(a) applied to μ₁ gives Cμ₁ = μ₁, so g∘C is defined μ₁-a.s. Since C commutes with S and (Cy)₀ = 3 − y₀,
  h = g·(g∘C) satisfies h∘S = (−1)^{y₀ + s + 3 − y₀ + s} h = −h.
So h is a lock of μ₁, a contradiction. ∎

The only arithmetic input is that the run lengths 1 and 2 have odd sum. Consequently, **if ξ ≠ Cξ then Dξ is locked (Lemma 1.3), and at least one of D²ξ, D³ξ is locked (Lemma 1.4 applied to Dξ).**

**Lemma 1.5 (symmetric at every level ⇒ ν).** Let ξ be an ergodic invariant smooth law such that D^jξ is complement-invariant for every j ≥ 0. Then ξ = ν. In particular, if such a law exists, ν is ergodic.

*Proof.* Fix j and put η = D^jξ. C-invariance of η makes its base law invariant under q ↦ 3 − q; since this holds on every event in y, the colour at a run start of η is a fair bit given the entire derived point: P(q | y) = 1/2 almost surely, not merely on average.
Now fix n and condition ξ on an n-tile start at the origin. Being at an n-start is an event in the first derived point x₁ = Dx, and the Palm law of x₁ restricted to (n−1)-starts is the (n−1)-start Palm law of Dξ. The last phase b_n is the colour of the run start at the origin, fair and independent of x₁, which contains the seed and b₁, …, b_{n−1}. By induction on n (applied to Dξ, D²ξ, …), b₁, …, b_n are independent fair bits independent of the n-th derived point x_n. The seed is x_n(0) under the n-start Palm law of ξ, whose image is D^nξ; it is fair by C-invariance of D^nξ. So every n-key has mass 2^{−n−1} at n-starts. Weighting by length (the site law of the key is the start law times L_n, normalised) gives H_n, with uniform offsets by Lemma 1.1(a). The records determine the law (Lemma 1.1(b)), so ξ = ν. ∎

**Lemma 1.6 (rows and prefixes).** If the row laws converge to ν and ν is ergodic, K is generic for ν. Conversely, if K is generic for ν, the row laws converge to ν.

*Proof.* A subinterval containing a fixed positive fraction c of a row has only invariant limit laws, each at most c^{−1} times ν; an invariant law absolutely continuous with respect to the ergodic ν equals ν. Smaller pieces cost at most their relative length. Sum the complete rows and the final partial row, using N_r ≤ u_r. Conversely, P(i) ≥ 4i/3 − O(1) because K avoids 111, so N_r ≥ u_r/3 − O(1) and the row law is a fixed-ratio difference of two prefix laws. ∎

**Corollary 1.7.** If every μ ∈ L has π_μ-almost every component complement-invariant, then G holds: L = {ν}, ν is ergodic, and K is generic for ν. Equivalently, if G fails, some μ ∈ L gives positive π_μ-mass to components ξ with ξ ≠ Cξ.

*Proof.* Apply the hypothesis to every D^jμ, which lies in L by Lemma 1.2(a). Its components are the D^jξ with positive weights (Lemma 1.2(b)), so for π_μ-almost every ξ, D^jξ is C-invariant for every j ≥ 0. By Lemma 1.5, ξ = ν. Hence every μ ∈ L equals ν, ν is ergodic, the rows converge to ν, and Lemma 1.6 gives genericity. ∎

## 2. A zero-or-one-half test with no fair hypothesis

For r ≥ n ≥ max(3, h), fix an h-key y and restrict to sites with Y_h = y. Write the n-key as (c, u, v) with |u| = n − 3 and |v| = 3, and hide c. Form the eight masses

  M_y(u, v) = Q_r{Y_h = y, phases(Y_n) = uv},
  p_y = Σ_{u,v} M_y(u, v),
  F_{r,n}(y) = Σ_u (sum of the four smallest entries among M_y(u, ·)),
  R_{r,n}(y) = F_{r,n}(y)/p_y  when p_y > 0.               (1)

R_{r,n}(y) is the least miss probability of a list of four guesses for the three-bit suffix v, chosen as an arbitrary function of u, among sites with Y_h = y. Always R ≤ 1/2. The masses come from one table of typed n-key counts: multiply each count by the total length of the internal h-tiles of type y and sum over c. This integrates the actual offsets exactly.

**Theorem 1.** Exactly one of the following holds.

- **G.** K is generic for ν and ν is ergodic. Then for each fixed h, y,
  lim_{n→∞} lim_{r→∞} R_{r,n}(y) = 1/2, with p_y → H_h(y) > 0.
- **P.** For every ε > 0 there are one fixed h, y and a row subsequence r_i along which p_y → p > 0 and
  limsup_{n→∞} lim_{i→∞} R_{r_i,n}(y) ≤ ε.                   (2)

**Corollary 2.1.** Fix any 0 < δ < 1/2 (for example δ = 0.01). Then G holds if and only if, for each fixed h and y,

  liminf_{n→∞} limsup_{r→∞} [δ·Q_r(Y_h = y) − F_{r,n}(y)]_+ = 0.     (L4)

(L4) is equivalent to G, that is, to genericity of K *together with* ergodicity of ν; it is not claimed to be equivalent to genericity alone. (If K were generic for a non-ergodic ν, Step 3 below would apply to μ = ν and P would hold.) The finite test never divides by an empty bin. It suffices to find arbitrarily large successful n for each fixed y; no common schedule over y is required. Under P the same y works at every sufficiently large fixed n along the chosen limit, but its mass may be extremely small.

*Proof of Corollary 2.1 from Theorem 1.* Under G, δH_h(y) − F → (δ − 1/2)H_h(y) < 0, so (L4) holds. If G fails, apply P with ε < δ: along r_i the bracket equals p_y(δ − R) ≥ (δ − ε′)p > 0 for every large n and some ε < ε′ < δ, so liminf_n limsup_r ≥ (δ − ε′)p > 0 and (L4) fails. ∎

*Proof of Theorem 1.* Write the phases of an n-key as b₁, …, b_n.

**Step 1 (moving a lock from a typical site to a tile start).** Let ξ be ergodic and t ≥ 0 fixed with D^{t+1}ξ locked. Put j = n − t. We claim

  H_ξ(b_j | c, b₁, …, b_{j−1}) → 0  as n → ∞,                 (3)

where H is Shannon entropy at a terminal site. At level t + 1 the (j−1)-tile is known from the conditioning data, including its entire word, and b_j is the colour of the run emitted at its start. By Lemma 1.3(b) applied to D^tξ, there is a measurable predictor of the colour of the run emitted by an ordinary position of D^{t+1}ξ. Approximate it by a binary rule reading a radius-R collar, with error ≤ η under the run-start coupling; the predictor can absorb the sign choice of the lift.

In the known tile, apply that rule at each offset, toggling its prediction by the parity of the offset to recover the initial colour, and use a default guess where the collar leaves the tile. Take the majority of these transported predictions, breaking ties deterministically. Under stationary sampling of a position at level t + 1, the expected fraction of wrong offsets is at most η + 2R(3/4)^{j−1}: the rule errs with probability ≤ η, and the probability of lying within R of a (j−1)-tile boundary is at most 2R(3/4)^{j−1} (Lemma 1.1(b)). Offsets are uniform here even with the initial colour retained, because the marked law at this level is stationary under moving by one run. A wrong majority needs at least half of the offsets wrong, so by Markov's inequality the majority errs with probability at most **2**[η + 2R(3/4)^{j−1}].

A site sampled t + 1 levels below weights an ancestor letter by its number of descendants divided by the mean. A letter has at most 2^{t+1} descendants and the mean is at least 1, so this factor is at most 2^{t+1}. Thus the error at a terminal site is at most

  2^{t+1} · 2 [η + 2R(3/4)^{j−1}] = 2^{t+2} [η + 2R(3/4)^{j−1}].         (4)

Let n → ∞ at fixed t and R, then let η ↓ 0; the binary entropy bound gives (3). Only t ≤ 2 is ever used below, so no prediction rate uniform in t is needed; applying (4) with t growing with n would not be justified.

**Step 2 (two predicted bits).** Let ξ ≠ Cξ. By §1, Dξ is locked and at least one of D²ξ, D³ξ is locked. So (4) applies to b_n (t = 0) and to one of b_{n−1}, b_{n−2} (t = 1 or 2). Given u, enumerate the two seeds and the two values of the remaining unpredicted bit, and generate the last three bits in order, using the predictors in their places. This gives at most four candidates. If both predictions are right on the true history, induction through the three positions puts the true suffix on the list. The union bound suffices; no independence is used.

**Step 3 (a common predictor on a positive invariant population).** If G fails, Corollary 1.7 gives μ ∈ L with positive mass of components ξ ≠ Cξ. For η > 0, choose a positive-mass set of these components with the same second lock location (t = 1 or 2) and the same two finite collar rules, each of error ≤ η. There are countably many choices; one selects by the errors of the finite rules under the marked Palm laws, which are measurable functions of the component, so no measurable choice of eigenfunctions is needed. Let A be the corresponding invariant event. On each component in A, one common four-guess list has miss probability ≤ 4η + 16η + o(1) = 20η + o(1) by (4), using t = 0 and one t ≤ 2. The o(1) is uniform for these fixed rules.

**Step 4 (replacing A by one fixed lower key).** By increasing record partitions, μ(A | h-record) → 1_A almost surely as h → ∞. By Lemma 1.1(a) for the invariant event A, this posterior depends only on the key. So some fixed h, y has μ(Y_h = y) > 0 and μ(A | Y_h = y) > 1 − η.

An unconditional error divided by the mass of y could be useless, so we argue componentwise. For an ergodic ξ with ξ(Y_h = y) > 0,

  TV(law_ξ(Y_n | Y_h = y), law_ξ(Y_n)) = E_ξ |freq_y(W_n) − ξ(Y_h = y)| / (2ξ(Y_h = y)) → 0,   (5)

where freq_y(W_n) is the fraction of sites of the n-tile with h-key y. The equality holds because the offset is uniform given Y_n, so P_ξ(Y_n = Y | Y_h = y) = P_ξ(Y_n = Y)·freq_y(W_n(Y))/ξ(Y_h = y). The convergence is the two-sided ergodic theorem on the nested tiles, which grow on both sides (Lemma 1.1(b)). Integrate the bounded TV against the posterior component law given y, which is proportional to ξ(Y_h = y)π_μ(dξ); components giving y zero mass have posterior weight zero, and non-A components have posterior mass at most η. That h is fixed, and that we average after conditioning, are essential. This gives a limiting list error ≤ 21η for μ given y. Take the row subsequence realising μ; every fixed table converges along it, because keys and offsets are locally recognisable. Choosing η small gives (2).

**Step 5 (the converse and the sharp constant).** Under G the row laws converge to ν (Lemma 1.6), so lim_r R_{r,n}(y) is the ν-value and p_y → H_h(y) > 0. Apply (5) with ξ = ν to forget the selector at large n. It remains to show that under H_n the last three phases are asymptotically uniform given (c, u).

Since L_n = Σ(letters of W_{n−1}) = (3/2) L_{n−1}(1 + e_{n−1}/3), which does not depend on b_n, we have H_n(c, b₁…b_n) = H_{n−1}(c, b₁…b_{n−1})·(1 + e_{n−1}/3)/2, and as laws on the full n-key

  TV(H_n, H_{n−1} ⊗ fair bit) = E_{H_{n−1}} |e_{n−1}| / 6.

Apply this twice. The last bit of H_{n−2} is already exactly uniform given all preceding symbols, since L_{n−2} ignores it. So H_n is within E|e_{n−1}|/6 + E|e_{n−2}|/6 in TV of (prefix law) ⊗ U³, under which the best four-guess miss rate is exactly 1/2, even with the seed revealed. Forgetting the seed preserves the estimate. The optimal list error is 1-Lipschitz in TV (F(Q) ≤ Q(miss set of P's optimal list) ≤ F(P) + TV). Finally E_{H_n}|e_n| → 0, because ν is ergodic (by G) and letter-symmetric, so e_n → 0 ν-a.s. by the two-sided ergodic theorem. Hence R → 1/2, proving the assertion in G.

The alternatives are exclusive: under G, R → 1/2 along all rows, which contradicts P with ε < 1/2. If G fails, Steps 3 and 4 give P. ∎

**Remark 2.2 (on this proof, not an impossibility result).** (L4) targets more than the letter frequency: it also delivers genericity and ergodicity. No strict separation on K itself is claimed. The price of avoiding a uniform prediction rate is that the selector is fixed first and the test must work however rare that selector is. The proof above does not allow testing only h = 0, increasing h together with n, or discarding every bin below a fixed mass floor; whether some other proof could is not addressed.

## 3. A single weighted test for Keane

This variant avoids taking the worst selector and charges only discrepancy-bearing tiles. With the same tables put

  V_{r,h} = Σ_y Q_r(Y_h = y) e_h(y)²,
  A_{r,h,n} = Σ_y e_h(y)² F_{r,n}(y),
  Z_{r,h,n} = A_{r,h,n}/V_{r,h}   (Z = 1/2 if V_{r,h} = 0).

Equivalently: sample a terminal site with weight e_h², show its h-key and the n − 3 old phases, hide the source seed and ask for the best four endings. Z is the miss probability; Z ≤ 1/2.

**Theorem 1a.** The following open input implies Keane's conjecture, with no graph or fair-coin hypothesis:

  limsup_{h→∞} sup_{n ≥ max(h,3)} liminf_{r→∞} Z_{r,h,n} > 0.        (W4)

In words: there is **one constant c > 0** such that for infinitely many h there is one finite n ≥ h with Z_{r,h,n} ≥ c on all sufficiently late rows. The constant is common to all these h; the threshold on r and the choice of n may depend on h. Under G the value of the left side is 1/2, by (5) and Step 5. (W4) yields balance of all ergodic components of all row limits; the converse from Keane alone is not known.

*Proof.* For μ ∈ L define A_{μ,h,n}, V_{μ,h} from its exact records. Let b(ξ) = ξ[2] − ξ[1] be the signed letter mean of an ergodic component. We show

  lim_{h→∞} sup_{n≥h} A_{μ,h,n} = 0,  lim_{h→∞} V_{μ,h} = ∫ b(ξ)² dπ_μ(ξ).     (5a)

The first identity holds even for a biased law: it says that the list eventually captures almost all the charge-weighted mass.

A_{μ,h,n} is the minimum, over lists Λ(y, u), of E_μ[e_h² 1_miss]. By the two-sided ergodic theorem in h-tiles, e_h → b(ξ) almost surely, so e_h² can be replaced by b(ξ)² at a cost E_μ|e_h² − b²| that is uniform over all lists and all n. Components with b(ξ) = 0 then drop out; components with b(ξ) ≠ 0 are not C-invariant, since C negates b. Cover them, apart from component mass ε, by finitely many disjoint invariant classes, each with a common choice of the two collar rules of Step 3 with errors ≤ ε (the countable selection of Step 3), and add a remainder class. From Y_h alone estimate the class by the most probable one; the misclassification probability tends to 0 as h → ∞, by the record martingale and offset argument of Step 4. On the estimated class use its four-guess rule. Then

  P(miss on covered components) ≤ P(misclassified) + Σ_k P(class k, rule_k misses) ≤ P(misclassified) + 20ε + o_n(1).

This bound never conditions a predictor's error on a rare key. The optimal list does at least as well. For the fixed finite family, the o_n(1) term is uniform, so its supremum over n ≥ h tends to 0 with h; this is why one finite n per h suffices. The row limit is still taken at fixed h, n. Take the limits and then ε ↓ 0. The second identity follows by bounded convergence.

If ∫ b² dπ_μ > 0 for one μ ∈ L, then V_{μ,h} is bounded below for all large h, and sup_{n≥h} Z_{μ,h,n} → 0. At fixed h, n the finite tables converge along the rows realising μ, so liminf_r Z_{r,h,n} ≤ Z_{μ,h,n}. This forces the left side of (W4) to be 0. So under (W4), every component of every row limit is balanced. A limit of pieces of rows of positive relative length is invariant and dominated by a constant times a row limit μ, so its components are among μ's and are balanced; smaller pieces cost their relative length. Summing complete rows and the final partial row, the density of 2 in K is 1/2. ∎

**Proposition 3.1 (exact strength of an unnormalised version).** For every η > 0,

  lim_h liminf_n limsup_r [η V_{r,h} − A_{r,h,n}]_+ = η · max_{μ ∈ L} ∫ b(ξ)² dπ_μ(ξ),     (5b)

and the same holds with limsup_n in place of liminf_n.

*Proof.* The lower bound follows from (5a) at a maximising μ. The maximum is attained, because the limit of a decreasing sequence of continuous functions is upper semicontinuous on the compact set L. For the upper bound drop A. At each h, limsup_r V_{r,h} is the maximum over L of the continuous function μ ↦ V_{μ,h}. These functions decrease in h, by conditional averaging in nested tiles (E[e_h | Y_{h+1}] = e_{h+1}), so their maxima decrease to the maximum of the pointwise limit, by compactness of the nested superlevel sets. ∎

So demanding that an absolute deficit tend to zero is already a reformulation of balance. The useful target (W4) instead asks for a positive miss rate under a normalised population, and it allows all the mass to sit on very few old prefixes u.

## 4. Numerical context (not used in any proof)

`code/bench.cpp` evaluates (1) on K at h = 6 for all 128 selectors y, with source row I_46 and terminal row I_{46+n}, and the same quantities under ν (every typed n-key once, weighted by length). Key codes put seed − 1 in the high bit and b₁, …, b₆ in the following bits, so b₆ is the low bit. Values are rounded from exact integer totals.

| n | terminal sites | min_y R on K (argmin) | min_y R under ν | Z on K | Z under ν | R on K at y = 37 |
|---|---|---|---|---|---|---|
| 12 | 16,047,570,535 | 0 | 0 | 0 | 0 | 0 |
| 14 | 36,107,032,469 | .000296 (37) | .000305 | .001476 | .001495 | .000296 |
| 16 | 81,240,777,694 | .053272 (30) | .054023 | .065031 | .065955 | .063730 |
| 18 | 182,791,755,299 | .177753 (27) | .180169 | .192286 | .194873 | .193714 |
| 20 | 411,281,455,168 | .278110 (25) | .282251 | .289753 | .294126 | .291089 |

At n = 12 the miss rate is exactly zero even under ν: the fair benchmark itself loses all its error when n is too close to h, so a zero at small n − h is not evidence of a lock. The selector y = 37, nearly perfect at n = 14, loses that advantage as n grows, and the minimising selector changes with n. The minima on K stay slightly below the fair values at this fixed source row. These tables are deterministic and the tiles are dependent; no i.i.d. error bar applies. A finite table cannot decide between G and P.

## 5. Open inputs

- (L4) for K, for one δ ∈ (0, 1/2), is equivalent to G (Corollary 2.1).
- (W4) for K implies Keane (Theorem 1a). The obstruction it must exclude is nearly perfect prediction on a positive population; a small bias in a pooled histogram is a poor proxy for that.

## References

- [De] F. M. Dekking, *What is the long range order in the Kolakoski sequence?*, Report 95-100, TU Delft, 1995; published in *The Mathematics of Long-Range Aperiodic Order* (R. V. Moody, ed.), NATO ASI Ser. C 489, Kluwer, 1997, 115–125. Theorem p. 8 (the measure), conjecture p. 9 (uniqueness and ergodicity), Proposition p. 10 (page numbers of the 1995 report).
- [DC] A. Della Corte, *Kolakoski sequence: links between recurrence, symmetry and limit density*, Open J. Discrete Appl. Math. 4 (2021), 29–44; arXiv:2002.08306. Theorem 5, Definition 7, Conjecture 2.
- [Ke] M. Keane, *Ergodic theory and subshifts of finite type*, in: Ergodic Theory, Symbolic Dynamics and Hyperbolic Spaces (T. Bedford, M. Keane, C. Series, eds.), Oxford Univ. Press, 1991, 35–70.
- [Ko] W. Kolakoski, Problem 5304, Amer. Math. Monthly 72 (1965), 674.
- [Sh] B. Shen, *A uniformness conjecture of the Kolakoski sequence, graph connectivity, and correlations*, arXiv:1703.00180 (preprint). Conjecture 2.1.
