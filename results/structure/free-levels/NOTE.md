# If Dekking's law is not ergodic, its balanced components have mass at most 27/67

**Author:** Johnny Paglino

*Version 1.2. New: Section 6.6, on groups with more than one generator and on fields of groups with few values. Since version 1.1 the bound by hand is 81/202 = 0.4009… (version 1: 27/67 = 0.4029…). The title keeps the older bound, which stays true. See `CHANGELOG.md`.*

**Abstract.** Dekking's law is a shift-invariant probability on the two-sided sequences of 1s and 2s whose run lengths can be taken again and again. Whether it is ergodic is open. Let 𝔟 be the mass of its ergodic components that are invariant under exchange of 1 and 2. If the law is ergodic, 𝔟 = 1. We prove that otherwise 𝔟 ≤ 81/202 = 0.4009…, by hand, and 𝔟 ≤ 0.40001 with a computer-assisted bound for letter frequencies. So any proof that 𝔟 > 81/202 would prove ergodicity; before, 1/2 was needed. This lowers the thresholds in several of our criteria. The method stops near 2/5: there are finite words whose repeated expansions, to any given depth, have all the properties used and the shares 1/3 or 2/5. A stationary process of groups driven by independent bits also has the share 2/5. We decide neither ergodicity nor whether 𝔟 > 0. Nothing follows for the Kolakoski sequence.

**Status.** Theorem A(a), (b), (d), Theorem B and Propositions C to F are proved by hand, from the results of our earlier notes that are named where they are used. Computer-assisted are Theorem A(c), Remark 2 in Section 4 and the second numbers in Section 5, through [DB, Theorem C] and [DZ, Theorem 23], and the number 24 after Proposition F, through `code/cover.cpp`. *Reading.* Independent blind AI referees read version 1 in full (Section 6.5 in a second reading) and then, for versions 1.1 and 1.2, all changes and what they rest on. They rebuilt the proofs, compared the cited statements with their sources and tested the finite statements with separate programs; no gap was found in the proofs. These parts had no other independent reader: Step 1 of the proof of Lemma 2; Remark 2 in Section 4; Theorem B in the form with types; the proof of Proposition C; the remark on the letters 1 and 8. The other parts of Theorem A, Theorem B for free and locked levels, the constructions of Propositions D and E, and Proposition F had also been checked by other AI readers. Not read again after the referees: the last sentences of the remark in Section 6.5, their corrections in Section 9 and in the proof of Theorem A(b), and their changes in Section 6.6 (a part of Proposition E removed, the paragraph "No single generator", the sentence on transitivity, wording in the proof of Proposition F). *Origin.* The groups of Propositions D and E were found by one AI research assistant, the proof of 𝔟 ≤ 81/202 by another; the idea of Proposition F comes from an AI assistant too.

**Disclosure.** This result was discovered with AI research tools, directed by the author.

---

## 1. Setting and results

**Sequences.** Letters are 1 and 2, and c̄ = 3 − c. Y is the space of two-sided sequences over {1,2}, S the shift, (Sy)_n = y_{n+1}, and C the exchange of the letters. For x ∈ Y with finite runs, Δx is the sequence of run lengths; the run that contains site 0 gets the index 0. X ⊂ Y is the set of *smooth* sequences: Δx, Δ²x, … all exist and lie in Y. For y ∈ Y let E_c(y) be the sequence with run lengths y_k whose run number 0 starts at site 0 and has the letter c. So Δ(E_c(y)) = y.

**Laws.** A *law* is a shift-invariant Borel probability on Y. A law is *on X* if it gives X the mass 1. For a law μ under which run lengths are 1 or 2, D_*μ is the law of Δx when x is drawn from μ conditioned on a run start at site 0. It is a law, and it is ergodic if μ is. An ergodic law μ with D_*μ = θ is a *lift* of θ, and a *k-step lift* of θ is reached by k lifts in succession (k ≥ 0; the 0-step lift is θ).

An ergodic law is *locked* if it has the eigenvalue −1, that is, if some measurable f = ±1 has f∘S = −f almost everywhere. Otherwise it is *free*. It is *balanced* if it is invariant under C. We use [IG, Lemmas 2.1 and 2.2] (also [OD, Lemma 3]):

- (L1) A free θ has exactly one lift. In it the letter of a run is a fair coin independent of Δx.
- (L2) A locked θ has exactly two lifts. C exchanges them, and in each of them x₀ is almost surely a function of Δx.

*An ergodic law μ is balanced if and only if D_*μ is free.*

**Dekking's law.** ν is Dekking's law [De]. For its definition by independent labels see [IG, Definition 1.3]. It is a law on X, it is invariant under C, and D_*ν = ν [IG, Theorem 2.5(a)]. It is open whether ν is ergodic. Let Ξ be the ergodic component of a point x drawn from ν, and π the law of Ξ, a probability on the ergodic laws on X. We put

𝔟 = π{ξ : ξ is balanced}.

If ν is ergodic, then 𝔟 = 1. So far it was known that 𝔟 < 1/2 otherwise [IG, Remark 5.3 (strict inequality)].

**Types.** For an ergodic law η on Y and a function φ: Y → {1, −1} we say that φ is a *coboundary for η* if g(Sy) = φ(y)g(y) for η-almost every y, with a measurable g = ±1. Let

χ₁(y) = −1 if y₀ = 1, and 1 if y₀ = 2; χ₂(y) = 1 if y₀ = 1, and −1 if y₀ = 2.

So χ₁χ₂ = −1. The constant −1 is a coboundary for η if and only if η is locked. The functions among 1, χ₁, χ₂, −1 that are coboundaries for η form a group. This gives five *types* [SH, Section 0]:

| type | coboundaries | the law itself | its lifts |
|---|---|---|---|
| 0 | 1 | free | one, free |
| A1 | 1, χ₁ | free | one, locked |
| A2 | 1, χ₂ | free | one, locked |
| P | 1, −1 | locked | two, free |
| T | all four | locked | two, locked |

The last column is part of Lemma 1. C exchanges A1 and A2 and keeps the other types.

> **Theorem A.** Suppose that ν is not ergodic. Let x be drawn from ν, and let Ξ_i be the ergodic component of Δⁱx.
> (a) Almost surely, for every i ≥ 1, the types of Ξ_{i+1} and Ξ_i are one of the pairs
>
> P → A1, P → A2, A2 → P, A1 → T, T → P, T → T.  (1)
>
> So type 0 does not occur, and A1 → P does not occur.
> (b) 𝔟 ≤ 81/202 = 0.40099….
> (c) 𝔟 ≤ 0.40001 (computer-assisted, through [DB, Theorem C]).
> (d) If in ν-almost every sequence the letter 2 has the frequency 1/2, then 𝔟 ≤ 2/5.

So 𝔟 = 1 if ν is ergodic, and 𝔟 ∈ [0, 81/202] if it is not. **We do not know which case holds, and we do not know whether 𝔟 > 0.** If 𝔟 > 0, a balanced ergodic law exists; this is weaker than ergodicity of ν.

The proof takes one page once the types are known. It is a balance of masses between the types in (1), for (b) together with a bound for the letters that uses three derivatives. Section 5 lists what changes in our earlier criteria.

**The limit of the method.** For 0 ≤ r < 1 let 𝓜(r) be the Markov chain on the types A1, A2, P, T with the steps

P → A1 and P → A2 with probability 1/2 each, A2 → P, A1 → T, T → T with probability r, T → P with probability 1 − r.

It has one stationary law. Its mass on the free types A1 and A2 together is 1/(2 + 1/(2(1 − r))): this is 2/5 for r = 0 and 1/3 for r = 1/2. All six steps in (1) occur if 0 < r < 1.

Repeated expansion of a finite word V acts on *columns*, the lists of first letters of the expansions. These actions generate a group P_∞ of maps of infinite columns (Section 6). An element g ∈ P_∞ and a column define a sequence of types, one for each level. If g is the action of a word V, these are the types of the periodic laws that arise from V by repeated lifts along the column (Proposition C). A *fair column* consists of independent letters, 1 or 2 with probability 1/2 each.

> **Theorem B.** (a) If g is drawn from Haar measure on P_∞, and the column is fair and independent of g, the sequence of types is the chain 𝓜(1/2), with a first type that is uniform on A1, A2, P, T. So the share of the free levels is 1/3 almost surely.
> (b) There is an element g ∈ P_∞ such that for a fair column the sequence of types is the chain 𝓜(0), started from P. So the share of the free levels is 2/5 almost surely.

So 2/5 is attained by the action of finite words, to any given depth. It is also attained by a stationary process of groups that is a function of independent bits (Proposition D in Section 6.5). Section 6.7 says what an improvement would have to use. A reader who wants only Theorem A can stop after Section 5.

## 2. Types and lifts

Let η be an ergodic law on Y and ξ a lift of η. At a run start, x ∈ Y is given by the pair (y, c) = (Δx, x₀), and x = E_c(y). The first return to the set of run starts is

R(y, c) = (Sy, c̄), after y₀ steps.

So ξ is a tower with roof y₀ over an ergodic R-invariant probability m on Y × {1,2} with first marginal η. By (L1) and (L2), m is the product of η with the fair coin if η is free, and it is carried by the graph of a function c = a(y) if η is locked. In the second case a(Sy) = 3 − a(y).

The *column product* of a function φ = ±1 on Y is φ°(y, c) = Π_{0≤j<y₀} φ(S^jE_c(y)). *φ is a coboundary for ξ if and only if G∘R = φ°·G has a solution G = ±1 for m.* For a solution on Y can be restricted to run starts, and a solution G extends along each run by means of φ.

> **Lemma 1** [SH, Proposition 0.1]. (a) Let η be free. If η has type 0, its lift has type 0. If η has type A2, its lift has type P. If η has type A1, its lift has type P or T, and it has type T if and only if
>
> h(S²y) = χ₁(y)h(y) for η-almost every y, for some measurable h = ±1.  (Q)
>
> (b) Let η be locked. If η has type T, its two lifts have types P or T. If η has type P, its two lifts both have type 0, or one has type A1 and the other type A2. For the lift x₀ = a(Δx), χ_i is a coboundary for the lift if and only if ψ_i is one for η, where ψ_i(y) = −1 if y₀ = 1 and a(y) = i, and ψ_i(y) = 1 otherwise.

*Proof.* The column over (y, c) consists of y₀ letters c. So the column product of −1 is (−1)^{y₀} = χ₁(y), and that of χ_i is χ₁(y) if c = i and 1 if c ≠ i.

(a) Write G_c(y) = G(y, c). For −1 the equation is G₂∘S = χ₁G₁, G₁∘S = χ₁G₂. Then G₁G₂ is S-invariant, so G₂ = εG₁ with a constant ε = ±1, and G₁∘S = εχ₁G₁. So χ₁ or −χ₁ = χ₂ is a coboundary for η. Conversely, if g∘S = χ₁g, then G_c = g is a solution, and if g∘S = χ₂g, then G_c = (−1)^c g is one. So −1 is a coboundary for ξ if and only if η has type A1 or A2 (η is free, so it does not have type T). For χ₁ the equation is G₂∘S = χ₁G₁, G₁∘S = G₂, that is, G₁∘S² = χ₁G₁. For χ₂ it is in the same way G₂∘S² = χ₁G₂. Both say (Q). If h satisfies (Q), then k = h·(h∘S) has k∘S = χ₁k, so χ₁ is a coboundary for η, and η has type A1. This gives all the statements.

(b) Now m is carried by c = a(y), and R acts on the graph as S acts on η. The column products are χ₁ for −1 and ψ_i for χ_i, and ψ₁ψ₂ = χ₁. So ξ is locked if and only if χ₁ is a coboundary for η, that is, if and only if η has type T. If η has type P, then ξ is free, and its type is 0, A1 or A2. The other lift is the image under C. ∎

## 3. Two inputs from the smooth hull

The proof of Theorem A uses two statements from our note [SH]. We quote them in full.

> **[SH, Theorem 3.4].** Let Θ be the set of ergodic laws ξ ≠ ν on X of type 0. Then π(Θ) = 0. More strongly, for π-almost every η, no ergodic ξ ≠ ν on X with D_*^kξ = η (any k ≥ 0) has type 0.

> **[SH, Theorem 4.5].** Let μ″ be an ergodic law of type A1 on {1,2}^ℤ whose derivative D_*μ″ is again a law on {1,2}^ℤ. If the lift of μ″ has type P, then the lifts of the lift of μ″, or the lifts of the lift of C_*μ″, have type 0.

(In [SH], π is called ρ, D_* is called D, and "lift" of a free law is "fair lift".) The proof of the second one in [SH] uses a description of all repeated lifts and three facts about subgroups of a finite group that are checked by a program. To keep Theorem A(b) free of computations we give direct proofs of what we need. The first proof assumes that ν is not ergodic; this is the only case in which we use it.

We need the following about the components of ν. Let e(ξ) be the mean letter of a law ξ, and put q = 3/2.

- (M1) For i ≥ 1 the law of Ξ_i is σ(dξ) = (e(ξ)/q)·π(dξ), and Ξ_{i+1} = D_*Ξ_i almost surely [IG, Lemma 3.2]. So σ and π have the same null sets.
- (M2) π is invariant under C, since ν is. Moreover e(ξ) + e(C_*ξ) = 3 = 2q. So σ(N) = π(N) for every Borel set N of ergodic laws that is invariant under C.
- (M3) If N is a Borel set of ergodic laws with π(N) = 0, then for π-almost every θ no lift of θ lies in N, and so no k-step lift, by induction [SR, (C3)].

The reason for (M3) is that all lifts of θ occur as Ξ_i given Ξ_{i+1} = θ, each with probability at least 1/3. The sets of laws of a given type are Borel sets [SH, proof of Theorem 3.4].

> **Lemma 2.** Let η be an ergodic law of type A1 on Y, let ξ be its lift, and let ξ′ be the lift of C_*η. If ξ has type P, then the lifts of ξ or the lifts of ξ′ have type 0.

*Proof.* C_*η has type A2, so ξ′ has type P by Lemma 1(a). Suppose that ξ has type P and that neither the lifts of ξ nor those of ξ′ have type 0. Fix g = ±1 with g(Sy) = χ₁(y)g(y) for η-almost every y.

*Step 1: the lifts of ξ.* Let x₀ = a(Δx) be one of the lifts of ξ. So a(z) ∈ {1,2} is defined for ξ-almost every z, and a(Sz) = 3 − a(z). By Lemma 1(b) ψ_i is a coboundary for ξ, for i = 1 or i = 2, where ψ_i(z) = −1 if z₀ = 1 and a(z) = i. We compute its column product over (y, c).

- If c = 2, all letters of the column are 2, and the product is 1.
- If c = 1 and y₀ = 2, then a takes both values on the two sites, and the product is −1.
- If c = 1 and y₀ = 1, the product is −1 if a(E₁(y)) = i, and 1 otherwise.

The function F(y, c) = (−1)^{a(E_c(y))} satisfies F∘R = χ₁F, because a run has y₀ sites. G(y, c) = g(y) satisfies the same equation. So F/G is R-invariant, hence constant, and F = ±g. So the product in the third case is s·g(y) with a constant s = ±1.

Hence there is H = ±1 with H(Sy, 2) = τ(y)H(y, 1) and H(Sy, 1) = H(y, 2), where τ(y) = s·g(y) if y₀ = 1 and τ(y) = −1 if y₀ = 2. For h(y) = H(y, 1) this gives

h(S²y) = τ(y)h(y) for η-almost every y.  (3)

*Step 2: the lifts of ξ′.* For C_*η-almost every y the function g′ = g∘C satisfies g′(Sy) = χ₁(Cy)g′(y) = χ₂(y)g′(y). So here G(y, c) = (−1)^c g′(y) solves G∘R = χ₁G. The rest of Step 1 does not change, and at c = 1 G is −g′. So there are t = ±1 and h′ = ±1 with h′(S²y) = τ′(y)h′(y) for C_*η-almost every y, where τ′(y) = t·g′(y) if y₀ = 1 and τ′(y) = −1 if y₀ = 2. Put k = h′∘C. Since g′(Cy) = g(y), for η-almost every y

k(S²y) = τ′(Cy)k(y), τ′(Cy) = −1 if y₀ = 1, and τ′(Cy) = t·g(y) if y₀ = 2.  (4)

*Step 3.* Let u = hk. By (3) and (4), u(S²y) = −s·g(y)u(y) if y₀ = 1, and −t·g(y)u(y) if y₀ = 2. If s = t, then g = −s·(u∘S²)/u. If s = −t, then (u∘S²)/u = −s·gχ₂ = s·gχ₁ = s·g∘S. In both cases g = ε·(v∘S²)/v with ε = ±1 and v = u or v = u∘S⁻¹. Therefore

χ₁ = (g∘S)/g = (w∘S²)/w with w = (v∘S)/v.

This is (Q). By Lemma 1(a) ξ has type T, a contradiction. ∎

> **Lemma 3.** Suppose that ν is not ergodic. Then for π-almost every ξ no k-step lift of ξ, k ≥ 0, has type 0.

*Proof.* Let i ≥ 1. If Ξ_{i+1} has type 0, so does its lift Ξ_i, by Lemma 1(a). Both events have the probability σ(type 0). So they agree up to a null set. Hence almost surely on the event that Ξ₁ has type 0, all Ξ_i, i ≥ 1, have type 0 and are free. But if all members of a chain ξ, D_*ξ, D_*²ξ, … of ergodic laws on X, after the first one, are free, then ξ = ν [IG, Theorem 2.5(b)]. So Ξ₁ = ν on this event. As ν is not ergodic, the event has probability 0. So σ(type 0) = 0 and π(type 0) = 0. Use (M3). ∎

## 4. Proof of Theorem A

**Lemma 4 (letter band).** For an ergodic law ξ on X put z(ξ) = 2e(ξ) − 3 and e_j = e(D_*^jξ). Then

|z(ξ)| ≤ B(ξ) := 1/(2e₁) − 1/(e₁e₂e₃).

Hence under every law on X each letter has a frequency between 0.4766 and 0.5234, and the mean letter lies in (1.4766, 1.5234).

*Proof.* Let x be typical for ξ, y = Δx, w = Δy, v = Δw. Take a long interval of x and the corresponding intervals of y, w, v; all equations hold up to bounded errors. Let I be the number of 2s minus the number of 1s in x. Then ±I = Σ(−1)^i y_i = Σ(−1)^i(y_i − 3/2). Runs of length 2 in y cancel, and each run of length 1 leaves ±½. So 2I is a sum of signs, one for each letter 1 of w. If k letters 2 stand between two consecutive 1s of w, the places in y differ by 2k + 1, and the letters of y there are equal if and only if k is odd. So the sign changes if and only if k = 1, as w does not contain 222. Two consecutive changes have at least two signs between them, since otherwise w contains 12121 and v contains 111. So with M changes each sign occurs at least M times, and 2|I| ≤ #₁(w) − 2M. The number of runs of 2s in w is |v|/2, and M of them have length 1, so #₂(w) = |v| − M. With #₁(w) + 2#₂(w) = |y| this gives

|I| ≤ |y|/2 − |v|.

Divide by |x|: the quotients |x|/|y|, |y|/|w|, |w|/|v| tend to e₁, e₂, e₃.

Let d be the supremum of |z(ξ)| over the ergodic laws on X. As there is no 111 and no 222, d ≤ 1/3. All e_j lie in [(3 − d)/2, (3 + d)/2], so d ≤ f(d) := (1 − 8/(3 + d)²)/(3 − d). On [0, 1/3] we have 0 < f′ < 1, and f(0.0468) < 0.0468. So d < 0.0468. For other laws use the ergodic decomposition. ∎

*Proof of Theorem A(a).* Let ν be not ergodic. Type 0 has π-mass 0 by Lemma 3. Let N be the set of ergodic laws η of type A1 whose lift has type P. If η ∈ N, then by Lemma 2 η or C_*η has a 2-step lift of type 0. By Lemma 3 and the invariance of π under C, π(N) = 0. So σ(N) = 0. All other pairs that are not in (1) are excluded by Lemma 1. ∎

*Proof of (b), (c), (d).* We write σ(P) for the σ-mass of the laws of type P, and so on. By (M1), σ is the law of Ξ_i for each i ≥ 1.

*Free laws.* A law ξ is balanced if and only if D_*ξ is free. So 𝔟 = π(balanced) = σ(balanced) by (M2), and σ(balanced) = P(Ξ₂ is free) = σ(free). As also free is invariant under C, π(free) = σ(free) = 𝔟.

*Type P.* By (1), Ξ_i is free if and only if Ξ_{i+1} has type P, almost surely. So σ(P) = σ(free) = 𝔟, and σ(T) = 1 − 2𝔟.

*Type T.* If Ξ_{i+1} has type A1, then Ξ_i has type T, almost surely. So

1 − 2𝔟 = σ(T) ≥ σ(A1) = ∫_{A1} (e(ξ)/q) dπ(ξ).  (5)

**[change of law: from σ to π]** Since C exchanges A1 and A2 and π is invariant under C, π(A1) = π(free)/2 = 𝔟/2. If e(ξ) ≥ e₀ for π-almost every ξ, then (5) gives 1 − 2𝔟 ≥ (2e₀/3)(𝔟/2), that is,

𝔟 ≤ 1/(2 + e₀/3).  (6)

(c) By [DB, Theorem C], which is computer-assisted, in every finite smooth word w the numbers of 2s and 1s differ by at most 10⁻⁴·|w| + 2769. So by Birkhoff's theorem every law on X has a mean letter in [1.49995, 1.50005]. With e₀ = 1.49995, (6) is 𝔟 ≤ 0.4000027.

(d) In this case e(ξ) = 3/2 for π-almost every ξ. Take e₀ = 3/2 in (6).

(b) All integrals are against π. For a function f of ergodic laws put Jf(ξ) = f(D_*ξ)/e(D_*ξ), and let 1 also stand for the constant function. So B = J1/2 − J³1. **[change of law: from σ to π]** D_* maps π to σ = (e/q)π, so for every Borel set E of ergodic laws

∫_{D_*⁻¹E} Jf = (1/q)∫_E f.  (6a)

Let F = A1 ∪ A2, let U be the set of the laws ξ such that ξ and D_*ξ have type T, and τ = π(U). U is invariant under C, so σ(U) = τ. By (1), up to null sets, D_*⁻¹P = F, D_*⁻¹(A2 ∪ T) = P ∪ U and T = D_*⁻¹A1 ∪ U, where P ∪ U and D_*⁻¹A1 ∪ U are disjoint unions. By (M2) π(P) = σ(P) = 𝔟, and π(A1) = π(A2) = 𝔟/2. J1 is invariant under C, so by (6a) ∫_{A1} J1 = ∫_{A2} J1 = 𝔟/(2q), and

∫_F J³1 = (1/q)∫_P J²1 = (1/q²)∫_{A2∪T} J1 − (1/q)∫_U J²1, ∫_{A2∪T} J1 = 𝔟/q + ∫_U J1.

So ∫_F B = 𝔟/(2q) − 𝔟/q³ + W = 𝔟/27 + W with W = ∫_U ((J²1)/q − (J1)/q²) ≤ τ/q. As B is invariant under C, ∫_{A1} B = 𝔟/54 + W/2. On the other hand T = D_*⁻¹A1 ∪ U gives

1 − 2𝔟 = σ(T) = σ(A1) + τ = 𝔟/2 + ⅓∫_{A1} z + τ.

Together

1 = (202/81)𝔟 + ⅓∫_{A1} (B + z) + (τ − W/6).  (6b)

The second term is ≥ 0 by Lemma 4, and the third is ≥ 8τ/9 ≥ 0. ∎

*Remarks.* 1. The exact form of (5) is σ(T) = σ(A1) + P(Ξ₂ and Ξ₁ have type T). So 𝔟 can be close to the bound in (d) only if T is almost always followed by P.

2. *Another form of (c).* Let δ = log 2 − d ≥ 0 be the constant in [DL, Corollary 7.5(c)], where d is the dimension of the orientation law. (That law is called ν in [DL]; it is not our ν.) By that corollary the π-mean of z(ξ)² is at most 18δ, where z(ξ) = 2ξ[2] − 1 = 2e(ξ) − 3. As z changes its sign under C, the Cauchy–Schwarz inequality gives |∫_{A1} z dπ| ≤ ½∫_{free}|z| dπ ≤ ½(18δ𝔟)^{1/2}. As e/q = 1 + z/3, (5) becomes (5/2)𝔟 ≤ 1 + (δ𝔟/2)^{1/2}. With δ < 3.48·10⁻¹⁰ [DZ, Theorem 23] (computer-assisted) this is 𝔟 < 0.400004. This uses no letter bound for all laws on X.

3. In the proof of (b), Lemma 4 is used only through B + z ≥ 0. With the letter band e₀ = 13/9 of [LL, (1.4)] formula (6) gives 27/67, the bound of version 1. With the band of Lemma 4 alone it gives 0.40125…, so the averaging in (6b) is needed for 81/202. With the trivial bound e₀ = 4/3 (three consecutive letters contain a 2) it gives 9/22 = 0.4090….

4. By (6b), 𝔟 ≤ 2/5 would follow if the last two terms were together at least 1/405. We do not know this. For the chain 𝓜(0) with all mean letters equal to 3/2 they are together exactly 1/405.

## 5. What changes in earlier criteria

Our notes [IG], [DL] and [SR] contain statements of the form "if ν is not ergodic, then …" and "if …, then ν is ergodic", which use non-ergodicity only through 𝔟 < 1/2. In each of them the condition 𝔟 ≥ 1/2 can be replaced by 𝔟 > 81/202. (Later versions of [IG], [DL], [SR] and [SH] quote the bound 27/67 of version 1. In each place 81/202 can be put in its stead, with the numbers below.) "Before" refers to the values from 𝔟 < 1/2. We use log₂(3/2) = 0.58496….

> **Corollary 1.** Suppose that ν is not ergodic.
> (a) The locked components of ν have mass at least 121/202 = 0.599….
> (b) Let I(n) be the mutual information, in bits, between the first n levels of the address of a site drawn from ν and its ergodic component [IG, Theorem B]. Then lim I(n)/n ≥ (121/202)·h₂(0.4922) > 0.5989, with h₂ the binary entropy (before: 0.4955).
> (c) Draw x from ν. The frequency with which the window x_{−n}…x_n occurs in x is n^{−κ+o(1)} with a constant κ < 1.6855 (before: 1.8548).
> With Theorem A(c) the numbers are 0.59999, 0.5999 and 1.6839.

*Proof.* (a) This mass is 1 − π(free) = 1 − 𝔟. (b) By [IG, Theorem B] the limit is ∫h₂((1 + μ_η[2])/3) dσ(η) over the locked laws η, where μ_η is a lift of η. The number (1 + μ_η[2])/3 = e(μ_η)/3 lies in [0.4922, 0.5078] by Lemma 4, and σ(locked) = 1 − 𝔟. (c) By [DL, Theorem 7.2 and Corollary 7.5], κ = 1 + 𝔟·log 2/γ with a constant γ ≥ log(3/2). So κ ≤ 1 + (81/202)/0.58496… = 1.68549…. The last line is the same with 0.40001 and [1.49995, 1.50005]. ∎

The notation in (a)–(c) of the next corollary is that of [SR]; it is not used elsewhere in this note.

> **Corollary 2.** Each of the following conditions implies that ν is ergodic, and that in ν-almost every sequence both letters have frequency 1/2. None of them is proved.
> (a) *Entropy in tiles.* In [SR, Corollary 7(b)]: 𝔼_{P_{H(n)}} Ent_n(t) ≥ cn for infinitely many n, with one constant c > 81/202 (before: c = 1/2).
> (b) *Halves of a cell.* In [SR, Corollary D(c)]: liminf S_n < 0.1839 (before: 0.0849).
> (c) *A type that occurs once.* For some θ ≥ 0.686 the probability that the n-type of a site drawn from ν occurs only once in its cell of height n + ⌈θn⌉ does not tend to 0 as n → ∞ (before: θ = 1, [SR, Corollary R(d)]).
> (d) *Late returns.* For x drawn from ν, with positive probability the window x_{−n}…x_n returns only after more than n^{1.686} places, for infinitely many n (before: n^{1.8548}, [DL, Theorem 8.1]).
> (e) *Different words.* In a sequence drawn from ν, the words of length n that start at ⌈n^{1.686}⌉ consecutive places contain on average at least a fixed positive share of different words, for infinitely many n (before: n^{1.855}, [DL, Corollary 8.6(a)]).

*Proof.* By Theorem A(b) it is enough that 𝔟 > 81/202. Then ν is ergodic, it is invariant under C, and the frequencies follow from Birkhoff's theorem. (a) 𝔟 ≥ c by [SR, Corollary 7(a)]. (b) 𝔟 ≥ log₂(3/2) − liminf S_n > 0.58496 − 0.1839 > 81/202 by [SR, Corollary D(c)]. (c) 𝔟 ≥ θ·log₂(3/2) ≥ 0.40128 by [SR, Corollary R(d)]. (d), (e) With ε = 0.686, 𝔟 ≥ εγ/log 2 ≥ 0.40128 by [DL, Theorem 8.1(c) and Corollary 8.6(a)]. ∎

With Theorem A(c) one can take c > 0.40001 in (a), 0.1849 in (b), and 0.684 in place of 0.686 in (c), (d) and (e).

*Not changed.* A positive lower bound for 𝔟 that is below 81/202 still gives only the existence of a balanced ergodic law. The exponent 1.855 in [DZ, Theorems 5 and 6] belongs to another law, on histories of minimal subshifts. Lemma 3 is not available there.

## 6. The limit of the method

### 6.1 The group

We use the notation of [RE, Sections 1 and 2], with P_∞ for the group P and ω for the homomorphism χ of that note. The letter 1 is written as the bit 0 and the letter 2 as the bit 1. Columns are strings of bits.

Let s flip the first bit. For maps u, v of columns let (u, v) keep the first bit and act on the rest by u after the bit 0 and by v after the bit 1. The maps

A = s(A, B), B = s(A², B²)

are the actions of the words 1 and 2. In general, let V be a word, and let I_c(V) be the word with run lengths V, first letter c and alternating runs. The *action* g(V) flips the first bit if |V| is odd and keeps it if |V| is even, and it acts on the rest of the column, after the first letter c, as g(I_c(V)). We have g(VV′) = g(V′)g(V), where products act right to left. P_∞ is the closed group generated by A and B, and x = sA = (A, B). It acts on infinite columns. On strings of length n it acts as a finite group G_n, MacAulay's group [Mac], and Haar measure gives the uniform law on G_n. The maps u and v are the *sections* of (u, v).

There are continuous homomorphisms

- α: P_∞ → ℤ/2, with α(g) = 1 if g flips the first bit;
- ω: P_∞ → ℤ₂ (the 2-adic integers), with ω(s) = 0, ω(x) = 1;
- p: P_∞ → 𝔻, with p(s) = f, p(x) = ρ, where 𝔻 is the pro-2 dihedral group with rotations ρ^k, k ∈ ℤ₂, and a reflection f, fρf = ρ⁻¹.

If α(g) = 0, then p(g) = ρ^{d(g)} with d(g) ∈ ℤ₂. If α(g) = 1, then p(g) = fρ^k for some k. Let ϑ be the automorphism of 𝔻 with ϑ(ρ) = ρ⁻¹, ϑ(f) = fρ³. By [RE, (1) and Lemma 1]:

- (G1) u and v are the sections of an element w = (u, v) of P_∞ if and only if p(v) = ϑ(p(u)). Then

  d(w) = ω(v) − ω(u), 3ω(w) = ω(u) + ω(v), α(u) = α(v) = ω(w) mod 2.  (7)

- (G2) An element g with given p(g) and ω(g) exists if and only if the exponent of ρ in p(g) is ω(g) mod 2.

For (G2): the image of (p, ω) is the closed group generated by (f, 0) and (ρ, 1). It contains (ρ, 1)·(f, 0)(ρ, 1)(f, 0) = (1, 2). So it is the set of all (ρ^k, m) and (fρ^k, m) with k ≡ m mod 2.

**Types.** Give g ∈ P_∞ the type

P if α = 0 and ω is odd, T if α = 0 and ω is even, A1 if α = 1 and ω is even, A2 if α = 1 and ω is odd.

For α(g) = 0, d(g) ≡ ω(g) mod 2 by (G2), so type P means that d(g) is odd. The type is invariant under conjugation.

**Descent.** Let g ∈ P_∞ and let c₁c₂… be a column. Put h₀ = g. Given h_j, let h_{j+1} be the section after the bit c_{j+1} of h_j if α(h_j) = 0, and of h_j² if α(h_j) = 1. So h_j describes the action of the first power of g that fixes c₁…c_j on what follows. The *sequence of types* of g and the column is that of h₀, h₁, …. Level j is *free* if α(h_j) = 1.

If α(h) = 1, write h = s(a, b). Then h² = (ba, ab), and ab = a(ba)a⁻¹. By (7) for the element (a, b),

ω(ba) = ω(ab) = 3ω(h), and α(ba) = α(ab) = 0.  (8)

So A2 is followed by P and A1 by T. If α(h) = 0, then by (7) both sections have α = ω(h) mod 2. So P is followed by a free level, T by P or T. If h has type P, then ω(u) + ω(v) = 3ω(h) is odd, so one section of h has type A1 and the other type A2. For a fair column these are the steps of 𝓜(r), except that the probability of T → T depends on g and on the past.

### 6.2 Proof of Theorem B(a)

Let g be a Haar element, and let the column be fair and independent of g. We show: *given the types of h₀, …, h_j, the element h_j has one of these laws: Haar measure conditioned on its type, or, if h_{j−1} has type A1, Haar measure conditioned on p = 1.* Here "Haar measure conditioned on p = ρ^D" is the image of Haar measure on ker p under multiplication by a fixed element with p = ρ^D. For j = 0 it is clear, and the first type is uniform, because (α, ω mod 2) maps P_∞ onto ℤ/2 × ℤ/2.

*After a free level.* Let h_j = s(a, b) be a Haar element conditioned on type A1 or A2. Then (a, b) is a Haar element of the group of all pairs in (G1), conditioned on the parity of ω. By (7) this parity is α(a). By (G1), given a, b is uniform on the coset {p(b) = ϑ(p(a))}. So ba is uniform on the coset {p = ϑ(p(a))p(a)}.

- If p(a) = ρ^k (type A1), then ϑ(p(a))p(a) = ρ^{−k}ρ^k = 1.
- If p(a) = fρ^k (type A2), then ϑ(p(a))p(a) = fρ^{3−k}fρ^k = ρ^{2k−3}. As k is uniform on ℤ₂, 2k − 3 is uniform on the odd 2-adic integers.

So ba is a Haar element conditioned on p = 1 in the first case, and on type P in the second. The same holds for ab, since (a, b) and (b, a) have the same law (conjugation by s).

*After a locked level.* Let w = (u, v) be a Haar element conditioned on α(w) = 0. By (G1) u is a Haar element of P_∞, and given u, v is uniform on a coset of ker p. We have ω(ker p) = 2ℤ₂ by (G2). So by (7), given u, d(w) is uniform on a class modulo 2, and this class is that of ω(w), hence of α(u). By Bayes' formula, given d(w) = D, u is a Haar element conditioned on α(u) = D mod 2, for almost every D ∈ ℤ₂. Both sides depend continuously on D: Haar measure conditioned on p = ρ^D is the translate by x^D of Haar measure on ker p. So it holds for every D, in particular for D = 0. For v the same holds by symmetry.

If h_j is conditioned on type P, D is odd, and h_{j+1} is a Haar element conditioned on α = 1. Its type is A1 or A2 with probability 1/2 each, as one section has each type and c_{j+1} is a fair coin. If h_j has type T, then D is even: it is 0 or a random even number, according to the past. In both cases h_{j+1} is a Haar element conditioned on α = 0. Its type is P or T with probability 1/2 each. Given its type, h_{j+1} is in all cases a Haar element conditioned on this type. This is the induction step, and the steps are those of 𝓜(1/2). The last claim is the ergodic theorem for finite Markov chains. ∎

### 6.3 Proof of Theorem B(b)

For k ≤ 0 let 𝓘_k be the set of all elements of type P. For k ≥ 1 let 𝓘_k be the set of the elements w = (u, v) of type P with these two properties:

- for the section of type A2, written s(a, b), ba ∈ 𝓘_{k−2};
- for the section of type A1, written s(a, b), both sections of ba lie in 𝓘_{k−3}.

These sets are invariant under conjugation, as conjugation permutes and conjugates the sections. So ab can stand in place of ba. They are closed, and 𝓘_{k+1} ⊆ 𝓘_k by induction. If g lies in all 𝓘_k, then so do, for every column, all h_j of type P in its descent. So from each P the descent goes P → A2 → P or P → A1 → T → P, with probability 1/2 each for a fair column. This is the chain 𝓜(0). By compactness it is enough that no 𝓘_k is empty.

Call a pair (D, c) of odd 2-adic integers *good* if

the one of the two numbers 3c + D and 3c − D that is divisible by 4 is ≡ 4 mod 8.  (9)

(Both numbers are even and they differ by 2D ≡ 2 mod 4, so exactly one is divisible by 4.) For example (1, 1) is good. If (D, c) is good, so is (−D, c). *For all odd D and c, exactly one of (D, c) and (D + 4, c) is good*, since the number in (9) changes by 4.

> **Claim.** For every k and every good pair (D, c) there is w ∈ 𝓘_k with d(w) = D and ω(w) = c.

*Proof.* Induction on k. For k ≤ 0 use (G2). Let k ≥ 1. Put e₁ = (3c − D)/2 and e₂ = (3c + D)/2. Their sum 3c is odd, so one of them is odd, and by (9) the other one is ≡ 2 mod 4. Let m = e₁. We look for u and v with

ω(u) = e₁, p(u) = fρ^m, ω(v) = e₂, p(v) = fρ^{3−m} = ϑ(p(u)).

Here m ≡ e₁ and 3 − m ≡ e₂ mod 2. By (G1) w = (u, v) is then an element with 3ω(w) = 3c and d(w) = e₂ − e₁ = D. So it is enough to show the following. *Let e be odd or ≡ 2 mod 4, and let m ≡ e mod 2. Then there is s(a, b) ∈ P_∞ with ω = e and p = fρ^m, such that ba ∈ 𝓘_{k−2} if e is odd, and both sections of ba lie in 𝓘_{k−3} if e ≡ 2 mod 4.* By (7) the conditions on ω and p say

ω(a) = (3e − m)/2, ω(b) = (3e + m)/2, p(b) = ϑ(p(a)).  (10)

*Let e be odd.* Choose D′ odd with D′ ≡ 3e − m − 3 mod 4 and (D′, 3e) good. By induction there is t ∈ 𝓘_{k−2} with d(t) = D′ and ω(t) = 3e. Put l = (D′ + 3)/2. By the choice of D′, l ≡ (3e − m)/2 mod 2. So by (G2) there is a with p(a) = fρ^l and ω(a) = (3e − m)/2. Let b = ta⁻¹. Then ω(b) = (3e + m)/2, and p(b) = ρ^{D′}fρ^l = fρ^{l−D′} = fρ^{3−l} = ϑ(p(a)). So (10) holds, and ba = t.

*Let e ≡ 2 mod 4.* Then c′ = 9e/2 is odd. Choose d₁ with (d₁, c′) good. By induction there are u′, v′ ∈ 𝓘_{k−3} with d(u′) = d₁, d(v′) = −d₁ and ω(u′) = ω(v′) = c′. As ϑ(ρ^{d₁}) = ρ^{−d₁}, (G1) gives t = (u′, v′) ∈ P_∞ with d(t) = 0 and ω(t) = 2c′/3 = 3e. Put l = (3e − m)/2, and take a with p(a) = ρ^l and ω(a) = l. Let b = ta⁻¹. Then ω(b) = (3e + m)/2 and p(b) = ρ^{−l} = ϑ(p(a)). So (10) holds, and ba = t. ∎

This proves Theorem B(b). The stationary masses of 𝓜(0) are 2/5 for P, 1/5 for each of A1, A2 and T. ∎

### 6.4 Finite words

> **Proposition C.** Let g ∈ P_∞ and k ≥ 2. There is a word V that is not a power of a shorter word and has the same action as g on strings of length k. Let η₀ be the ergodic law of the periodic sequence …VVV…. For a column c₁c₂… let η_j be the lift of η_{j−1} in which, below the start of the period of the row before, a run with the letter c_j starts. Then for 0 ≤ j ≤ k − 2 the type of η_j is the type of h_j, and η_{k−1} is free if and only if level k − 1 is free.

*Proof.* *The word.* G_k is a finite group generated by the actions of 1 and 2. So some word V₀ has the action of g. Let N = |G_k|, and let V = V₀2^N1^{mN} with mN > |V₀| + N. The new letters act trivially on strings of length k. If V were a proper power of a word V₁, then |V₁| ≤ |V|/2 < mN, and a full period of the cyclic word V would consist of letters 1 only. But V contains a 2.

*The rows.* Let W₀ = V. Given a cyclic word W_{j−1} that is not a proper power, let W_j = I_{c_j}(W_{j−1}) if |W_{j−1}| is even, and W_j = I_{c_j}(W_{j−1}W_{j−1}) if it is odd. In both cases the number of runs is even, so W_j closes up to a cyclic word. The periodic law of W_j is a lift of that of W_{j−1}, and it is η_j. *W_j is not a proper power.* Suppose that W_j = Z^r as a cyclic word, r ≥ 2, where Z starts with a full run. Then Z has an even number of runs, and its run lengths form a word U with U^r = W_{j−1} or U^r = W_{j−1}W_{j−1}, up to rotation. In the first case W_{j−1} is a proper power. In the second case |W_{j−1}| is odd and is the least period of the periodic sequence of W_{j−1}, so it divides |U| = 2|W_{j−1}|/r. So r = 2, and |U| = |W_{j−1}| is odd, a contradiction.

*The types.* By the definition of the action, the action of W_j on strings of length k − j is that of h_j. A function φ = ±1 of the letter y₀ is a coboundary for the periodic law of W_j if and only if its product over the cyclic word W_j is 1. So the type of η_j is T, P, A1 or A2 if the numbers of 1s and 2s in W_j are (even, even), (odd, odd), (even, odd) or (odd, even). As ω(A) = 1 and ω(B) = 2, ω of the action of a word is ≡ its number of 1s mod 2, and α is its length mod 2. So this is the type defined in Section 6.1. (α, ω mod 2) is determined by the action on strings of length 2, and α by the action on strings of length 1. ∎

The laws η_j are laws on Y and not on X: the word V is chosen, and it is not smooth.

**What this shows.** The proof of Theorem A(d) uses the following about the types of the components: the table of Lemma 1; that type 0 does not occur; that A1 is followed by T; that the two lifts of a locked law are equally likely and are exchanged by C; that the types form a stationary sequence; and that the mean letter is 3/2. The chains 𝓜(0) and 𝓜(1/2) have all these properties, with free shares 2/5 and 1/3. By Theorem B and Proposition C they are realised, to any given depth k, by the repeated expansions of one word, along fair columns. (Among k levels the mean share of free levels is then 2/5 + O(1/k) or 1/3 + O(1/k).) So these properties alone cannot give a bound below 2/5, and they do not exclude 𝔟 = 1/3 or 𝔟 = 2/5.

### 6.5 A process with free share 2/5 driven by independent fair labels

In Theorem B(b) and Proposition C one element, or one word, is fixed at the top. The next construction has no top: its levels are indexed by ℤ, and larger indices are higher rows. We write ⟨h⟩ for the closed group generated by h.

> **Proposition D** (construction by a second contributor). Let (c_i)_{i∈ℤ} be independent fair bits. There is a stationary process (H_i)_{i∈ℤ} of closed subgroups of P_∞, each generated by one element and taken from a list of six, such that
> - H_i consists of the sections, after the bit c_i, of the elements of H_{i+1} that keep the first bit;
> - H_i is a function of (c_j)_{j≥i}, almost surely of finitely many of these bits;
> - the types of the generators form the stationary chain 𝓜(0). So the share of the free levels is 2/5 almost surely.
>
> *Proof.* *The elements.* Consider the equations
>
> g = (U, V), U = s(a, ta⁻¹), V = s(s, g³s), t = (g⁹, sg⁹s), a = (sg³, g⁶s).
>
> On the right side g, U, V, t, a act only after the first bit. So the equations have exactly one solution among the bijections of columns that preserve the length of common beginnings. It lies in P_∞. To see this, let 𝒮 be the set of all (g, U, V, t, a) in P_∞ with
>
> | | g | U | V | t | a |
> |---|---|---|---|---|---|
> | p | ρ⁻¹ | f | fρ³ | 1 | ρ³ |
> | ω | 1 | 2 | 1 | 6 | 3 |
>
> 𝒮 is compact, and by (G2) it is not empty. For a point of 𝒮 the pairs on the right have the images (f, fρ³), (ρ³, ρ⁻³), (f, fρ³), (ρ⁻⁹, ρ⁹), (fρ⁻³, fρ⁶) under p. In each pair ϑ exchanges the two entries. So by (G1) the right sides lie in P_∞, and (7) gives again the values of the table. Hence the equations map 𝒮 into itself. The iterates agree with the solution on longer and longer strings, so the solution is in 𝒮.
>
> *The sections.* Write h̃ = shs. An element h and its odd powers generate the same closed group. We have
>
> U² = (t, ata⁻¹), V² = (g³, sg³s), ata⁻¹ = (sg³·g⁹·g⁻³s, g⁶s·sg⁹s·sg⁻⁶) = (sg⁹s, g⁹) = t̃.
>
> So the sections of the part that keeps the first bit are
>
> | group | ⟨g⟩ | ⟨g̃⟩ | ⟨U⟩ | ⟨V⟩ | ⟨t⟩ | ⟨t̃⟩ |
> |---|---|---|---|---|---|---|
> | after 0 | ⟨U⟩ | ⟨V⟩ | ⟨t⟩ | ⟨g⟩ | ⟨g⟩ | ⟨g̃⟩ |
> | after 1 | ⟨V⟩ | ⟨U⟩ | ⟨t̃⟩ | ⟨g̃⟩ | ⟨g̃⟩ | ⟨g⟩ |
>
> *The process.* From each of the six groups the bits 0, 1, 0, 1, 0, 1, 1, 0, 0, read downwards, lead to ⟨g⟩. Almost surely this string occurs above every level. Start at its last complete occurrence above level i with ⟨g⟩ and follow the table down to level i. This defines H_i. It does not depend on the occurrence that is used, so (H_i) follows the table, and it is stationary.
>
> *The types.* By the table of ω, g has type P, U type A1, V type A2 and t type T. In ⟨g⟩ and in ⟨g̃⟩ the next bit is independent of the past and leads to ⟨U⟩ or ⟨V⟩ with probability 1/2 each. By the table of sections V is followed by type P, U by type T, and t and t̃ by type P. So the types form the chain 𝓜(0). ∎

*Remark (other shares).* Let n ≥ 1, e = 2ⁿ, o = 3 − e, D = 2e − 3, k = (3o − 3/D)/2 ∈ ℤ₂. Let t₀ = g^{3^{n+1}}, t_j = (t_{j−1}, st_{j−1}s), b = sg^k, and a′ = x^{(3e−3+3/D)/2}. The same argument gives g ∈ P_∞ with ω(g) = 1, p(g) = ρ^{−D} and g = (s(a′, t_na′⁻¹), s(b, g^{3o}b⁻¹)). From P the types go P → A2 → P or P → A1 → T → … → T → P with n steps T. So for a fair column the share is 2/(4 + n). For odd n there is also a stationary process of types with these steps that is a function of independent fair bits, almost surely of finitely many. Here a bit is read only at type P, where it chooses between A2 and A1. (Two copies that read the same bits can always be brought together, because the lengths 2 and n + 2 of the two ways from P to P are coprime.) These are not the bits after which the sections are taken, and we do not claim a process of groups for n > 1.

No row and no sequence is constructed here. We do not claim that (H_i) belongs to Dekking's law or to any other law on X, nor that the shares of the remark occur for ν.

### 6.6 Other groups, and fields with few values

*Conventions.* If p(h) = ρ^D or fρ^D we write D(h) = D. For sets Q, R of elements let [Q, R] be the set of all (u, v) ∈ P_∞ with u ∈ Q, v ∈ R. The *sections of a closed group H* after a bit are those of the elements of H that keep the first bit. H has type P if α = 0 on H and ω is odd somewhere on H, type T if α = 0 and ω is even on H, type A1 if α is not 0 on H and ω is even on H, and type A2 if α is not 0 on H and ω ≡ α mod 2 on H. For H = ⟨h⟩ this is the type of h.

> **Proposition E** (construction by the contributor of Proposition D). *The free share 2/5 forces neither groups with one generator nor a value of ω modulo 4 on the groups of type A1.* On ⟨U⟩ in Proposition D, ω ≡ 2α mod 4. But there are closed subgroups P, U, V, T of P_∞ of the types P, A1, A2, T with ω ≡ 0 mod 4 on U and the sections
>
> | group | P | sPs | U | V | T |
> |---|---|---|---|---|---|
> | after 0 | U | V | T | P | P |
> | after 1 | V | U | T | sPs | sPs |
>
> The bits 0, 1, 1, 0, 0 lead from each of the five to P. So Proposition D holds with these five groups in place of the six, except that none of them is generated by one element.

*Proof.* *One element.* As in Proposition D there is one h ∈ P_∞ with ω(h) = 1, d(h) = 3 and

h = (u, v), u = s(a, a⁻¹), v = s(sh⁵, h⁴s), a = t₋₃, where t_r = (h^r, sh^rs), r ∈ ℤ₂.

By (7), ω(t_r) = 2r/3, d(t_r) = 0, ω(u) = 0, D(u) = 4, ω(v) = 3, D(v) = −1. Also u² = 1 and v² = t₉.

*The groups.* Let P₀, V₀ be the closed groups generated by h and v, U₀ = {1, u}, T₀ = {t_r : r ∈ ℤ₂}, and

P_{m+1} = [U_m, V_m], T_{m+1} = [P_m, sP_ms], V_{m+1} = T_m ∪ vT_m, U_{m+1} = K_m ∪ uK_m, K_m = {w ∈ [T_m, T_m] : 8 | d(w)}.

Conjugation by v or u exchanges the two sections and conjugates them by elements of P₀ and s, or of T₀. It changes d at most by the sign, so the condition 8 | d is kept. So these are compact groups, and they increase with m. Let P, U, V, T be the closures of the unions. By (7) and induction: on P, d ≡ 3ω mod 8; on T, ω is even and 8 | d; on U, ω ≡ 0 mod 4 and D ≡ 4α mod 8; on V, ω ≡ α mod 2 and D ≡ −α mod 8. With h, u, v this gives the types.

*The sections lie in the groups of the table.* The elements of U_{m+1} and V_{m+1} that keep the first bit are K_m and T_m. The sections of P_{m+1}, T_{m+1}, K_m lie in U_m and V_m, P_m and sP_ms, T_m and T_m by definition, and those of T₀ in P₀ and sP₀s. By compactness, the sections of the closure of an increasing union are the closure of the union of the sections.

*They fill them.* By compactness it is enough to reach the elements of each stage.
- T and V: take (k, sks), k ∈ P_m.
- U: for k ∈ T_m the pair (k, k⁻¹t_r) with r = 3ω(k) has d = 0. So it and the reversed pair lie in K_m.
- P: by (G1) each x in U needs a partner y in V with p(y) = ϑ(p(x)), and conversely. On the elements of U and of V that keep the first bit, d takes all values in 8ℤ₂. For U: (1, t₁₂) has d = 8. For V: let b = (t₉, t₉) and z = (b, 1)h^{4/3} ∈ P₂. Then d(z) = 0, ω(z) = 8/3, and (z, 1) ∈ T₃ has d = −8/3. So D takes all values in 4 + 8ℤ₂ on the other elements of U, and all values in −1 + 8ℤ₂ on those of V, and D ↦ 3 − D exchanges these two sets.

*No single generator.* T contains t₁ with (ω, d) = (2/3, 0) and (z, 1) with (ω, d) = (8/9, −8/3). So T is not generated by one element. T is a subgroup of V, it is the group of the sections of U after 0, and U is that of P. A group with one generator has only subgroups and groups of sections with one generator. ∎

**Rows.** Let y be typical for a component of ν, with its Mackey group H ⊂ P_∞ and the transfer φ [SH, Lemma A.4]. The type of H is the type of the component [SH, Lemma A.5]. The group M(y) = φ(y)Hφ(y)⁻¹ depends on y only: it is the left stabiliser of the fibres over y of the invariant sets. So, with the action g of words of Section 6.1,

(R1) M(Sy) = g(y₀)M(y)g(y₀)⁻¹.

(R2) If x starts a run of the letter c and Δx = y, then M(x) is the group of the sections of M(y) after c.

For (R2) see the proof of [SH, Lemma 4.3]. If H moves the first bit, choose k ∈ H such that φ(y)k sends the bit 0 to c, use φ(y)k in place of φ(y), and pass to the elements of H that keep the first bit. For a string R of bits let M(y)|_R be the group of the sections at R of the elements of M(y) that fix R.

*A row cannot carry the groups of Proposition D or E literally.* By (R1) passing one letter c sends an element with p = fρ^D to one with p = fρ^{2c−D}. In Proposition D the generators of ⟨U⟩ and ⟨V⟩ have D = 0 and D = 3, and no odd power changes this. In Proposition E, 4 + 8ℤ₂ goes to −2 + 8ℤ₂ or 8ℤ₂, and neither belongs to U or V.

> **Proposition F.** Let a be a letter, R a finite string and e a bit. Let Y be the set of all y with y₀ = a for which M(y)|_R is *not* of type P with a section of type A1 after e. Let Va be a smooth word that begins with a, such that g(V) fixes R and its section at R moves the first bit. Then ν(Y) ≥ ½ν[Va] > 0.
>
> Suppose that ν is not ergodic, that 𝔟 > 0, and that M takes only finitely many values almost surely. Then there are a, R, e with ν(Y) = 0. So for these a and R there is no such V.

*Proof.* Let y ∈ [Va] and y′ = S^{|V|}y. By (R1) M(y′)|_R is conjugate to M(y)|_R by the section of g(V) at R. This exchanges the two bits. So y or y′ is in Y, and ν[Va] ≤ 2ν(Y). Every smooth word has positive ν-mass [DL, (1.1)].

*Second part.* Let x be the i-th derivative of a point drawn from ν, i ≥ 1; its law has the null sets of ν. Let F_n be generated by x₀ and, for the rows Δʲx with j < n, the place of site 0 in its run and the letter Δ^{j+1}x at site 0. These data are independent for different j. So given F_n, the law of the row y = Δⁿx depends on y₀ only. By (R1) and (R2), M(x) = k(M(y)|_R)k⁻¹, where R and k depend on F_n only. Let δ > 0 be the least positive probability of a value of M(y) given y₀, over both letters y₀. By Lévy's theorem there are n and values of the data F_n for which one value of M(x) has conditional probability above 1 − δ. So for this a = y₀ and R all values of M(y) with y₀ = a, up to a null set, give one group N = M(y)|_R. The shift of the independent data is ergodic and σ(P) = 𝔟 > 0. So, for i large, with positive probability the letter a and the string R occur and a row further down has a component of type P. Prolong R to this row; now N has type P. Its sections do not have type 0, by Lemma 3. So by Lemma 1 it has a section of type A1 after exactly one bit e. ∎

For every a and every R of length at most 23 such a word V exists (computer-assisted: along one smooth word of 600 683 645 letters all strings of 24 bits occur, each with both next letters; see Section 10). **So if ν is not ergodic, 𝔟 > 0 and M has finitely many values, then R has length at least 24.** If X is topologically transitive, V exists for every a and R, and then M cannot have finitely many values; but the transitivity of X is open [OD]. Infinitely many values are not excluded, and so neither are rows whose groups are conjugate to those of Proposition D or E, with a conjugator that moves along the row.

### 6.7 What an improvement needs

In Theorem B(b) and Proposition C the element or the word at the top is chosen by hand. Propositions D and E show that independence of fair labels, with groups that fit together at all levels, does not exclude the share 2/5 either. What is missing is the row: we do not claim that the groups H_i describe the lifts of the component of a row Δⁱx of a smooth sequence. Proposition F uses rows, but it concerns only fields of groups with finitely many values. So an improvement of (d) has to use the smooth rows themselves, or a lower bound for the probability of T → T that comes from them. We have no such bound.

## 7. Laws

| statement | law |
|---|---|
| definition of 𝔟, Lemma 3, (M3) | π: the component of a site drawn from ν |
| Theorem A(a), σ(P), σ(T), left side of (5) | σ: the component of Δⁱx, i ≥ 1. Density e(ξ)/q against π |
| π(A1) = 𝔟/2 | π. Under σ this is not claimed |
| Lemma 4, Theorem A(c) | every law on X, worst case |
| (6a), (6b) | integrals against π; the masses of T and A1 in the last step against σ |
| Theorem B(a) | Haar measure for g, an independent fair column |
| Theorem B(b), Proposition C | one fixed element, a fair column |
| Propositions D, E | independent fair bits, one for each level i ∈ ℤ |
| Proposition F | ν for Y and [Va]; the law of Δⁱx, i ≥ 1, in the second part. Both have the same null sets |

A fair column is not the column of a site drawn from ν. For a site the letter 2 has the probability 2/3 at each level i ≥ 1 of the labels, and the two lifts of a locked law have the weights e(ξ)/3 and 1 − e(ξ)/3. No almost sure statement is carried from fair columns or fair bits to ν.

## 8. What is not claimed, and controls

- It is open whether ν is ergodic. It is open whether 𝔟 > 0, that is, whether ν has balanced components. We also do not know whether 𝔟 can only be 0 or 1.
- Nothing here concerns the Kolakoski sequence K: neither the frequency of 2s, nor which smooth words occur in it. K is one sequence, and no statement for almost all sequences drawn from ν applies to it.
- If ν is ergodic, Theorem A is empty.
- *Letters 1 and 3.* Every ergodic law on the smooth sequences over {1,3} has the eigenvalue −1 [OD, Proposition 8]. So no ergodic law is balanced, and 𝔟 = 0 for the analogous law. The table of Section 1 needs one odd and one even letter and does not apply.
- *Letters 1 and 8.* Lemmas 1 and 2 hold with the same proofs if 2 is replaced by an even letter: in Step 1 of Lemma 2 for the letters 1 and b, b even, a run of b letters 1 gives the product (−1)^{b/2} in place of −1, and this constant drops out in Step 3. Lemma 3 was not checked for {1,8}, and the proof of Lemma 4 uses that the runs have length 1 or 2. So Theorem A is not claimed there.

## 9. Earlier work

*Our notes.* The types, Lemma 1 and the statements quoted in Section 3 are from [SH]. There A1 → T is proved for all laws on X under a hypothesis that is open [SH, Corollary 4.6]; Theorem A(a) says that it holds for almost every component of ν if ν is not ergodic. The laws π and σ and the bound 𝔟 < 1/2 are from [IG]. The letter band 13/9 in Remark 3 of Section 4 is from [LL]. The proof of Theorem A(b) in version 1.1, with the cancellation argument of Lemma 4, is by a further AI research assistant; see the status paragraph. The groups of Propositions D and E were found by a different one. The group H and the transfer φ in Section 6.6 are from [SH]. The homomorphisms and the group of sections in Section 6.1 are from [RE]. The conditional laws in Section 6.2 are close to the type-conditioned law of [RE, Section 11].

*Literature.* Dekking's law is from [De]. For the share of a letter in smooth words the bound 0.5234 of Lemma 4 is weaker than Chvátal's bounds [Ch]. They are the largest shares of a letter on a cycle of finite graphs and need a computation: 64/123 = 0.5203… at depth 8 (see [PC, Sections 1 and 5]), and 0.50084 at depth 22, his best value. [DB, Theorem C] is stronger still. We made no search for the inequality of Lemma 4 outside our own notes. Lifts of an ergodic law to a two-point extension, and coboundaries as the test for ergodicity, are standard. The groups G_n are MacAulay's [Mac]. A cycle of a tree automorphism whose length doubles at every further level is called stable in work on arboreal Galois groups that goes back to Boston and Jones, where the share of the vertices in stable cycles is studied; see the introduction of [EK]. Our free levels are the levels at which the length of a cycle doubles. By (8) no element of P_∞ has a stable cycle. We did not find Theorem A, Theorem B or a bound for the mass of invariant components of this kind. We searched our own notes, a bibliography of the Kolakoski literature and, briefly, the web; MathSciNet and zbMATH were not searched.

## 10. Checks

`check.sh` runs three programs (Python 3, standard library, about ten seconds) and compares the output with `expected/`. No proof depends on them. `code/check.py` tests, in exact arithmetic except for the logarithms in item 7:

1. the types of the lifts of all cyclic words of length at most 9 over {1,2}, five levels down, with coboundaries solved on the cycle; also (Q), and {1,8} for short words;
2. the inequality |I| ≤ |y|/2 − |v| + 7/2 for Lemma 4 on pieces of smooth words; |z| ≤ B, (6a) and the equations that lead to (6b), written level by level, on the lifts of five cyclic words;
3. Theorem B(a): the law of the first n types for all elements of G_n, n ≤ 6;
4. Theorem B(b): the elements of the proof, built by its recursion, for n ≤ 11;
5. Proposition C for one word of 44 letters, six levels, by real expansion;
6. a finite form of Lemma 2 for all pairs of elements of G₅ that keep the first bit;
7. the constants;
8. Proposition D: membership in G_n for n ≤ 6, the table of sections as closed groups at depth 9, the reset string (no shorter string works), and the law of the types for 11 levels, also for n = 1, …, 4 in the remark.

`code/groups.py` tests Proposition E at depth 7, with random elements of the groups, their orders, the congruences of the proof, the sections as groups at depth 6, and the string 01100.

`code/cover.py` tests the statement after Proposition F for strings of 5, 10, 14 and 18 bits. The statement for 24 bits, which gives the number 24 in Section 6.6, needs `check-cover.sh` (C++, about two minutes, not part of `check.sh`).

Periodic sequences are not smooth and never have type 0. So item 1 of `code/check.py` does not test Lemma 3.

## References

- [Ch] V. Chvátal, *Notes on the Kolakoski sequence*, DIMACS Technical Report 93-84, 1993.
- [DB] J. Paglino, *The frequency of 2s in the Kolakoski sequence lies in [0.499975, 0.500025]*, version 2, this repository, [density/density-bound](../../density/density-bound/NOTE.md).
- [De] F. M. Dekking, *What is the long range order in the Kolakoski sequence?*, in: The Mathematics of Long-Range Aperiodic Order, Kluwer, 1997, 115–125.
- [DL] J. Paglino, *The size of windows under Dekking's law on smooth words*, this repository, [measures/dekking-law](../../measures/dekking-law/NOTE.md).
- [DZ] J. Paglino, *A zero-one law for opposite-parity repeats, and Dekking's conjecture*, this repository, [structure/dekking-zero-one](../dekking-zero-one/NOTE.md).
- [EK] Ö. Ejder, D. Koçak, *Settled elements in arboreal Galois groups of quadratic PCF polynomials*, arXiv:2604.04524 (preprint). Introduction read.
- [IG] J. Paglino, *An information gap for the symmetric Kolakoski-type measure, and the exact rate of reverse branch entropy*, this repository, [entropy/information-gap](../../entropy/information-gap/NOTE.md).
- [LL] J. Paglino, *Limit laws of the Kolakoski sequence and its minimal subsystems*, this repository, [structure/limit-laws](../limit-laws/NOTE.md).
- [Mac] N. MacAulay, *Group theory of the Kolakoski sequence*, arXiv:2605.14234 (preprint).
- [OD] J. Paglino, *Letter frequency exactly 1/2, or a 2-adic odometer under every ergodic law on smooth sequences*, this repository, [structure/odometer-dichotomy](../odometer-dichotomy/NOTE.md).
- [PC] J. Paglino, *The passage test for smooth words is complete, and the Chvátal–Nilsson values have the same limit*, this repository, [density/passage-complete](../../density/passage-complete/NOTE.md).
- [RE] J. Paglino, *Random elements of the run-length decoding group*, this repository, [structure/decoding-group-random-elements](../decoding-group-random-elements/NOTE.md).
- [SH] J. Paglino, *The smooth Kolakoski hull: a discrepancy–irreversibility involution, an exact discrepancy transfer, and the invariant measures*, this repository, [structure/smooth-hull](../smooth-hull/NOTE.md).
- [SR] J. Paglino, *Without balanced ergodic laws, short words keep returning*, this repository, [structure/short-returns](../short-returns/NOTE.md).
