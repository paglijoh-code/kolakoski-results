# When do equal pieces occur at both phases? An exact criterion for balanced components of Dekking's law

**Author:** Johnny Paglino

*Version 1.2 (23 December 2026). New: Theorem 10 and Proposition 11 in Section 6. If Dekking's law is not ergodic, the limit for the modulus 4 is less than 0.4174 (version 1.1: at most 0.4727). See `CHANGELOG.md`.*

**Abstract.** A two-sided sequence over {1,2} is smooth if one can take its sequence of run lengths again and again without leaving this alphabet. Cut a large piece of such a sequence into small pieces of height n. How often is the number of runs between two small pieces of the same type not divisible by 4? Under Dekking's law, the mean share of such pairs in ever larger pieces stays bounded below as n grows if and only if the ergodic components symmetric under exchange of 1 and 2 have positive total mass; and it tends to 1/2, its largest possible value, if and only if the law is ergodic. Otherwise the limit is less than 0.4174. These exact criteria decide neither question, and a finite table of shares is no proof of ergodicity. For every shift-invariant law we compute the limit from eigenvalues. Nothing here concerns the Kolakoski sequence K.

**Status.** Proved by hand, with results of our notes [OD], [SR], [FL] and [UR] where cited. Only the number 0.41667 in Theorem 10(c) and the number 0.40001 quoted after that theorem are computer-assisted. Section 6 rests on our note [FL]. The tables are exact computations rerun by `check.sh`; no proof depends on them. *Version 1* (everything except Section 6) was read in full by one independent blind AI referee, who rebuilt the proofs, compared the cited statements with their sources and tested the formulas with a separate program; no gap was found in the results. The repairs asked for, among them one wrong identity in the proof of Proposition 6, are applied and were not read again. Theorem 1 and Corollary 2 had been read before by one AI reader who was not blind; that reader found Lemma M and the formula of Lemma 4. The constant 1/256 in Proposition 6 is due to the blind referee. *Version 1.1* (Corollary 7(a), (b), Lemmas 8 and 9) was read by one independent blind AI referee, who rebuilt the proofs, compared the quotations from [FL], [SR] and [DB] with their sources and tested the finite steps with separate programs; no gap was found. The repairs, on wording and citations, were not read again. *Version 1.2* (Theorem 10, Proposition 11, the constants of Corollary 7(b) and all other changes) was read by one independent blind AI referee, who rebuilt the proofs, compared the statements cited from [FL], [UR] and [DB] with their sources and tested Theorem 10 on short periodic sequences and Proposition 11 with separate programs; no gap was found. The referee's own changes, to this paragraph, to one sentence of "What (d) says" and to the paragraph before Proposition 11, were not read again. *Before that:* Theorem 10 was found by one AI research assistant, with the bounds 2β₂ ≤ 1 − a, 2β₂ < ½ + 𝔟 and β₂ < 67/160. A first AI reader confirmed this line by line and added the term g in (a), the lower bound in (b), the constants in (c), part (d) and Proposition 11. A second AI reader rebuilt all of this and tested Theorem 10 and Proposition 11 with separate programs; no gap was found. Neither of these two was blind, and both read working texts, not the text printed here.

**Disclosure.** This result was discovered with AI research tools, directed by the author.

---

## 1. The result

**In words.** Draw a large tile, that is, a piece of a smooth sequence that lies H rows below one letter, with the natural law of (1.1) below. It is a chain of smaller pieces, the n-cells, and each n-cell has one of 2^{n+1} types. Between the starts of two cells of the same type there is always an even number of runs. Call it their difference of phase. If Dekking's law has no balanced components of positive mass, then on average over the tile and its sites almost all copies of the type of a site stand at the same phase modulo 2^q, for each fixed q, uniformly in H, when n is large. If the balanced components have total mass 𝔟 > 0, then for every n the average share of copies at the other phase modulo 4 has a limit at least 𝔟/2 as H → ∞.

**Sequences.** C exchanges the letters 1 and 2, c̄ = 3 − c, and S is the shift, (Sx)_i = x_{i+1}. X is the space of *smooth* two-sided sequences x over {1,2}: x has finite runs, its sequence of run lengths Δx is again over {1,2}, and so on without end. The run that contains site 0 has index 0 in Δx. A *law* is a shift-invariant Borel probability on X. For y ∈ X and a letter c let E_c(y) ∈ X be the sequence with Δ(E_c(y)) = y whose run number 0 starts at site 0 and has the letter c.

**Cells, types, tiles.** Let x ∈ X and n ≥ 0. The *n-cell* of site 0 is the piece of x that lies n rows below the letter c = (Δⁿx)₀. Its *type* T_n(x) = (c; s₁, …, s_n) lists this letter and the first letters of the piece in the rows Δ^{n−1}x, …, Δx, x. The type v determines the cell as a word; L_n(v) is its length. Let j_n(x) ≥ 0 be the number of sites of the cell to the left of site 0, and F_n the finite σ-field generated by (T_n, j_n). For n ≥ 1 an n-cell consists of whole runs. For H ≥ n every H-cell is a chain of n-cells, and its type determines their types. So F_n ⊂ F_{n+1}, and an H-cell is called a *tile* of height H. For every law, both ends of the n-cell of site 0 recede to infinity almost surely, and the F_n together generate the Borel sets up to null sets [OD, Proposition 12, proof] (stated there for ergodic laws; integrate over the ergodic components).

**Dekking's law** ν [De] is the law under which, for every n, (T_n, j_n) is uniform on all 2·3ⁿ pairs of a type and a position in it [SR, (1.5)]. So under ν the tile of site 0 has the law

P_H(t) = L_H(t)/(2·3^H).  (1.1)

**[law]** Under every law λ, given the type of the H-cell of site 0, the site is uniform in the cell, because λ is shift-invariant. So for every λ we sample a tile with weight proportional to its length, then a uniform site in it.

**The share.** Let q ≥ 2 and H ≥ n ≥ 1. Draw x from a law λ. In the H-cell of site 0 choose one n-cell uniformly among those of the type T_n(x), the n-cell of site 0 included. Let N be the number of runs of x between the starts of the two cells, and

φ_{n,H}(λ) = Pr(2^q does not divide N).

(The dependence on q is not shown.) N is always even, since runs alternate in letter and cells of equal type start with the same letter. For λ = ν this is a finite computation.

**Balanced components.** An ergodic law ξ is *balanced* if C_*ξ = ξ. Then for ξ-almost every x both letters have frequency 1/2. For a law ξ let D_*ξ be the law of Δx when x is drawn from ξ conditioned on a run start at site 0. It is a law, and ergodic if ξ is. **[law]** For x drawn from ξ itself, Δx has the density y₀/𝔼[y₀] with respect to D_*ξ; so the two laws have the same null sets. A number ω is an *eigenvalue* of an ergodic law θ if there is a measurable f ≠ 0 with f∘S = ωf θ-almost everywhere. Let **𝔟** be the total mass of the balanced laws in the ergodic decomposition of ν. Whether 𝔟 > 0 is open; if ν is ergodic, then 𝔟 = 1.

For a law λ and j ≥ 2 let B_j(λ) be the mass of the ergodic components ξ of λ for which D_*ξ does not have the eigenvalue e^{2πi/2^j}, and

β_q(λ) = Σ_{j=2}^{q} 2^{−(q+1−j)}·B_j(λ).

> **Theorem 1.** Let q ≥ 2.
>
> (a) Let λ be any law. For every n ≥ 1, φ_{n,H}(λ) does not decrease when H grows; let φ_n(λ) be its limit for H → ∞. Then φ_n(λ) does not increase when n grows, and φ_n(λ) → β_q(λ) as n → ∞.
>
> (b) For Dekking's law, β_q(ν) ≥ (1 − 2^{1−q})·𝔟, and β_q(ν) = 0 if 𝔟 = 0.

So φ_n(λ) = sup_{H≥n} φ_{n,H}(λ) ≥ β_q(λ) for every n, and φ_{n,H}(λ) ≤ 1 − 2^{1−q} always, since N is even (see (2.1)).

> **Corollary 2.** These are equivalent:
> - (i) 𝔟 > 0;
> - (ii) for every q ≥ 2, φ_n(ν) is bounded below by a positive constant for all n;
> - (iii) for one q ≥ 2 there are δ > 0, infinitely many n and heights H_n ≥ n with φ_{n,H_n}(ν) ≥ δ.
>
> If 𝔟 = 0, then sup_{H≥n} φ_{n,H}(ν) → 0 as n → ∞, for every q.

*Proof from Theorem 1.* (i) ⟹ (ii): φ_n(ν) ≥ β_q(ν) ≥ (1 − 2^{1−q})𝔟. (ii) ⟹ (iii) is clear. (iii) ⟹ (i): φ_n(ν) ≥ φ_{n,H_n}(ν) ≥ δ for infinitely many n, so β_q(ν) ≥ δ, and 𝔟 > 0 by (b). The last sentence is (a) with β_q(ν) = 0. ∎

*Remarks.* 1. The criterion is 𝔟 > 0 in other words. In (iii) one height H_n for each n is enough, and no rate is asked. We have no lower bound for φ_n(ν) that is uniform in n.

2. *Existence for some law.* A balanced ergodic law exists if and only if β_q(λ) > 0 for some law λ and some q ≥ 2. If ξ is balanced, then D_*ξ lacks each e^{2πi/2^j} (end of Section 3), and β_q(ξ) = 1 − 2^{1−q}. Conversely, if β_q(λ) > 0, some ergodic law lacks one of these eigenvalues, and a balanced ergodic law exists by [OD, Theorem 1].

## 2. The share is monotone

Let R(k) be the number of run starts at the sites 1, …, k of a tile whose first site is number 0. If a cell starts at offset k of a tile, then R(k) is the number of runs of the tile before this cell. We call R(k) mod 2^q the *phase* of the cell. For a tile t let p_t(v) be the share of its sites that lie in n-cells of type v, and p_t(a|v) the share of the copies of v whose phase is a ∈ ℤ/2^q. All copies of v have the same length. So, given the tile and T_n(x) = v, the cell of site 0 is uniform among the copies of v. The second cell is uniform and independent of it. Hence

φ_{n,H}(λ) = 𝔼 Σ_v p_t(v)·(1 − Σ_a p_t(a|v)²), t = tile of site 0.  (2.1)

The phases of the copies of v have one parity, so at most 2^{q−1} of them occur, and φ_{n,H} ≤ 1 − 2^{1−q}. Equation (2.1) also shows

φ_{n,H}(λ) = Σ_t λ(T_H = t)·c_n(t) with numbers c_n(t) that do not depend on λ.  (2.2)

> **Lemma M.** Let λ be a law and q ≥ 2. (1) If H ≥ n + 1, then φ_{n+1,H}(λ) ≤ φ_{n,H}(λ). (2) If H ≥ n, then φ_{n,H}(λ) ≤ φ_{n,H+1}(λ).

*Proof.* For a probability p on ℤ/2^q write ‖p‖² = Σ_a p(a)². This is a convex function of p, and it does not change when p is translated.

Let e_H(x) ∈ ℤ/2^q be the number of run starts in the H-cell of site 0 at the sites after its first site, up to and including site 0. Let v be a type and R_v(j) the number of run starts at the offsets 1, …, j of the word v. If T_n(x) = v and j_n(x) = j, then e_H(x) is the phase of the n-cell of site 0 plus R_v(j). Given T_H = t, T_n = v and j_n = j, this cell is uniform among the copies of v in t, because each copy has exactly one site at offset j. So the conditional law of e_H given (T_H, F_n) is a translate of p_t(·|v), and by (2.1)

φ_{n,H}(λ) = 1 − 𝔼‖law(e_H | T_H, F_n)‖².  (2.3)

(1) For a σ-field G, 𝔼‖law(e_H | G)‖² = Σ_a 𝔼[Pr(e_H = a | G)²]. By Jensen's inequality for conditional means it does not decrease when G is replaced by a larger σ-field. Apply this to σ(T_H, F_n) ⊂ σ(T_H, F_{n+1}).

(2) Let I be the number of the H-cell of site 0 inside its (H+1)-cell. T_{H+1} and I determine T_H. They also determine the number of run starts between the first site of the (H+1)-cell and the first site of the H-cell, the latter included. So e_{H+1} is e_H plus a function of (T_{H+1}, I). Given T_{H+1} and I the site is uniform in the H-cell number I, as it is given T_H alone. So the conditional law of e_{H+1} given (T_{H+1}, I, F_n) is a translate of the conditional law of e_H given (T_H, F_n). Hence

𝔼‖law(e_{H+1} | T_{H+1}, I, F_n)‖² = 𝔼‖law(e_H | T_H, F_n)‖².

The conditional law of e_{H+1} given (T_{H+1}, F_n) is the conditional mean of the one that is given I as well. By convexity 𝔼‖law(e_{H+1} | T_{H+1}, F_n)‖² is at most the left side. Now use (2.3). ∎

So φ_n(λ) = lim_{H→∞} φ_{n,H}(λ) exists, and it does not increase in n: let H → ∞ in (1).

## 3. The limit for an ergodic law

Let r(x) = 1 if a run of x starts at site 1, that is x₀ ≠ x₁, and r(x) = 0 otherwise. Let ξ be an ergodic law. A *transfer mod 2^j* on ξ is a measurable h: X → ℤ/2^j with h(Sx) = h(x) + r(x) for ξ-almost every x. If h is a transfer mod 2^j, then h mod 2^i is one mod 2^i for i ≤ j. A transfer mod 2 always exists: h(x) = 1 if x₀ = 2, and 0 if x₀ = 1. Fix q ≥ 2, let **m**, 1 ≤ m ≤ q, be the largest j ≤ q for which a transfer mod 2^j exists, and let h be a transfer mod 2^m.

**Lemma 3 (the skew product).** On X × ℤ/2^q with the product of ξ and the uniform law let S̃(x,e) = (Sx, e + r(x)). Its ergodic components are the laws given by conditioning on the 2^m sets {e ≡ h(x) + κ mod 2^m}, κ ∈ ℤ/2^m. In each of them x has the law ξ, and given x, e is uniform on 2^{q−m} values.

*Proof.* This is the standard argument for finite cyclic extensions. The function e − h(x) mod 2^m is invariant. We show that every bounded invariant F is a function of it. Put ζ = e^{2πi/2^q} and write F(x,e) = Σ_k h_k(x)ζ^{ke}, k ∈ ℤ/2^q. Invariance means h_k(Sx)ζ^{kr(x)} = h_k(x) for all k. Let h_k ≠ 0 and let 2^j be the order of ζ^k. Then |h_k| is constant, and h_k^{2^j} is invariant, hence constant. So h_k = c·ζ^{−kg} with a constant c and a measurable g: X → ℤ/2^j, and g(Sx) = g(x) + r(x) mod 2^j. So g is a transfer mod 2^j, and j ≤ m. Now g − h mod 2^j is invariant, hence constant, and h_k(x)ζ^{ke} = c′ζ^{k(e−h(x))} depends on e − h(x) mod 2^j only. The last statement is clear. ∎

> **Lemma 4.** For every n ≥ 1
> φ_n(ξ) = 1 − 2^{m−q}·𝔼_ξ Σ_{c∈ℤ/2^m} ξ(h = c | F_n)².
> So φ_n(ξ) ≥ 1 − 2^{m−q}, and φ_n(ξ) → 1 − 2^{m−q} as n → ∞.

*Proof.* For a type v let V be the event that an n-cell of type v starts at site 0, and let ξ(V) > 0. In the component κ of Lemma 3 the event "V and e = a" has the mass 2^{m−q}·ξ(V, h ≡ a − κ mod 2^m). By Birkhoff's theorem for S̃ and its inverse, for almost every point (x,e) of the component this is the frequency of the sites k ≥ 0, and also of the sites k ≤ 0, at which a copy of v starts and the second coordinate is a. An exceptional null set in X × ℤ/2^q has null sections. So for ξ-almost every x this holds for the point (x, 0), with κ = κ(x). Both ends of the H-cell of x recede as H → ∞. So the frequencies inside the H-cell converge to the same numbers, whatever the ratio of the two parts to the left and right of site 0 is.

The phase counted from the start of the tile differs from the second coordinate by a constant of the tile. This is a translation of ℤ/2^q. It permutes the classes mod 2^m and does not change Σ_a p_t(a|v)². So for ξ-almost every x, as H → ∞, p_t(v) → ξ(T_n = v), and

Σ_a p_t(a|v)² → Σ_{a∈ℤ/2^q} (2^{m−q}·ξ(h ≡ a − κ | V))² = 2^{m−q}·Σ_{c∈ℤ/2^m} ξ(h = c | V)²,

since each class mod 2^m has 2^{q−m} members. Types with ξ(V) = 0 do not occur, almost surely. By (2.1) and bounded convergence

φ_n(ξ) = 1 − 2^{m−q}·Σ_v ξ(T_n = v)·Σ_c ξ(h = c | V)².

If T_n(x) = v and j_n(x) = j, then h(x) is h at the start of the cell plus R_v(j). So by invariance ξ(h = · | T_n = v, j_n = j) is a translate of ξ(h = · | V), and the sums of squares agree. This is the formula. The inner sum is at most 1. The F_n increase and generate the Borel sets up to null sets. So by Lévy's theorem ξ(h = c | F_n) → 1[h = c] almost surely, and the sum tends to 1. ∎

**Free and locked laws.** An ergodic law θ is *locked* if −1 is an eigenvalue of θ, and *free* otherwise. We use [OD, Lemma 3], in the form [SR, (L1), (L2)], for an ergodic law ξ and θ = D_*ξ. Let y = Δx and c = x₀, seen from a run start of x.

- (L1) If θ is free, then ξ is balanced, and (y, c) has the law θ × fair coin.
- (L2) If θ is locked, then ξ is not balanced, and c is almost surely a function c(y) of y.

So ξ is balanced if and only if D_*ξ is free.

**Lemma 5.** Let j ≥ 2 and ω = e^{2πi/2^j}. Then ξ has a transfer mod 2^j if and only if θ = D_*ξ has the eigenvalue ω.

*Proof.* Let f(Sy) = ωf(y), f ≠ 0. Then f^{2^j} is invariant, hence a constant, and not 0. So f = c·ω^{a} with a measurable a: X → ℤ/2^j, and a(Sy) = a(y) + 1. Put h(x) = a(Δx). **[law]** This is defined for ξ-almost every x, since Δx has the null sets of θ. As Δ(Sx) = SΔx if r(x) = 1 and Δ(Sx) = Δx if r(x) = 0, h is a transfer mod 2^j.

Conversely let h be a transfer mod 2^j on ξ. It is constant on runs. Put G(y,c) = h(E_c(y)). From the start of a run of E_c(y) to the start of the next one, exactly one run start is met, and the next run start shows the pair (Sy, c̄). So G(Sy, c̄) = G(y,c) + 1.

*θ locked.* By (L2), c(Sy) is the other letter than c(y). So ω^{G(y,c(y))} is an eigenfunction for ω.

*θ free.* We show that this case is impossible. Put ε(1) = −1, ε(2) = 1 and write ω^{G(y,c)} = u₀(y) + u₁(y)ε(c). By (L1) both values of c occur for almost every y. Comparing the parts that are even and odd in c, we get u₀(Sy) = ωu₀(y) and u₁(Sy) = −ωu₁(y). One of u₀, u₁ is not 0; its absolute value is constant. As j ≥ 2, the number 2^{j−1} is even and ω^{2^{j−1}} = (−ω)^{2^{j−1}} = −1. So the power 2^{j−1} of this function is an eigenfunction for −1, and θ is locked, a contradiction. ∎

In particular a free θ has none of the eigenvalues e^{2πi/2^j}, j ≥ 1: the power 2^{j−1} of an eigenfunction would be one for −1. For j = 1 the lemma is false, since every law has a transfer mod 2.

## 4. Proof of Theorem 1

**(a)** Monotonicity is Lemma M. First let λ = ξ be ergodic, with m as in Section 3. By Lemma 5, for 2 ≤ j ≤ q, D_*ξ lacks the eigenvalue e^{2πi/2^j} exactly if j > m. So

β_q(ξ) = Σ_{j=m+1}^{q} 2^{−(q+1−j)} = Σ_{i=1}^{q−m} 2^{−i} = 1 − 2^{m−q},

and φ_n(ξ) → β_q(ξ) by Lemma 4. Each φ_{n,H}(ξ) is a finite linear combination of the masses ξ(T_H = t), by (2.2). So φ_n(ξ) and its limit 1 − 2^{m−q} are Borel functions of ξ. The limit determines m. So the sets of ergodic laws in the definition of B_j are Borel sets.

Now let λ be any law. Given its tile the site is uniform under every law; so by (2.2) φ_{n,H}(λ) is the integral of φ_{n,H}(ξ) over the ergodic components ξ of λ. By monotone convergence in H the same holds for φ_n, and by monotone convergence in n the limit of φ_n(λ) is the integral of β_q(ξ), which is β_q(λ).

**(b)** Let ξ be a balanced component of ν. Then D_*ξ is free. So it lacks each e^{2πi/2^j}, j ≥ 1 (end of Section 3). So B_j(ν) ≥ 𝔟 for all j ≥ 2, and Σ_{j=2}^{q} 2^{−(q+1−j)} = 1 − 2^{1−q}.

Let 𝔟 = 0, and let π be the law of the ergodic component of ν. A *lift* of an ergodic law θ is an ergodic law ξ with D_*ξ = θ, and a k-step lift is obtained by k lifts, k ≥ 0. By [SR, (C2), (C3)] for π-almost every θ all k-step lifts of θ are locked. By [SR, (C1)], applied twice, for π-almost every ξ the law θ = D_*²ξ has this property. **[law]** (C1) says that the law of D_*ξ, ξ drawn from π, has a positive density with respect to π; only null sets are carried over. For such a θ [SR, Lemma A] gives a measurable h: X → ℤ/2^q with

h(Sz) − h(z) = z₀ mod 2^q for θ-almost every z.

Let y be drawn from D_*ξ. **[law]** The law of Δy has the null sets of θ. Let j(y) be the number of sites between the start of the run of y that contains site 0 and site 0, and a(y) = h(Δy) + j(y) mod 2^q. Inside a run j grows by 1 and Δy stays. From the last site of a run to the next run, j falls by (Δy)₀ − 1 and h(Δy) grows by (Δy)₀. So a(Sy) = a(y) + 1 almost everywhere. Hence D_*ξ has the eigenvalue e^{2πi/2^q} and its powers e^{2πi/2^j}, j ≤ q. So B_j(ν) = 0 for 2 ≤ j ≤ q, and β_q(ν) = 0. ∎

## 5. The alphabet {1,3}: the second half of (b) fails

Smooth sequences over {1,3} are defined in the same way, with 3 for 2. Now c̄ = 4 − c, and Σ L_n(v) = 2·4ⁿ. The analogue ν′ of Dekking's law makes (T_n, j_n) uniform on the 2·4ⁿ pairs. (Under a law P_H as in (1.1), with 4 for 3, every pair (T_n, j_n), n < H, comes from exactly four pairs (T_{n+1}, j_{n+1}): choose the letter c′ of the row above and one of the c′ places in its run; the other letters of the type are then determined, and the sum of the c′ is 4. So the pairs are uniform for all n ≤ H. As H → ∞ short tiles have probability tending to 0, so the limit is a shift-invariant law ν′.) Sections 2 and 3 and part (a) of Theorem 1 use no property of the letter 2: [OD, Lemma 3] and the proof of [OD, Proposition 12] hold for every alphabet of two positive integers. No ergodic law over {1,3} is balanced [OD, Proposition 8]. But the share does not tend to 0:

> **Proposition 6.** Over {1,3} with q = 2, φ_{n,n+3}(ν′) ≥ 1/256 for every n ≥ 1. So β₂(ν′) ≥ 1/256, although no ergodic law is balanced.

So the implication "𝔟 = 0 ⟹ β_q = 0" is false over {1,3}. In the proof for {1,2} the odd sum of the two letters enters through [SR, Lemma A], which rests on the divisibility lemma [OD, Lemma 4]. The inequality β_q ≥ (1 − 2^{1−q})𝔟 holds, with nothing to say, since 𝔟 = 0.

*Proof.* For t ∈ {1,3}^m let t̄ be the string with all entries exchanged, and ℓ_m(c;t) the length of the word m rows below the letter c with the first letters t. A word over {1,3} has the parity of its length equal to that of its sum. So all ℓ_m(c;t) are odd, and when a row passes one cell, all first letters are exchanged: along a row the first letters of the cells are t, t̄, t, t̄, …. The four numbers

A = ℓ_m(1;t) + ℓ_m(1;t̄), B = ℓ_m(3;t) + ℓ_m(3;t̄), C = ℓ_m(3;t) + ℓ_m(1;t̄), D = ℓ_m(1;t) + ℓ_m(3;t̄)

are even, and A + B = C + D.

*Claim: for every m and t, two or four of them are 2 mod 4.* By A + B = C + D their number is even. Suppose that all four are 0 mod 4 for the string (t₁, t′) of length m + 1. We have

ℓ_{m+1}(1; t₁t′) = ℓ_m(t₁; t′), ℓ_{m+1}(3; t₁t′) = 2ℓ_m(t₁; t′) + ℓ_m(t₁; t̄′),  (5.1)

and the same for t̄₁, t̄′. From A ≡ C we get ℓ_{m+1}(1;t₁t′) ≡ ℓ_{m+1}(3;t₁t′), so ℓ_m(t₁;t′) + ℓ_m(t₁;t̄′) ≡ 0. From A ≡ D in the same way ℓ_m(t̄₁;t̄′) + ℓ_m(t̄₁;t′) ≡ 0. And A ≡ 0 is ℓ_m(t₁;t′) + ℓ_m(t̄₁;t̄′) ≡ 0 mod 4. So three of the four sums for t′ are 0 mod 4, hence all four. Going down to m = 0 we get 1 + 1 ≡ 0 mod 4, a contradiction.

*The tiles.* Three rows below the letter 3, with the first letters 3, 3, 1, lies the word

W = 111333111313111333111

of 21 letters. For s ∈ {1,3}ⁿ let t_s be the tile of height n + 3 with the type (3; 3, 3, 1, s). Its n-cells lie below the letters of W, and their first letters are s, s̄, s, …. The number of runs of an n-cell of type (c; s) is ℓ_{n−1}(c; s⁻), where s⁻ is s without its last entry. In each of the words 111, 333 and 313, which occur in W, the first and the third letter carry cells of the same type. The number of runs between the starts of these two cells is A for 111 and B for 333. For 313 it is C or D, one of them in t_s and the other one in t_{s̄}, because the first letter of 313 in W carries the same first letters s̄ in t_s and s in t_{s̄}. Here A, …, D belong to m = n − 1 and t = s⁻.

*Both phases.* Consider the two tiles t_s and t_{s̄} together. By the claim A, or B, or both C and D are 2 mod 4. In the first case copies of (1;s) in one of the two tiles, and copies of (1;s̄) in the other, occur at two phases that differ by 2 mod 4. In the second case the same holds for (3;s) and (3;s̄), and in the third case for (3;s̄) in t_s and (3;s) in t_{s̄}. By (5.1) ℓ_n(3;s) ≥ ℓ_n(1;s). So in each case the cells of these types have together at least ℓ_n(1;s) + ℓ_n(1;s̄) sites.

*The bound.* If a type v has K ≥ 2 copies in a tile t and they do not all have the same phase mod 4, then 1 − Σ_a p(a|v)² ≥ 2·(1/K)(1 − 1/K) ≥ 1/K. As p_t(v) = K·L_n(v)/L_H(t), this type contributes at least P_H(t)·L_n(v)/L_H(t) = L_n(v)/(2·4^{n+3}) to (2.1). Sum over the pairs {s, s̄}. It remains to compute Σ_s ℓ_n(1;s). The two words with run lengths w and first letters 1 and 3 have the same length, the sum of the letters of w. One row lower their lengths are their letter sums, and these add up to 4 times that length. So ℓ_{n+1}(1; s₁…s_{n−1}1c) + ℓ_{n+1}(1; s₁…s_{n−1}3c) = 4ℓ_n(1; s₁…s_{n−1}c) for n ≥ 1 and c ∈ {1,3}; here the last letter c does not matter. Summing over s₁, …, s_{n−1} and c, and starting from Σ_s ℓ₁(1;s) = 2, we get Σ_{s∈{1,3}ⁿ} ℓ_n(1;s) = 2·4^{n−1}. So

φ_{n,n+3}(ν′) ≥ 2·4^{n−1}/(2·4^{n+3}) = 1/256.

By Theorem 1(a), φ_n(ν′) ≥ φ_{n,n+3}(ν′) for all n, and β₂(ν′) = lim φ_n(ν′) ≥ 1/256. ∎

The constant is far from sharp; see the second table below.

## 6. Ergodicity of Dekking's law

In this section q ≥ 2 is again the exponent of the modulus, and the alphabet is {1,2}. We use our note [FL], which studies ν under the assumption that it is not ergodic.

**Notation.** Let Ξ be the ergodic component of a point drawn from ν, π its law, and e(ξ) the mean letter of a law ξ. By [FL, (M1), (M2)] D_*^iΞ has the law σ(dξ) = (2e(ξ)/3)·π(dξ) for every i ≥ 1, π is invariant under C, and e(C_*ξ) = 3 − e(ξ). **[law]** So σ and π have the same null sets, and by the definition of B_j

B_j(ν) = σ{θ : θ lacks the eigenvalue e^{2πi/2^j}}.  (6.1)

A function φ = ±1 on X is a *coboundary* for an ergodic law η if g∘S = φg η-almost everywhere for some measurable g = ±1. Let χ₁(y) = −1 if y₀ = 1 and χ₁(y) = 1 if y₀ = 2, and χ₂ = −χ₁. In Corollary 7, Lemma 8, Theorem 10 and their proofs the word *type* is used for laws, and in Proposition 11 for groups. In Lemma 9 and its proof it means the type of a cell, as in Section 1. A free law has type 0 if neither χ₁ nor χ₂ is a coboundary for it, type A1 if χ₁ is one, and type A2 if χ₂ is one. (Not both, since χ₁χ₂ = −1 is not one.) A locked law has type T if χ₁ and χ₂ are coboundaries for it, and type P otherwise. C exchanges A1 and A2. A lift of θ is an ergodic ξ with D_*ξ = θ; a free law has exactly one.

*If ν is not ergodic*, the following holds.

- (F1) For π-almost every ξ no k-step lift of ξ, k ≥ 0, has type 0 [FL, Lemma 3].
- (F2) For π-almost every η of type A1 the lift of η has type T [FL, Theorem A(a)].
- (F3) π(free laws) = 𝔟 [FL, Section 4, proof of (b)]. By (F1) and the symmetry C, π(A1) = 𝔟/2.

Moreover 1.4766 < e(ξ) < 1.5234 for every law ξ on X [FL, Lemma 4]. Put ε₀ = σ(A1) − 𝔟/2. As |2e/3 − 1| ≤ 0.0156, we have |ε₀| ≤ 0.0078·𝔟 and σ(A1) ≥ 0.4922·𝔟.

> **Corollary 7.** (a) These are equivalent: ν is ergodic; β_q(ν) = 1 − 2^{1−q} for one q ≥ 2; β_q(ν) = 1 − 2^{1−q} for every q ≥ 2; φ_n(ν) = 1 − 2^{1−q} for one q ≥ 2 and all n ≥ 1. For q = 2 the number is 1/2.
>
> (b) If ν is not ergodic, then 𝔟 ≤ 2 − 4β₂(ν) − 2ε₀, and β_q(ν) ≤ 1 − 2^{1−q} − 2^{1−q}·0.4922·𝔟 for every q ≥ 2.
>
> (c) If ν is not ergodic, then β₂(ν) < 0.4174.

The value 1 − 2^{1−q} is the largest possible one by (2.1). Part (c) is contained in Theorem 10 below. So β₂(ν) lies in [0, 0.4174) or is 1/2. In particular ν is ergodic if, for q = 2, φ_{n,H_n}(ν) ≥ 0.4174 for infinitely many n and some heights H_n ≥ n, since φ_{n,H_n}(ν) ≤ φ_n(ν) and φ_n(ν) → β₂(ν); and ν is not ergodic if φ_n(ν) < 1/2 for a single n.

**What this gives, and what it does not.** The corollary puts ergodicity of Dekking's law into terms of finite counts: count the runs between equal pieces modulo 4. But it does not bring a proof by computer into reach. For fixed n the share φ_{n,H}(ν) does not decrease when H grows, so each computed value is a lower bound for φ_n(ν), for this one n. As n grows, φ_n(ν) can only fall, and the question is where it ends. A finite table bounds φ_n(ν) from below for finitely many n, and we know no lower bound for φ_{n+1}(ν) in terms of φ_n(ν). So a finite table is no proof of ergodicity, however close to 1/2 its entries are. Nor do such values disprove it: for that we would need an upper bound for φ_n(ν), that is, for all H at once.

**Lemma 8.** Suppose that ν is not ergodic. For π-almost every η of type A1 the lift ξ of η has the eigenvalue i = e^{2πi/4}.

*Proof.* Seen from a run start, a point x of a lift is the pair (y, c) = (Δx, x₀). The next run start is R(y, c) = (Sy, c̄), y₀ sites later. If y has a free law, then (y, c) has this law times a fair coin by (L1), and R is ergodic. By (F2), (F1) and the invariance of π under C, π-almost every η of type A1 has two properties: ξ has type T, and the lifts of the lift ξ′ of C_*η do not have type 0. Fix such an η and g = ±1 with g(Sy) = χ₁(y)g(y).

*Step 1: from type T.* As ξ has type T, by [FL, Lemma 1(a)] there is h = ±1 with h(S²y) = χ₁(y)h(y). Then h·(h∘S) solves the same equation as g. By ergodicity g = ±h·(h∘S). So g or −g is a coboundary for η.

*Step 2: from the other lift.* (This is Step 2 of the proof of [FL, Lemma 2], written out.) C_*η has type A2: g′ = g∘C satisfies g′(Sy) = χ₂(y)g′(y) for C_*η-almost every y. By [FL, Lemma 1] ξ′ has type P, and its two lifts have the types A1 and A2, since they do not have type 0. Take one of them. It gives a measurable a with values in {1,2}, defined ξ′-almost everywhere, with a(Sz) = 3 − a(z), and by [FL, Lemma 1(b)] for ℓ = 1 or ℓ = 2 the function ψ is a coboundary for ξ′, where ψ(z) = −1 if z₀ = 1 and a(z) = ℓ, and ψ(z) = 1 otherwise.

Take the product of ψ over the y₀ sites of the run that starts at (y, c). If c = 2, it is 1. If c = 1 and y₀ = 2, then a takes both values on the run, and it is −1. If c = 1 and y₀ = 1, it is −1 if a(E₁(y)) = ℓ, and 1 otherwise. Now F(y, c) = (−1)^{a(E_c(y))} satisfies F∘R = χ₁F, since a changes y₀ times. The function (−1)^c g′(y) satisfies the same equation, because c changes and χ₂ = −χ₁. By ergodicity of R, F is this function up to a constant sign. So in the third case the product is t·g′(y) with a constant t = ±1.

Hence there is G = ±1 with G(Sy, 1) = G(y, 2) and G(Sy, 2) = τ′(y)G(y, 1), where τ′(y) = t·g′(y) if y₀ = 1 and τ′(y) = −1 if y₀ = 2. So G(S²y, 1) = τ′(y)G(y, 1) for C_*η-almost every y. Put k(y) = G(Cy, 1). As g′(Cy) = g(y), for η-almost every y

k(S²y) = τ(y)k(y), with τ(y) = −1 if y₀ = 1, and τ(y) = t·g(y) if y₀ = 2.

Put w = k·(k∘S). Then w∘S = (k∘S)·τk = τw. So τ is a coboundary for η.

*Step 3: together.* Let ϑ(y) = g(y) if y₀ = 1, and ϑ(y) = −1 if y₀ = 2. If t = 1, then ϑτ = −g. If t = −1, then ϑτ is −g for y₀ = 1 and g for y₀ = 2, so ϑτ = gχ₁. The functions τ and χ₁ are coboundaries, and g is one up to a sign. So there are δ = ±1 and u = ±1 with u(Sy) = δϑ(y)u(y).

*Step 4: the eigenfunction.* Put κ(1) = 1, κ(−1) = i and f(y, c) = u(y)·κ(g(y)). If y₀ = 1, then g(Sy) = −g(y), and κ(−g)/κ(g) = i·g, both for g = 1 and for g = −1. So f(R(y,c)) = δ·g(y)·i·g(y)·f(y,c) = δ·i·f(y,c). If y₀ = 2, then g(Sy) = g(y), and f(R(y,c)) = −δ·f(y,c). In both cases

f∘R = δ·i^{y₀}·f.

If δ = −1, replace f by (−1)^c f; as c changes at each step, now f∘R = i^{y₀}f. For the site number r of the run that starts at (y, c), 0 ≤ r < y₀, let Φ = i^r·f(y, c). Then Φ∘S = iΦ, inside a run and at its end, and |Φ| = 1. ∎

**Lemma 9 (contraction).** Let q = 2, and let A_n be the number 𝔼_ν[−log₂ f_n(T_n(x); Ξ)] of [SR, Section 5], where f_n(v; ξ) is the conditional ξ-probability that an n-cell has type v, given that it starts at site 0. For every M ≥ 2

Σ_{n=2}^{M} φ_n(ν) ≤ 6·ln 2·A_{M+2}. Hence β₂(ν) ≤ 6·ln 2·𝔟.

*Proof. The law.* Fix r ≥ 1. A tile of height r + n is given by its upper type u (a letter and r first letters), which determines the word W of the letters above its n-cells, and by n further first letters. The marked n-cell is given by its place I in W, and its type is (W_I; s₁, …, s_n). Under ν the triple (u, I, s₁…s_n) has the probability L_n(W_I; s₁…s_n)/(2·3^{r+n}). The length L_n does not depend on s_n; we leave out this last letter where it does not matter. Two words with the same run lengths and the first letters 1 and 2 are complementary, so their letter sums add up to 3 times their length. Hence the sum of L_n over s_{n−1} ∈ {1,2} is 3L_{n−1} [SR, (1.2)]. It follows that the law of (u, I, s₁…s_m) is the same for all n ≥ m + 1. **[law]** So we may use one law for all heights n: an upper type u, a place I in W and an infinite string s₁s₂…. The conditional probability of s_m = b, given u, I and s₁…s_{m−1}, is L_{m+1}(W_I; s₁…s_{m−1}b)/(3L_m(W_I; s₁…s_{m−1})), and it is at least 1/3, because it is the letter sum of a word divided by 3 times its length.

*The copies.* Let U be the word of W between the place I and another place J, I included and J not (J > I; for J < I exchange the roles). Let U₀ = U, and let U_m be the word m rows below U with the first letters that belong to it, L_m(U) = |U_m|. Crossing U changes the first letter number m exactly if L_{m−1}(U) is odd. So the cells at I and J have the same type at height n if and only if W_I = W_J and L₀(U), …, L_{n−1}(U) are even, and then the number of runs between them is N = L_{n−1}(U). (For J < I the first letters at J are the same, as the types are equal.) L_{n−1}(U) depends on s₁, …, s_{n−2} only. Let n ≥ 2, let 𝒢_n be the σ-field of (u, I, s₁…s_{n−2}), K_n the number of places J with the same type as I at height n, I included, and V_n the number of those among them with N ≡ 2 mod 4. Both are functions of 𝒢_n, and φ_{n,n+r}(ν) = 𝔼[V_n/K_n].

*One pair.* Let J be counted by V_n. The two words U_{n−1} for s_{n−1} = 1, 2 are complementary, of the even length N. Let O and E be the letter sums of U_{n−1} at the odd and at the even places. For the two choices the values of O add up to 3N/2, and so do those of E. With b = s_n, L_{n+1}(U) = bO + b̄E. So for fixed b the two values of L_{n+1}(U) add up to (b + b̄)·3N/2 = 9N/2, which is odd. (This is [SR, (7.1)] for m = n − 1.) Hence for each b there is one letter a(b) such that L_{n+1}(U) is odd for s_{n−1} = a(b), s_n = b. Given 𝒢_n, the probability that L_{n+1}(U) is odd is Pr(s_{n−1} = a(1), s_n = 1) + Pr(s_{n−1} = a(2), s_n = 2). If a(1) = a(2) = a, this is Pr(s_{n−1} = a) ≥ 1/3. If a(1) ≠ a(2), it is at least ⅓Pr(s_{n−1} = 1) + ⅓Pr(s_{n−1} = 2) = 1/3. If L_{n+1}(U) is odd, J is not counted by K_{n+2}. So

𝔼[K_{n+2} | 𝒢_n] ≤ K_n − V_n/3.

*The sum.* As K_{n+2} ≥ 1, Jensen's inequality for the logarithm and ln(1 − z) ≤ −z give

𝔼 ln K_{n+2} ≤ 𝔼 ln K_n − ⅓φ_{n,n+r}(ν).

Add this over the even n ≤ M and over the odd n ≤ M. K_n does not increase in n, and 1 ≤ K_n ≤ |W|. So each of the two sums of φ_{n,n+r} is at most 3𝔼 ln(|W|/K_{M+2}), and

Σ_{n=2}^{M} φ_{n,n+r}(ν) ≤ 6·𝔼 ln(|W|/K_{M+2}).  (6.2)

*r → ∞.* Put n′ = M + 2 and take the site x in the row n′ levels below W; this is allowed, since K_{n′} depends on s₁…s_{n′−2} only. Then K_{n′}/|W| is the share, by number, of the cells of type T_{n′}(x) among the n′-cells in the tile of x. By Birkhoff's theorem in both directions it tends to f_{n′}(T_{n′}(x); Ξ) for ν-almost every x. The logarithms are uniformly integrable: a type whose share by number is at most z has at most the share 2^{n′}z of the sites, because lengths of n′-cells lie between 1 and 2^{n′}. There are 2^{n′+1} types, and the site is uniform in its tile. So Pr(K_{n′}/|W| ≤ z) ≤ 2^{2n′+1}z for all r. Hence the right side of (6.2) tends to 6·ln 2·A_{M+2}, and the left side to Σφ_n(ν). This is the first claim. As φ_n(ν) ≥ β₂(ν), (M − 1)β₂(ν) ≤ 6·ln 2·A_{M+2}. Divide by M and use A_n/n → 𝔟 [SR, Proposition 6]. ∎

*Proof of Corollary 7.* (a) Let ν be ergodic. ν is invariant under C, so 𝔟 = 1, and β_q(ν) ≥ 1 − 2^{1−q} by Theorem 1(b). By (2.1) there is equality, for every q. As φ_n(ν) lies between β_q(ν) and 1 − 2^{1−q} and tends to β_q(ν), the condition on φ_n is equivalent to the one on β_q. That ν is ergodic if β_q(ν) = 1 − 2^{1−q} for one q follows from (b) if 𝔟 > 0, and from Theorem 1(b) if 𝔟 = 0, since then β_q(ν) = 0.

(b) Let ν be not ergodic. If D_*²Ξ has type A1, then D_*Ξ is its lift, and by Lemma 8 it has the eigenvalue i, almost surely. **[law]** The exceptional set is a null set for π, hence for σ, the law of D_*²Ξ. So by (6.1)

1 − B₂(ν) ≥ Pr(D_*²Ξ has type A1) = σ(A1) = 𝔟/2 + ε₀.

As B₂ = 2β₂, this is 𝔟 ≤ 2 − 4β₂(ν) − 2ε₀. In β_q the number B₂ has the weight 2^{1−q}, all B_j are at most 1, and the weights add up to 1 − 2^{1−q}. So β_q(ν) ≤ 1 − 2^{1−q} − 2^{1−q}σ(A1), and σ(A1) ≥ 0.4922·𝔟.

(c) This is part of Theorem 10(c). ∎

> **Theorem 10.** Suppose that ν is not ergodic. Let a = σ(A1). Let g be the σ-mass of the laws θ of type T whose lifts have type P and for which y₀ ≡ h(Sy) − h(y) mod 4 θ-almost everywhere, with a measurable h. Let τ be the probability that D_*Ξ and D_*²Ξ both have type T. Put R = 1.5234/1.4766 < 1.032.
>
> (a) 2β₂(ν) ≤ 1 − a − g, and 2β₂(ν) ≤ ½ + 𝔟 − (1 − R/2)·g. Moreover 2β₂(ν) < ½ + 𝔟.
>
> (b) 𝔟 − g/2 ≤ β₂(ν) ≤ 𝔟 + τ/2, and β₂(ν) ≥ 0.746·𝔟.
>
> (c) **β₂(ν) < 0.4174**, and β_q(ν) < 1 − 1.1652·2^{1−q} for every q ≥ 2; so β₃(ν) < 0.7087. With the computer-assisted bound [DB, Theorem C], β₂(ν) < 0.41667. If in ν-almost every sequence both letters have the frequency 1/2, then β₂(ν) < 5/12.
>
> (d) τ ≥ 10·(β₂(ν) − 81/202).

**What (d) says.** A law has type T if two parities can be read off from a typical sequence: those of the number of 1s and of the number of 2s between two places. The number τ is the probability that this holds for both of the next two rows Δx and Δ²x. If type T never occurs in two consecutive rows, that is, if τ = 0, then β₂(ν) ≤ 𝔟 ≤ 81/202 = 0.4009… by (b) and [FL, Theorem A(b)] (0.40001 with [FL, Theorem A(c)], computer-assisted). So a value β₂(ν) > 81/202 would force type T in two consecutive rows with positive probability, if ν is not ergodic.

*Proof. Conventions.* Statements on laws hold up to π-null sets. These are the σ-null sets, C preserves them, and by [FL, (M3)] we may also exclude a null set of lifts. By [FL, Theorem A(a)] the types of D_*^{i+1}Ξ and D_*^iΞ, i ≥ 1, are almost surely one of the pairs

P → A1, P → A2, A2 → P, A1 → T, T → P, T → T,

and by (F1) no lift has type 0. The two lifts of a law of type T have the same type, since C exchanges them and preserves the types P and T. We call a law of type T an *exit* if its lifts have type P, and a *nonexit* if they have type T.

*Classes modulo 4.* Let θ be locked and p = ±1 with p(Sy) = −p(y). For f: X → ℤ/4 let [f] be its class modulo the functions h∘S − h with measurable h: X → ℤ/4. Then [p] = 0 (take h = (1 − p)/2) and [2] = 0 (take h = 1 − p). And [1] = 0 if and only if θ has the eigenvalue i. Put

w = [y₀], d = [p·y₀], O = [1_{p=1}·y₀], E = [1_{p=−1}·y₀], so w = O + E and d = O − E.

The class d is determined up to sign. A function 2f has the class 0 if and only if f mod 2 is of the form h∘S − h with h: X → ℤ/2. So θ has type T if and only if 2w = 0.

*Classes of a lift.* A lift ξ of θ is seen from the run starts as θ with a letter c = a(y), and the two lifts have a = 1 on {p = 1} or on {p = −1}. Send a function F on X to its sum over the run that starts at (y, a(y)). As in [FL, Section 2], F has the class 0 for ξ if and only if this sum has the class 0 for θ. The function 1 goes to y₀. Hence

(i) *a lift of a locked law θ has the eigenvalue i if and only if w = 0.*

The function x₀ goes to a(y)y₀, so the classes "w" of the two lifts go to O + 2E and 2O + E. For the first lift the number of 1s in a run is y₀ on {p = 1} and 0 elsewhere. So χ₁ is a coboundary for this lift if and only if 2O = 0, and χ₂ is one if and only if 2E = 0; for the second lift O and E change places.

If θ has type T, both lifts are locked. Let p̃ be the alternating sign of a lift and k(y) its value at the run start. Then k(Sy) = (−1)^{y₀}k(y), so k is the same for both lifts, up to a sign that we may choose. The sum of p̃·x₀ over a run is 0 if y₀ = 2 and a(y)k(y) if y₀ = 1. The two values of a add up to 3, and 1_{y₀=1}·k is the increment of (1 − k)/2. So the classes "d" of the two lifts go to D and −D for one class D.

*Type P: d = ±w.* The lifts have the types A1 and A2. So 2O = 0 or 2E = 0. If 2E = 0, then d = O + E = w. If 2O = 0, then d = −O − E = −w.

*Type T.* Here 2w = 0 and 2d = 2w − 4E = 0. A lift has type T if and only if 2O = 0, and then 2E = 0 as well. So

(ii) *for a nonexit, d = w.*

If θ is an exit, its lifts have type P. So D = ±(O + 2E) and −D = ±(2O + E), hence O + 2E = 2O + E or O + 2E = −(2O + E). In the first case d = 0, in the second 3w = 0 and w = 0. If both d and w were 0, then 2O = w + d = 0 and θ would be a nonexit. So

(iii) *for an exit, exactly one of w and d is 0.*

*Laws of type A2.* Let η have type A2. Its lift does not have the eigenvalue i. For otherwise F(Sy, c̄) = i^{y₀}F(y, c) with F ≠ 0. Write F = u₀(y) + u₁(y)·(−1)^c. Then u₀∘S = i^{y₀}u₀ and u₁∘S = −i^{y₀}u₁. One of them is not 0; let G be its square. Then G∘S = χ₁G, and G² is constant. So χ₁ is a coboundary for η, against type A2.

*Masses.* All masses are taken under σ, the law of D_*^iΞ for every i ≥ 1. We have σ(free) = σ(P) = 𝔟 and σ(T) = 1 − 2𝔟 [FL, Section 4, proof of (b)]. D_*Ξ has type P if and only if D_*²Ξ has type A2 or is an exit. So the exits have the mass 𝔟 − σ(A2) = a. The nonexits have the mass τ, and σ(T) = a + τ. Let s and h be the masses of the laws of type T without and with the eigenvalue i; so s + h = 1 − 2𝔟.

A free law does not have the eigenvalue i. A law of type P has it, by (i) and the paragraph on A2, exactly if it is a lift of an exit with w = 0; these have the mass g. So by (6.1)

2β₂(ν) = B₂(ν) = 1 − h − g = 2𝔟 + s − g.  (6.3)

By Lemma 8 the lifts of the laws of type A1 have type T and the eigenvalue i. So h ≥ a, which is the first bound in (a). They are not counted by s. So by (i) s is also the mass of the set M of nonexits with w ≠ 0, and s ≤ τ. With (6.3), s ≥ 0 and g ≤ a ≤ (1.5234/3)·𝔟 this gives (b).

*The second bound in (a).* Let Z be the set of the laws in M without the eigenvalue i, and z = σ(Z). Let θ ∈ Z. C_*θ has type T, and its classes, carried back by C, are w′ = 3[1] − w and d′ = 3[p] − d = −d = d = w ≠ 0. If C_*θ were a nonexit, then w′ = d′ = w by (ii), so 3[1] = 2w = 0 and [1] = 0, a contradiction. So C_*θ is an exit, and w′ = 0 by (iii). It is counted by g. **[law]** π is invariant under C, so

z = ∫_Z (2e/3) dπ and g ≥ σ(C_*Z) = ∫_Z (2(3 − e)/3) dπ, hence z ≤ R·g.

The laws in M \ Z have type T and the eigenvalue i. So h ≥ s − z, and by (6.3)

2·(½ + 𝔟 − 2β₂(ν)) = h − s + 2g ≥ 2g − z ≥ (2 − R)·g ≥ 0.

*Equality is impossible.* Suppose 2β₂(ν) = ½ + 𝔟. Then g = z = 0 and h = s. So, up to null sets, the laws of type T with the eigenvalue i are exactly those in M. Call P and T with i *red*, and A1, A2 and T without i *blue*. One step from D_*^{i+1}Ξ to D_*^iΞ changes the colour: P goes to A1 or A2; T with i is in M and goes to T without i, by (i); A1 goes to T with i; A2 goes to P; and T without i goes to P, or it is a nonexit with w = 0 and goes to T with i. Now take the rows x^{(i)}, i ∈ ℤ, of [UR, Section 1], with Δx^{(i)} = x^{(i+1)}. They are functions of independent, identically distributed digits, and moving up one row is the shift of the digits. **[law]** Each of these rows has the density x₀/(3/2) with respect to ν, as Δx has if x is drawn from ν. So the component of each row has the law σ, and by [FL, (M1)] the component of x^{(i+1)} is the image under D_* of that of x^{(i)}. So the event "the component of x^{(0)} is red" and its image under the shift are complementary. Its probability is ½, and it is invariant under the square of the shift. But this square is ergodic, a contradiction.

*Proof of (d) and (c).* Put e_j = e(D_*^jξ). In [FL, (6b)] the second term is not negative, by [FL, Lemma 4]. So (202/81)·𝔟 + τ − W/6 ≤ 1, where W is the integral of (2/3)·(1/e₁)·(1/e₂ − 2/3) with respect to π over the laws ξ such that ξ and D_*ξ have type T. This set has the π-mass τ. As e₁, e₂ > 1.4766, W ≤ 0.0048·τ. Hence

(202/81)·𝔟 + 0.9992·τ ≤ 1.  (6.4)

By (b) and (6.4), 2β₂(ν) ≤ 2𝔟 + τ ≤ 162/202 + (1 − 0.9992·162/202)·τ ≤ 162/202 + 0.2·τ. This is (d).

As a = 1 − 2𝔟 − τ, (a) gives 2β₂(ν) ≤ 2𝔟 + τ and 2β₂(ν) < ½ + 𝔟. Let b* = 0.5004/(202/81 − 0.9992) = 0.33479…. If 𝔟 ≤ b*, then 2β₂(ν) < ½ + b*. If 𝔟 > b*, then by (6.4) 2β₂(ν) ≤ 2𝔟 + (1 − (202/81)·𝔟)/0.9992. This decreases in 𝔟, and at b* it is ½ + b*. So 2β₂(ν) < ½ + b* < 0.8348 and β₂(ν) < 0.4174.

In β_q the number B₂ = 2β₂ has the weight 2^{1−q}, the other B_j are at most 1, and the weights add up to 1 − 2^{1−q}. So β_q(ν) ≤ 1 − 2^{1−q} − 2^{1−q}(1 − B₂), and 1 − B₂ > 0.1652.

If a ≥ c𝔟, then (a) gives 2β₂(ν) ≤ 1 − c𝔟 and 2β₂(ν) < ½ + 𝔟, so β₂(ν) < ¼ + 1/(4 + 4c). By [DB, Theorem C], e(ξ) ≥ 1.49995 for every law ξ on X [FL, Section 4, proof of (c)], so c = 1.49995/3 is allowed, and β₂(ν) < 0.41667. If both letters have the frequency 1/2 almost surely, then c = 1/2 and β₂(ν) < 5/12. ∎

*Remark (another route).* The bound β₂(ν) < 48/115 = 0.417391… was found independently by a second AI research assistant. It starts from the same averages as [FL, (6b)] and evaluates W by a comparison of the nonexits with the lifts of the laws of type A1. The second reader named in the status paragraph confirmed it; we do not give the proof here. It is better by 8·10⁻⁶ than the number that our proof gives. As Proposition 11 shows, further digits cannot lead below 5/12 = 0.41666….

**The limit of the method.** The proof of Theorem 10 uses the types, classes modulo 4 of a law and of its lifts, and the independence of the digits. It uses the symmetry C in two places only: the types A1 and A2 have equal mass, and z ≤ R·g. With mean letter 3/2 it gives 5/12. These inputs alone give no better constant: in the examples below A1 and A2 have equal shares, and the counterparts of g and z are 0. (We do not construct a counterpart of C itself for these groups.) To state this we use the group P_∞ of the actions of words on columns, its elements s, its homomorphisms α, ω, p, d, the numbers D(h) and the types of its closed subgroups, all from [FL, Sections 6.1 and 6.6]. For the action of a word, ω is the sum of the letters. So the statement for groups that corresponds to (i) and Lemma 8 is this definition: a group of sections of H *has the eigenvalue i* if ω ≡ 0 mod 4 on the elements of H that keep the first bit.

> **Proposition 11.** For every N ≥ 1 there are a stationary process (H_i)_{i∈ℤ} of closed subgroups of P_∞ with values in a finite list, and independent fair bits c_i, with c_i independent of (H_j)_{j>i}, such that H_i is the group of the sections after c_i of the elements of H_{i+1} that keep the first bit. There is no type 0, the types follow the pairs in the proof of Theorem 10, and
>
> Pr(H_i is free) = 2N/(6N − 1), Pr(H_i lacks the eigenvalue i) = (5N − 1)/(6N − 1).
>
> Half of the last number, the counterpart of β₂, is (5N − 1)/(12N − 2). It increases to 5/12.

*Proof.* For N = 1 this is [FL, Proposition E]. The idea: from type P the process goes back to type P in 2 steps, P → A2 → P, or in 4, P → A1 → T → T → P; but at one of N visits to P the second way has only 3 steps.

*Elements.* Let j run modulo N. Write h = h_{j+1} and t_r = (h^r, sh^rs), r ∈ ℤ₂, and put

h_j = (u_j, v_j), v_j = s(sh⁵, h⁴s), u_j = s(a_j, a_j⁻¹), a_j = (t₋₉, 1) for j < N − 1, a_{N−1} = t₋₃.

As in [FL, Propositions D and E] these equations have exactly one solution, and it lies in P_∞: the values (ω, d) = (1, 3) for h_j, (ω, D) = (0, 4) for u_j and (3, −1) for v_j are reproduced by [FL, (G1), (7)]. Here p(t_r) = 1, ω(t_r) = 2r/3, ω(a_j) = −2, and d(a_j) is 6 for j < N − 1 and 0 for j = N − 1. Also u_j² = 1 and v_j² = t₉.

*Groups.* Let [Q, Q′] be the set of all (x, y) ∈ P_∞ with x ∈ Q, y ∈ Q′. Start with the closed groups P_j, V_j, U_j, T_j generated by h_j, by v_j, by u_j and by all t_r, and for j < N − 1 with T′_j generated by a_j. For j = N − 1 let T′_j always stand for T_j. Replace, again and again and all at once,

- P_j by [U_j, V_j], T_j by [P_{j+1}, sP_{j+1}s], T′_j by [T_j, T_j] for j < N − 1,
- V_j by T_j ∪ v_jT_j, U_j by K_j ∪ u_jK_j, where K_j = {x ∈ [T′_j, T′_j] : 8 | d(x)}.

Conjugation by v_j or u_j exchanges the two sections and conjugates them by elements of P_{j+1} and s, or by a_j ∈ T′_j, and it changes d at most by the sign. So these are compact groups, and they increase. Take the closures of the unions and keep the names.

*Values.* By [FL, (7)] and induction:

| group | type | values |
|---|---|---|
| P_j | P | d ≡ 3ω mod 8 |
| V_j | A2 | ω ≡ α mod 2, D ≡ −α mod 8 |
| T_j | T | ω even, 8 \| d |
| T′_j, j < N − 1 | T | ω and d even |
| U_j | A1 | ω ≡ 0 mod 4, D ≡ 4α mod 8 |

For (x, y) ∈ P_j, 3ω − d = 2ω(x) with x ∈ U_j. For (x, sx′s) ∈ T_j, d(x′) = d(x), so ω(x′) ≡ ω(x) mod 8. For (k, k′) ∈ K_j, ω(k) is even and ω(k′) ≡ ω(k) mod 8, so 3ω ≡ 2ω(k) ≡ 0 mod 4. The rest is clear.

*Sections.* By definition the sections after 0 and after 1 of the elements that keep the first bit lie in U_j and V_j for P_j, in P_{j+1} and sP_{j+1}s for T_j and for V_j, in T_j for T′_j (j < N − 1), and in T′_j for U_j. For sP_js the two are exchanged. They fill these groups:

- T_j, V_j: take (k, sks), k ∈ P_{j+1}. T′_j: take (k, k⁻¹) and (k⁻¹, k), k ∈ T_j.
- U_j: for k ∈ T′_j take k′ = k⁻¹e with p(e) = 1 and ω(e) = 2ω(k), namely e = (t_r, t_r), r = 9ω(k)/2, for j < N − 1, and e = t_r, r = 3ω(k), for j = N − 1. Then (k, k′) and (k′, k) have d = 0 and lie in K_j.
- P_j: by [FL, (G1)] x ∈ U_j and y ∈ V_j are partners if D(y) = 3 − D(x), or d(y) = −d(x) if they keep the first bit. So it is enough that d takes all values in 8ℤ₂ on K_j and on T_j. K_j contains (1, (t₂, t₂)) with d = 8/9, or (1, t₁₂) with d = 8 for j = N − 1. For T_j put m = j + 1, and b = ((t₂₇, 1), (1, t₂₇)) or, for m = N − 1, b = (t₉, t₉), with t_r formed for the index m. Then b ∈ K_m, d(b) = 0, ω(b) = 4. So z = (b, 1)·h_m^{4/3} ∈ P_m has d(z) = 0 and ω(z) = 8/3, and (z, 1) ∈ T_j has d = −8/3.

*Shares.* With fair bits the sections define an irreducible Markov chain on the groups P_j, sP_js, U_j, V_j, T_j, T′_j. It is aperiodic, since a round through all j can have 2N or 2N + 1 steps. Take its stationary version. From type P with index j it returns to type P, with index j + 1, after 2 steps by V_j or, with the same probability, by U_j after 4 steps (3 if j = N − 1). So a round has the mean length 3(N − 1) + 5/2 = (6N − 1)/2 and contains N free groups and N of type P. The free groups lack the eigenvalue i, since ω is odd on some elements of the group P_j above them. T_j contains t₁ with ω ≡ 2 mod 4, so the groups of type P lack it. T′_j contains a_j with ω ≡ 2 mod 4, so T_j lacks it if it comes from T′_j, j < N − 1. This happens (N − 1)/2 times in a round, on average. The groups that come from U_j have it. Together this is (5N − 1)/2 of (6N − 1)/2. ∎

So a bound below 5/12, or an explicit positive lower bound for ½ + 𝔟 − 2β₂(ν), needs more than these inputs. It has to use the smooth rows themselves. We do not construct a row here, and we do not claim that these groups belong to ν or to any other law on X.

*Remarks.* 1. Lemma 9 is not used in Theorem 10. If ν is not ergodic, Theorem 10 and Lemma 9 leave the range

0.746·𝔟 ≤ β₂(ν) ≤ min{½ − 0.246·𝔟, ¼ + 𝔟/2, 6 ln 2·𝔟}.

2. Over {1,3} the criterion does not carry over: there no ergodic law is balanced, and β₂ > 0 (Section 5). For other alphabets with an odd sum we have not checked the facts from [FL].

## 7. Finite values

All values are exact and computed under the law P_H of (1.1): a tile with weight proportional to its length, and a uniform site in it. By Theorem 1(a) each entry is a lower bound for φ_n(ν) = sup_H φ_{n,H}(ν) in its row. The upper bounds are 1/2 for q = 2 and 3/4 for q = 3.

φ_{n,H}(ν) for {1,2}:

| q | n | H = 6 | 8 | 10 | 12 | 14 | H = n + 12 |
|---|---|---|---|---|---|---|---|
| 2 | 1 | .328 | .437 | .475 | .491 | .497 | |
| 2 | 2 | .123 | .253 | .388 | .459 | .485 | .485 |
| 2 | 3 | .000 | .028 | .189 | .350 | .440 | .462 |
| 2 | 4 | .000 | .000 | .064 | .179 | .316 | .412 |
| 2 | 5 | .000 | .000 | .005 | .029 | .097 | .283 |
| 3 | 1 | .487 | .652 | .716 | .739 | .747 | |
| 3 | 2 | .123 | .344 | .573 | .689 | .729 | .729 |
| 3 | 3 | .000 | .052 | .307 | .546 | .670 | .699 |
| 3 | 4 | .000 | .000 | .077 | .219 | .422 | .587 |
| 3 | 5 | .000 | .000 | .005 | .035 | .141 | .432 |

So, for example, φ_5(ν) ≥ .28 for q = 2. **These values prove nothing about the limit n → ∞**, which is the whole question. For fixed H the values do not increase with n, as they must. We see no way to read off whether the suprema of the rows tend to 0.

φ_{n,H}(ν′) for {1,3}, q = 2:

| n | H = 4 | 6 | 8 | 10 |
|---|---|---|---|---|
| 1 | .392 | .485 | .498 | .500 |
| 2 | .250 | .456 | .493 | .499 |
| 3 | .000 | .392 | .481 | .497 |
| 4 | .000 | .375 | .460 | .493 |

Here the limit is positive by Proposition 6. The data suggest β₂(ν′) = 1/2; we have not proved this.

## 8. Relation to our earlier notes

**[SR].** Theorem 1(b) of [SR] says that if 𝔟 = 0, the parity of the number of runs 22 before an n-cell is almost a function of its type inside a typical large tile, uniformly in H. Proposition 5 of [SR] gives, for every law, the exact limit of the share of the minority sign: half the mass of the components on which the number of runs 22 mod 2 has no transfer. The present Theorem 1 has the same form for the number of all runs. The way through Birkhoff's theorem for a finite extension is taken from there. New here are all powers of 2 instead of one parity, the exact limit for every q, its description by eigenvalues of D_*ξ (Lemma 5), and the monotonicity in n and H, which replaces the mass transport argument of [SR]. The statement for runs modulo 2 is empty, since N is even; so 4 is the first modulus with content.

**[OD].** Theorem 1 of [OD] is an alternative for all ergodic laws together: either a balanced ergodic law exists, or every ergodic law has all eigenvalues e^{2πi/2^k}. The present note turns the second case into a statement on finite tiles, for one given law. Remark 2 in Section 1 is this alternative again. In the second case β_q(λ) = 0 for every law λ and every q.

**[FL].** If ν is not ergodic, [FL] describes the types of D_*Ξ and D_*²Ξ and proves 𝔟 ≤ 81/202. Lemma 8 adds the eigenvalue i above a law of type A1; its Step 2 is part of the proof of [FL, Lemma 2]. Lemma 9 uses the count A_n of [SR]; its key step, that exactly one of the two values of s_{n−1} makes L_{n+1}(U) odd, is [SR, (7.1)]. Theorem 10 combines Lemma 8 with the balance of masses (6b) of [FL]. Proposition 11 extends [FL, Proposition E], which is its case N = 1.

**Where the law changes.** All shares are taken under the law of a site x drawn from λ. Changes of law, marked **[law]**, occur between ξ and D_*ξ (a typical site and a typical run start) and between π and the law of D_*ξ. Only null sets are carried over, except in Section 6: there the mass of the type A1 is computed under σ, with the density 2e(ξ)/3 with respect to π, and in the proof of Theorem 10 a set of laws is compared with its image under C in the same way. Lemma 9 uses one law of a tile, a cell and its first letters for all heights; its first lines say why this is allowed.

## 9. Not claimed

- *No decision.* The criterion is equivalent to the existence of balanced components of positive mass, 𝔟 > 0. It does not decide it, and we do not claim that it is easier.
- *Nothing about K.* The Kolakoski sequence K need not be typical for ν or for any component of ν. Nothing follows for the frequency of 2 in K, for its recurrence, or for its being morphic.
- *No ergodicity.* Corollary 7 is a criterion. We do not prove that ν is ergodic or that it is not, and we prove nothing about Dekking's conjecture that ν is the only law. A finite table is no proof of ergodicity (Section 6).
- *5/12 is a limit of the method only.* Proposition 11 shows where the argument of Theorem 10 stops. It gives no sequence and no law on X, and we do not claim that β₂(ν) can be near 5/12.
- *Means, not every tile.* φ is a mean over tiles. If 𝔟 > 0, nothing is said on tiles that come from other components; if 𝔟 = 0, tiles of small probability can behave differently.
- *No rate.* For 𝔟 = 0 we give no speed at which φ_n(ν) tends to 0.
- *Other alphabets.* Theorem 1(b) and Section 6 are stated and proved for {1,2} only.

## 10. Prior work

Skew products of a shift with a finite group and their ergodic components are standard; for the densities of words with a given number of letters modulo k see Berthé, Goulet-Ouellet, Nyberg-Brodda, Perrin and Petersen [BG], where the densities are computed from an ergodic lift to such a skew product. Criteria for measurable eigenvalues through the heights of nested towers, with one free phase for each tower, are known for minimal Cantor systems: Bressaud, Durand and Maass, quoted as [DFM, Theorem 7], and Durand, Frank and Maass [DFM]. The formula of Lemma 4 is close to them in spirit: an eigenvalue shows itself in that the phase of a point is almost a function of its place in a tower. For coboundaries and eigenvalues of S-adic and morphic subshifts see [BCY] and [Me]. Most of these results are for minimal systems, and we do not know whether X is minimal. We found no statement there about counts inside a finite tile. Cells, types and Dekking's law in the present form are from [SR] and the notes cited there; the law and the conjecture on it are due to Dekking [De].

We did not find Theorem 1, Corollary 2 or Lemma M in the literature or in our earlier public notes. The search was short (titles and abstracts on arXiv, two web searches, two papers opened in part; December 2026). For Section 6 no new search of the literature was made.

## 11. Checks

`check.sh` (about 60 to 90 seconds, Python 3, standard library, exact arithmetic) reruns `code/check.py` and `code/limit.py` and compares the output with `expected/`.

- A. φ_{n,H} by two programs: from the definition, with every tile written out as a word and the runs counted between all pairs of copies; and by carrying the first letters along the upper word. They agree for q = 2, 3, 4 and all n ≤ H ≤ 8 over {1,2}, and all n ≤ H ≤ 6 over {1,3}. N is even in all cases.
- B, C. The tables of Section 7, with a test of both inequalities of Lemma M on neighbouring entries and of the upper bound 1 − 2^{1−q}.
- D. The word W, the claim in the proof of Proposition 6 for m ≤ 8, the value of Σ_s ℓ_n(1;s) for n ≤ 8, and the bound 1/256 for n ≤ 6.
- E. The inequality 𝔼[K_{n+2} | 𝒢_n] ≤ K_n − V_n/3 of Lemma 9, exactly, for n = 2, 3, 4 and r ≤ 5, for every condition; the factor 1/3 is attained. Also 𝔼[V_n/K_n] = φ_{n,n+r}(ν), with φ from part A.
- F. The numbers in Theorem 10, in exact fractions.
- G. (`code/limit.py`) Proposition 11 for N = 1, 2, 3, 4, 6, on columns of length 10, with ω and D modulo 2^40: the elements h_j, u_j, v_j have the stated values; the generators used lie, on columns of length 5, in the group generated by A and B; below each group of type P, along all columns down to the next type P, the types and the values of ω modulo 4 are as stated; the shares agree with the formulas.

## References

- [BCY] V. Berthé, P. Cecchi Bernales, R. Yassawi, *Coboundaries and eigenvalues of finitary S-adic systems*, arXiv:2202.07270.
- [BG] V. Berthé, H. Goulet-Ouellet, C.-F. Nyberg-Brodda, D. Perrin, K. Petersen, *Density of group languages in shift spaces*, arXiv:2403.17892.
- [De] F. M. Dekking, *What is the long range order in the Kolakoski sequence?*, in: The Mathematics of Long-Range Aperiodic Order, Kluwer, 1997, 115–125. (Quoted from [SR].)
- [DFM] F. Durand, A. Frank, A. Maass, *Eigenvalues of minimal Cantor systems*, J. Eur. Math. Soc. 21 (2019); arXiv:1504.00067v2.
- [DB] J. Paglino, *The frequency of 2s in the Kolakoski sequence lies in [0.499975, 0.500025]*, version 2, in this repository, `results/density/density-bound`. (Theorem C, computer-assisted, is used through [FL, Section 4, proof of (c)].)
- [FL] J. Paglino, *If Dekking's law is not ergodic, its balanced components have mass at most 27/67*, in this repository, `results/structure/free-levels`, version 1.2. (The title keeps an older bound; Theorem A(b) there is 𝔟 ≤ 81/202.)
- [Me] P. Mercat, *Coboundaries and eigenvalues of morphic subshifts*, arXiv:2404.13656.
- [OD] J. Paglino, *Letter frequency exactly 1/2, or a 2-adic odometer under every ergodic law on smooth sequences*, in this repository, `results/structure/odometer-dichotomy`, version 1.1.
- [SR] J. Paglino, *Without balanced ergodic laws, short words keep returning*, in this repository, `results/structure/short-returns`, version 1.2.
- [UR] J. Paglino, *Unique or repeated? The full history of a typical place in iterated run-length expansions*, in this repository, `results/structure/unique-or-repeated`, version 1.
