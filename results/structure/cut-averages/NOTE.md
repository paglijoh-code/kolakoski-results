# The two sides of a cut on average

**Author:** Johnny Paglino

**Abstract.** Expand a single letter over {1,2} again and again: each letter becomes a run of that length, runs alternate, and the first letter of each new row is free. An earlier note [LC] asks, for all choices of first letters, whether the lengths on the two sides of a cut are comparable. We ask how often this can fail when the first letters are random and weighted by the length they produce. There are two such laws: σ for the expansions of a 1 and ν for those of a 2. We prove an exact identity for the growth of the relative entropy of σ to fair coin tossing. It gives two bounds. The σ-probability that a 1 is ever longer than the block 22 across its cut is less than 12/25 by hand, and less than 4·10⁻⁶ with a finite computation. The ν-probability that a 2 is not within a bounded factor of the 2 across its cut is less than 0.036 by hand, and less than 3·10⁻⁷ with the same computation. We also prove a zero-one law for all sets invariant under a group of changes of the first letters, and give an overlap condition that follows from either of two open statements and would make the ν-probability 0. The small bounds do not show that any of these probabilities is 0. **σ and ν are not the law of cuts of the Kolakoski sequence K, and nothing here is a statement about cuts of K. The comparison of the two sides stays open. Nothing follows for Dekking's conjecture [De] that K contains every smooth word, nor for Keane's question [Ke] on the density of 2s in K.**

**Status.** Propositions 1 and 5, Theorems 4 and 6, the general bounds in Theorems 2 and 3 and the values 0.036 and 12/25 are proved by hand. The converse in Proposition 1(c) is quoted from [CO], and so is the dichotomy [CO, Lemma 2.3], which is used in the other direction and in Theorem 6(a). Two quoted facts are computer-assisted and are not used in any proof here: that (O) implies (CR), and the bound for log 2 − d in §1.3. The values 3·10⁻⁷ and 4·10⁻⁶ are computer-assisted (§7). The numbers e_m in §8 are data. The present text was read once, line by line, by an independent blind AI referee, who rebuilt every proof, among them the last step of Theorem 6(b), which no earlier reader had seen. That referee ran `check.sh`, confirmed the bounds of Theorems 2 and 3 for m = 2 to 13 with a separate program in exact integers, and those for m = 24 in floating point. No step was found wrong. The repairs from that reading concern wording, credits, the naming of inputs and one remark in §8 that the referee supplied. They are included here and were not read again.

**Disclosure.** These results were discovered with AI research tools, directed by the author. Earlier write-ups of the proofs were checked by independent AI referees. For the present text see the status.

---

## 1. Setting and results

### 1.1 Expansions

A *ray* is a sequence x = x₁x₂x₃… over {1,2}. Replace a letter c by a run of c letters x₁, then this row by the row with these run lengths and first letter x₂, and so on. The length after n steps is S_n(x) for c = 1 and L_n(x) for c = 2. So S₀ = L₀ = 1, S₁ = 1, L₁ = 2. A row and its complement have the same length. So **S_{m+1} and L_{m+1} depend on the first m letters only**, and we write S_{m+1}(w), L_{m+1}(w) for strings w of length |w| = m. Let [w] be the set of rays that begin with w.

C exchanges 1 and 2 in every place. If x lists the first letters to the right of a cut, and the next letter is c, then g_c(x) lists those to the right of the cut behind c. For a letter i put i′ = 3 − i. Then

  g_c(iu) = i′·g_i^c(u), C(iu) = i′·C(u).                (1.1)

The maps g₁, g₂, C permute the strings of each length and respect prefixes. By [LC, §2.1 and Lemma 1], for n ≥ 1

  S_n(1u) = S_{n−1}(u), S_n(2u) = L_{n−1}(u), L_n(1u) = S_{n−1}(u)+S_{n−1}(g₁u), L_n(2u) = L_{n−1}(u)+L_{n−1}(g₂u);

  S_n(Cg₁x) = S_n(x), L_n(Cg₂x) = L_n(x), Cg_cC = g_c⁻¹; and S_n ≤ L_n ≤ 2ⁿ.                (1.2)

**Two comparisons.** If a letter behind a cut has first letters x, then a 2 in front of the cut, read away from the cut, has first letters Cx, and the 2 before it has g₂Cx. Consider the statements

> **(CR)** There is R with L_n(x) ≤ R·L_n(Cx) for all n and all rays x.
> **(O)** S_n(x) ≤ L_n(Cx)+L_n(g₂Cx) for all n and all rays x: a 1 is never longer than the block 22 across its cut.

Both are open worst-case statements; no law is involved. (O) implies (CR), by finite certificates (computer-assisted) [LC, Theorem 4 and the text after it].

### 1.2 Two laws on rays

For |w| = m put

  **σ[w] = S_{m+1}(w)/3^m,  ν[w] = L_{m+1}(w)/(2·3^m).**

*Consistency.* The next length is the sum of the letters of a row W. The other first letter would complement W, and the two letter sums add up to 3|W|. So Σ_j S_{m+2}(wj) = 3S_{m+1}(w), and the same holds for L. As S₁ = 1 and L₁ = 2, σ and ν are probabilities on rays.

*Meaning.* Consider all pairs of a string w of length m and a site in the row after m+1 steps of the expansion of a 1 with first letters w. If one of these 3^m pairs is chosen with equal chances, the string has the law σ. For a 2 there are 2·3^m pairs, and the string has the law ν. So σ and ν, the *length laws* of a 1 and of a 2, are the *fair law* 𝔪 (independent letters, 1 or 2 with probability ½) weighted by length.

*Not the law of cuts of K.* K = 1221121221… has countably many cuts, each with one ray, and single rays have mass 0 under σ and ν, because ν[w] ≤ 2^{m+1}/(2·3^m) and σ ≤ 2ν. So even an almost sure statement for σ or ν says nothing about any cut of K.

*Notation.* For a map γ on rays, (μ∘γ)(E) = μ(γE). By (1.2),

  σ∘Cg₁ = σ, ν∘Cg₂ = ν, so σ∘C = σ∘g₁⁻¹ and ν∘C = ν∘g₂⁻¹; and σ ≤ 2ν.                (1.3)

By the first line of (1.2), for Borel sets E,

  σ(1E) = σ(E)/3, σ(2E) = 2ν(E)/3, ν(1E) = (σ(E)+σ(g₁E))/6, ν(2E) = (ν(E)+ν(g₂E))/3.                (1.4)

On two letters 11, 12, 21, 22 this gives σ = (1,2,2,4)/9 and ν = (1,1,2,2)/6.

### 1.3 Results

Logarithms are natural, h(p) = −p log p − (1−p) log(1−p), and kl(p‖q) is the relative entropy of the laws (p,1−p) and (q,1−q). For two laws P, Q on strings of length m let

  JS(P,Q) = H((P+Q)/2) − (H(P)+H(Q))/2

be their Jensen–Shannon divergence, H being the entropy. On strings of length m let J_{1,m} = JS(σ, σ∘C) and J_{2,m} = JS(ν, ν∘C). Let

  Δ = log 2 − h(1/3) = (5/3) log 2 − log 3 = 0.05663…,  **B_m = (9/2)Δ − J_{1,m} − 2J_{2,m}.**

> **Proposition 1 (entropy).** Let D_m be the relative entropy of σ to the fair law on the first m letters.
> (a) D_{m+1} − D_m = (2/9)B_{m−1} for m ≥ 1. The B_m are positive and do not increase.
> (b) The entropies of σ and of ν on m letters, divided by m, have the same limit d, and lim B_m = (9/2)(log 2 − d). So B_m → 0 if and only if d = log 2.
> (c) Σ_m B_m < ∞ if and only if ν and the fair law have the same null sets.

By [DZ, Theorem 22] d is the dimension d(ν) of ν, and log 2 − d < 3.48·10⁻¹⁰ by [DZ, Theorem 23] (computer-assisted). Whether d = log 2, and whether ν and 𝔪 have the same null sets, is open.

> **Theorem 2 (a 2 against a 2; law ν).** Let ν_s be the mass of the part of ν that is singular to ν∘C. Then
>   ν_s = ν{x : sup_n L_n(x)/L_n(Cx) = ∞}.
> For m ≥ 1 let u_m be the largest ν[w]/(ν[w]+ν[Cw]) and a_m the largest σ[w]/(σ[w]+σ[Cw]) over |w| = m. Then
>   ν_s ≤ B_m/(2 log(1/u_m)+(2/3) log(1/a_m)).
> Hence ν_s < 0.036 (by hand, m = 2) and ν_s < 3·10⁻⁷ (computer-assisted, m = 24).

> **Theorem 3 (a 1 against 22; law σ).** Let the inequality in (O) hold for all n ≤ m+1, and let
>   ρ_m = max_{|w|=m} S_{m+1}(w)/(L_{m+1}(Cw)+L_{m+1}(g₂Cw)) < 1.
> Then
>   σ{x : S_n(x) > L_n(Cx)+L_n(g₂Cx) for some n} ≤ 3(B_m − 2(J_{2,m+1}−J_{2,m}))/log((1+ρ_m)²/(4ρ_m)).
> This probability is less than 12/25 (by hand) and less than 4·10⁻⁶ (computer-assisted, m = 24).

The same bounds hold for the longer block 221, which only adds a positive term on the right.

> **Theorem 4 (zero-one law; laws σ and ν).** Let G be the group generated by g₁, g₂ and C.
> (0) If a Borel set E of rays satisfies γE = E for all γ ∈ G, then σ(E) = ν(E) ∈ {0,1}.
>
> Let F be the set of rays x such that for every γ ∈ G the quotients L_n(γx)/L_n(x) and S_n(γx)/L_n(x), n ≥ 0, stay between two positive constants, which may depend on x and γ. Then (0) holds for F, and the following are equivalent.
> (i) ν ≪ ν∘C, that is, ν_s = 0.
> (ii) σ ≪ σ∘C.
> (iii) All laws σ∘γ and ν∘γ, γ ∈ G, have the same null sets.
> (iv) θ_*ν ≪ ν, where θ deletes the first letter of a ray.
> (v) ν(F) > 0.

(0) does not cover sets that are invariant only up to ν-null sets, since ν∘γ ≪ ν is not known. Whether (i) to (v) hold is open; Theorem 6(b) names two statements that imply them. (CR) would not follow from (i) alone, since the bound on L_n(x)/L_n(Cx) could depend on x.

**Why the small bound does not settle it.** Theorem 4 leaves the case ν(F) = 0, 0 < ν_s < 3·10⁻⁷. Depth in Theorem 2 cannot exclude it alone:

> **Proposition 5 (what finite depth can give; law ν).** For |w| = m let c_m(w) = 2 log(1/p)+(2/3) log(1/a), where p = ν[w]/(ν[w]+ν[Cw]) and a = σ[v]/(σ[v]+σ[Cv]) with v = 2w₁…w_{m−1}. Let K_m be the maximum of Σ_w s(w) over all functions s on the strings of length m with 0 ≤ s(w) ≤ ν[w] and Σ_w s(w)c_m(w) ≤ B_m. Then ν_s ≤ K_m, and K_m is at most the bound of Theorem 2. Moreover K_m → 0 if and only if d = log 2 and ν_s = 0.

Moreover K_m > 0 for every m.

**Overlaps.** For laws α, β on rays let ov(α, β) = 1 − sup_E |α(E) − β(E)|. For a string w let ν^w(E) = ν(wE)/ν[w], the law ν given w, and let (ν∘C)^w be defined in the same way.

> **Theorem 6 (overlap; laws ν, ν∘C and 𝔪).**
> (a) ν and 𝔪 have the same null sets if and only if inf_{γ∈G} ov(ν, ν∘γ) > 0.
> (b) Consider the statement
>   **(UO)** inf_w ov(ν^w, (ν∘C)^w) > 0, over all strings w (worst case).
> It follows from (CR), and also from "ν and 𝔪 have the same null sets". It implies that the relative entropies of ν to ν∘C on m letters are bounded in m, and that ν_s = 0.

We do not know whether (UO) holds or implies one of these two statements. By (a), one positive lower bound for all ov(ν, ν∘γ) would prove that ν and 𝔪 have the same null sets.

### 1.4 What is known, and credit

- *The laws.* ν is the measure ν̃ of [DZ, Theorem 16]; it is also studied in [DL, §6], in [OR, §4], and in [CO], where it is called λ. σ is the law β_r of [DZ, Theorem 22]. That ν either has the same null sets as 𝔪 or is singular to it is [DZ, Theorem 17(b)] and [CO, Lemma 2.3].
- *The entropy defect.* A formula with one divergence was known. By [LC, Lemmas 1 and 4], ν = (σ+σ∘Cg₂)/2, so J_{1,m−1}+2J_{2,m−1} is 3 times the divergence JS(σ, σ∘Cg₂) on m letters, and log 2 − d = Δ − (2/3) lim JS(σ, σ∘Cg₂) is [DZ, Theorem 22(b), (11.5)]. Proposition 1(a) splits this divergence into the two that belong to the two sides of a cut.
- *The comparisons* (CR) and (O), and the facts (1.1), (1.2), are from [LC]. The maps g_c are the run-length decoding automata studied by MacAulay [Mac].
- *Standard tools.* The Jensen–Shannon divergence as an entropy gap, posterior martingales, likelihood ratios [Du, §4.3], optional stopping, the pure-type argument for self-similar measures, and the stopping argument for dyadic A_∞ weights (Theorem 6(b)). [GKV] studies when the image of a Markov measure under an automaton map is absolutely continuous or singular (only the abstract was read).
- *New here, as far as we know:* the split of the entropy defect into J₁ and J₂, the bounds of Theorems 2 and 3, Theorems 4 and 6, and Proposition 5. We did not find them in our list of the literature on K, our public notes, or a few short web searches; review databases were not searched.

## 2. Proof of Proposition 1

**A second form of the divergences.** By (1.3), (σ[g₁w], σ[Cg₁w]) = (σ[g₁w], σ[w]), and g₁ permutes the strings of length m. So

  J_{1,m} = JS(σ, σ∘g₁), and in the same way J_{2,m} = JS(ν, ν∘g₂), on strings of length m.                (2.1)

**Posteriors.** Let μ, μ′ be laws on rays with positive mass on all cylinders, λ = (μ+μ′)/2 and p_m(x) = μ[w]/(μ[w]+μ′[w]) for the prefix w of x of length m, the posterior of μ. Then

  JS(μ,μ′) on m letters = log 2 − E_λ h(p_m).                (2.2)

Under λ the p_m form a martingale, and h is concave. So JS does not decrease with m, and B_m does not increase.

**(a)** Let H^σ_m, H^ν_m be the entropies on m letters. By (1.4), a σ-ray without its first letter has the law σ (first letter 1, probability 1/3) or ν (first letter 2); a ν-ray has (σ+σ∘g₁)/2 or (ν+ν∘g₂)/2, with the same probabilities. A permutation of strings preserves entropy. So by (2.1)

  H^σ_{m+1} = h(1/3)+H^σ_m/3+2H^ν_m/3, H^ν_{m+1} = h(1/3)+(H^σ_m+J_{1,m})/3+2(H^ν_m+J_{2,m})/3.

Subtract: H^ν_{m+1} − H^σ_{m+1} = (J_{1,m}+2J_{2,m})/3. By the first formula, H^σ_{m+1} − H^σ_m = h(1/3)+(2/3)(H^ν_m − H^σ_m), so for m ≥ 1

  H^σ_{m+1} − H^σ_m = h(1/3)+(2/9)(J_{1,m−1}+2J_{2,m−1}).

As D_m = m log 2 − H^σ_m,

  D_{m+1} − D_m = Δ − (2/9)(J_{1,m−1}+2J_{2,m−1}) = (2/9)B_{m−1}.                (2.3)

The left side is a mean relative entropy of the next letter to a fair letter. It is positive, since σ[1^{m+1}] = σ[1^m]/3. So B_{m−1} > 0. Let B_∞ = lim B_m ≥ 0. By (2.3) D_m/m → (2/9)B_∞.

**(b)** H^σ_m/m = log 2 − D_m/m → log 2 − (2/9)B_∞ =: d, and 0 ≤ H^ν_m − H^σ_m ≤ log 2.

**(c)** *[Change of law: from σ and ν to the fair law.]* Let Σ B_m < ∞. Then D_m is bounded. Under 𝔪 the densities f_m = 2^mσ[x₁…x_m] form a martingale with E f_m log f_m = D_m bounded, so they are uniformly integrable, and σ ≪ 𝔪. If 𝔪(E) = 0, then 𝔪(2E) = 0, so ν(E) = (3/2)σ(2E) = 0. Hence ν ≪ 𝔪, and by [CO, Lemma 2.3] ν and 𝔪 have the same null sets. Conversely, if the null sets are equal, D_m is bounded, see [CO, proof of Proposition 5.2, Step 4]: for z = 1 the variable Λ¹_{m+1} there is f_m, and E f_m log f_m is bounded by a constant. ∎

Let J_i = lim J_{i,m}. As B_∞ ≥ 0,

  (J₁ − J_{1,m})+2(J₂ − J_{2,m}) = B_m − B_∞ ≤ B_m.                (2.4)

## 3. Proof of Theorem 2

**Stopping.** Take μ, μ′, λ, p_m as in §2, and let J_m be the divergence on m letters, with limit J_∞. For a stopping time τ with m ≤ τ ≤ N,

  E_λ kl(p_τ‖p_m) = E_λ h(p_m) − E_λ h(p_τ) ≤ E_λ h(p_m) − E_λ h(p_N) = J_N − J_m ≤ J_∞ − J_m.                (3.1)

For the first step use that p_τ has conditional mean p_m given the first m letters, for the second concavity. Let p_∞ = lim p_n, λ-almost surely. With τ = n → ∞, bounded convergence gives E_λ kl(p_∞‖p_m) ≤ J_∞ − J_m.

**The singular part.** We have dμ = 2p_∞dλ and dμ′ = 2(1−p_∞)dλ [Du, §4.3]. So the part of μ singular to μ′ is the restriction of μ to {p_∞ = 1}. Under μ the quotient μ[w]/μ′[w] along x tends to ∞ on this set, and almost surely to a finite positive limit elsewhere. With μ = ν and μ′ = ν∘C this is the first claim of the theorem.

**The bound.** Let μ′ = μ∘C with μ = ν or σ. Then λ∘C = λ and p_m(Cx) = 1 − p_m(x). On {p_∞ = 1} the integrand kl(p_∞‖p_m) is log(1/p_m). By symmetry {p_∞ = 0} contributes as much. Let s_μ(w) be the mass of the singular part of μ in [w]. Then

  J_∞ − J_m ≥ 2E_λ[log(1/p_m); p_∞ = 1] = Σ_{|w|=m} s_μ(w)·log(1/p_m(w)).                (3.2)

*[Change of law: from ν to σ.]* The singular part of ν lives on a set N with ν(CN) = 0. By (1.4) and σ ≤ 2ν, σ(C(2N)) = σ(1·CN) = σ(CN)/3 = 0. So σ restricted to 2N is singular to σ∘C. By (1.4), s_σ(2v) ≥ (2/3)s_ν(v) for every string v.

Apply (3.2) to σ with weight 1 and to ν with weight 2, and use (2.4). With c_m as in Proposition 5,

  Σ_{|w|=m} s_ν(w)c_m(w) ≤ B_m.                (3.3)

(The term of σ at 2w₁…w_{m−1} was split over the last letter w_m.) As c_m(w) ≥ 2 log(1/u_m)+(2/3) log(1/a_m) and Σ_w s_ν(w) = ν_s, the bound follows.

**By hand, m = 2.** By the table after (1.4), u₂ = 2/3 and a₂ = 4/5. By (2.2), J_{2,2} = log 2 − h(1/3) = Δ and J_{1,2} = (5/9)(log 2 − h(1/5)) = (log(2/5)+4 log(8/5))/9. So

  B₂ = (5/2)Δ − J_{1,2} < 0.03451,                (3.4)

and ν_s ≤ B₂/(2 log(3/2)+(2/3) log(5/4)) < 0.036. For m = 24 see §7. ∎

## 4. Proof of Theorem 3

*[Change of law: from σ to a mixture.]* For a string w put

  X = σ[w], Y = σ[g₁w], Z = ν[Cw], V = ν[g₂Cw],
  D[w] = (X+Y+2Z+2V)/6, p = (X+Y)/(6D[w]), q = X/(X+Y).

D is a probability on rays that mixes the two sides. The inequality in (O) fails for n = |w|+1 and rays in [w] if and only if X > 2(Z+V); call w *bad* then. For n = 0 it holds, since 1 < 2.

**Two pairs of laws.** By (1.4), ν[1w] = (X+Y)/6 and ν[C(1w)] = ν[2Cw] = (Z+V)/3.
- *First pair:* ν and ν∘C, on strings 1w. The mixture gives 1w the mass D[w]/2, and the posterior of ν is p. The mirror images 2Cw have posterior 1−p and the same relative entropies. So averages over the mixture are averages over D.
- *Second pair:* σ and σ∘g₁, on strings w. The mixture gives w the mass (X+Y)/2 = 3pD[w]; the posterior of σ is q. By (2.1) the divergence is J_{1,m}.

**Stopping.** Let N > m, and let no string of length at most m be bad. Follow a ray to its first bad prefix, but at most to length N, and call the prefix reached w. For k ≤ m let p₀ be the value of p at its prefix of length k, and q₀ that of q at length m. By (3.1) for the first pair from length k+1 on, with weight 2, and for the second from length m on,

  E_D[2kl(p‖p₀)+3p·kl(q‖q₀)] ≤ 2(J₂ − J_{2,k+1})+(J₁ − J_{1,m}) =: β.                (4.1)

**The cost of a bad string.** At a bad w put x = pq = X/(6D[w]), y = p(1−q), z = 1−p = 2(Z+V)/(6D[w]). So x > z. By the chain rule, applied twice,

  2kl(p‖p₀)+3p·kl(q‖q₀) ≥ 2(kl(p‖p₀)+p·kl(q‖q₀)) = 2KL((x,y,z)‖(p₀q₀, p₀(1−q₀), 1−p₀)) ≥ 2(x+z)kl(t‖t₀),

where t = x/(x+z) > ½ and t₀ = p₀q₀/(p₀q₀+1−p₀). Suppose t₀ < ½. For t > t₀ the quotient kl(t‖t₀)/t increases, because t²·(d/dt)(kl(t‖t₀)/t) = log((1−t₀)/(1−t)) > 0. At t = ½ it equals log(1/(4t₀(1−t₀))). As x = t(x+z), the cost is at least 2x·log(1/(4t₀(1−t₀))). *[Change of law: back to σ.]* We have D[w]·x = X/6 = σ[w]/6. Let δ_N be the σ-probability of a bad prefix of length at most N. If t₀ ≤ t* < ½ always, then the bad strings contribute to (4.1) at least

  (δ_N/3)·log(1/(4t*(1−t*))).                (4.2)

**The general bound.** Take k = m. By (2.4), β ≤ B_m − 2(J_{2,m+1} − J_{2,m}). With the values X, Z, V at the prefix of length m, t₀/(1−t₀) = X/(2(Z+V)) is the quotient in the definition of ρ_m. So t₀/(1−t₀) ≤ ρ_m, and 4t₀(1−t₀) ≤ 4ρ_m/(1+ρ_m)². Insert this in (4.2) and let N → ∞.

**By hand.** Take m = 2 and k = 1. Then β ≤ B₂ by (2.4). No string of length at most 2 is bad: for |w| = 0, 1 because S₁ = 1, S₂ ≤ 2 and L₁, L₂ ≥ 2; for |w| = 2 the largest quotient is ρ₂ = 4/9. At |w| = 1 one finds D[w] = ½ and p₀ = 1/3 for both strings. By the table q₀ ≤ 4/5. So t₀ = q₀/(q₀+2) ≤ 2/7, and the bad strings cost at least (δ_N/3) log(49/40).

The other strings also cost something. At a bad string p ≥ x > z = 1−p, so p > ½ and p − 1/3 ≥ p/3 ≥ x/3. Hence E_D[p − 1/3; bad] ≥ δ_N/18. Under D the stopped p has mean 1/3, so E_D[1/3 − p; not bad] ≥ δ_N/18. By kl(p‖1/3) ≥ 2(p − 1/3)² and the Cauchy–Schwarz inequality, the strings that are not bad cost at least 4(δ_N/18)² = δ_N²/81. Together

  δ_N·log(49/40)/3+δ_N²/81 ≤ B₂.

The left side increases with δ_N and exceeds 0.0353 > B₂ at 12/25. So δ_N is below a constant less than 12/25 for every N. ∎

## 5. Proof of Theorem 4

**Orbits.** By (1.1), Cg₁(1u) = 1Cg₁u, Cg₂(1u) = 1Cg₁²u and g₁²(1u) = 1g₂g₁u. The group generated by Cg₁, Cg₁² and g₂g₁ contains g₁, then C, then g₂, so it is G. Hence the orbit of 1u contains 1γu for all γ ∈ G, and with C it is {1,2} × Gu, which contains 2u. So

  G(1u) = G(2u) = {1,2} × Gu, and G is transitive on the strings of each length.                (5.1)

**(0).** By (5.1), E = {1,2} × E′ with E′ again invariant. By (1.4) and g_iE′ = E′, σ(E) = σ(E′)/3+2ν(E′)/3 = ν(E). This holds for every invariant set, so σ(E′) = ν(E′) = σ(E) = ν(E) =: e.
For μ = σ, ν we show μ([w]∩E) = μ[w]e for all strings w and all invariant E, by induction on |w|. For w = jv we have [w]∩E = j([v]∩E′) and g_j([v]∩E′) = [g_jv]∩E′. Insert this in (1.4) and use the claim for v and g_jv. So E is independent of all cylinders under both laws, hence of itself, and e = e².

**F is invariant,** because quotients for γγ₀ and γ₀ can be divided, and Borel, since G is countable.

**(i) ⇒ (iii).** Write μ ~ μ′ for equal null sets.
- *ν.* Applying C to (i) gives ν ~ ν∘C, and ν∘C = ν∘g₂⁻¹. So the class of ν is invariant under C and g₂.
- *The letter 1.* By (1.4), ν∘C(1E) = ν(2CE) = (ν(CE)+ν(g₂CE))/3, which vanishes exactly if ν(E) = 0. As ν ~ ν∘C, for all Borel E: ν(1E) = 0 if and only if ν(E) = 0.                (5.2)
- *σ ~ ν.* We have σ ≤ 2ν. Choose Q with σ(Q) = 0 and σ ~ ν outside Q. By (1.4), σ(2E) = 0 implies ν(E) = 0, and then ν(2E) = 0, since ν(g₂E) = 0 too. So ν(Q ∩ [2]) = 0. Write Q ∩ [1] = 1Q′. Then σ(Q′) = 3σ(1Q′) = 0, so ν(Q′∖Q) = 0. Iterate with (5.2): up to ν-null sets, Q ⊆ 1Q ⊆ 11Q ⊆ …, so Q ⊆ [1^k] for every k. As ν[1^k] ≤ (2/3)^k, ν(Q) = 0. So σ ~ ν.
- *g₁.* σ∘g₁⁻¹ = σ∘C ~ ν∘C ~ ν ~ σ. So the common class is invariant under g₁, g₂ and C, hence under G.

**(iii) ⇒ (v).** For γ ∈ G the quotient L_{m+1}(γx)/L_{m+1}(x) = ν∘γ[w]/ν[w], where w is the prefix of x of length m, converges for ν-almost every x to the density of ν∘γ with respect to ν. By (iii) this limit is finite and positive almost surely. The same holds for 2S_{m+1}(γx)/L_{m+1}(x) and σ∘γ. All terms are positive and G is countable, so ν(F) = 1.

**(v) ⇒ (i), (ii).** By (0) ν(F) = σ(F) = 1. On F, L_n(x)/L_n(Cx) and S_n(x)/S_n(Cx) are bounded. So ν_s = 0 by Theorem 2, and σ ≪ σ∘C by §3 with μ = σ.

**(ii) ⇒ (i).** (ii) gives σ ~ σ∘C. By (1.4), σ(2E) = 2ν(E)/3 and σ∘C(2E) = σ(1CE) = σ(CE)/3. So ν ~ σ∘C ~ σ. Apply C: ν∘C ~ σ ~ ν.

**(iii) ⇒ (iv) ⇒ (i).** θ_*ν(E) = ν(1E)+ν(2E) = (σ(E)+σ(g₁E))/6+(ν(E)+ν(g₂E))/3. Under (iii) this vanishes when ν(E) = 0. Conversely (iv) gives ν∘g₂ ≪ ν. Put g₂⁻¹E for E: ν ≪ ν∘g₂⁻¹ = ν∘C. ∎

## 6. Proofs of Proposition 5 and Theorem 6

### 6.1 Proposition 5

By (3.3), s = s_ν is allowed, so ν_s ≤ K_m. As c_m(w) is at least the denominator in Theorem 2, K_m is at most the bound there.

*If K_m → 0.* Then ν_s = 0. From log(1/p) = log(1+ν[Cw]/ν[w]) ≤ ν[Cw]/ν[w] we get Σ_w ν[w]·2 log(1/p) ≤ 2. In the same way, with ν[v′] = (3/2)σ[2v′], Σ_w ν[w]·(2/3) log(1/a) = Σ_{|v′|=m−1} σ[2v′] log(1/a) ≤ σ([1]) = 1/3. So Σ_w ν[w]c_m(w) ≤ 7/3, and s = min(1, 3B_m/7)·ν is allowed. Hence K_m ≥ min(1, 3B_m/7) > 0. So B_m → 0, and d = log 2 by Proposition 1.

*Conversely* let d = log 2, so B_m → 0, and let η > 0. The strings with c_m(w) ≥ η contribute at most B_m/η to Σs(w). So K_m ≤ ν{c_m < η}+B_m/η. If c_m(w) < η, then p > e^{−η/2}. Under ν the values p along a ray converge to p_∞, so limsup_m K_m ≤ ν{p_∞ ≥ e^{−η/2}}. For η → 0 this tends to ν{p_∞ = 1} = ν_s. So K_m → 0 if ν_s = 0. ∎

### 6.2 Theorem 6(a)

Let h permute the strings of each length and respect prefixes; call it an *automorphism*. The sum ov_n(h) = Σ_{|w|=n} min(ν[w], ν[hw]) depends only on the action of h on the strings of length n, and it decreases to ov(ν, ν∘h).

*[Change of law: from ν to 𝔪.]* Let the infimum be c > 0. Let Ḡ be the closure of G among the automorphisms, a compact group with Haar probability dh (uniform on the finite group by which G acts on each length). Each h ∈ Ḡ agrees with an element of G on the strings of length n. So ov(ν, ν∘h) ≥ c for all h ∈ Ḡ. The law ∫ν∘h dh is G-invariant, so by (5.1) it is 𝔪. If ν were singular to 𝔪, take N with ν(N) = 1 and 𝔪(N) = 0. Then ν(hN) = 0 for almost every h, and ov(ν, ν∘h) = 0, a contradiction. By [CO, Lemma 2.3] ν and 𝔪 have the same null sets.

*[Change of law: from 𝔪 to ν.]* Conversely let ν have the density φ > 0 against 𝔪. Choose δ > 0 with 𝔪(φ > δ) ≥ 3/4. The density of ν∘γ is φ∘γ. Both densities exceed δ on a set of 𝔪-mass at least ½, so the overlap is at least δ/2. ∎

### 6.3 Theorem 6(b)

**From (CR).** We have ν[u] ≤ Rν[Cu] for all u, so ν^w[v] ≤ R²(ν∘C)^w[v], and the overlap is at least R⁻².

**From equal null sets of ν and 𝔪.** *[Change of law: from σ and ν to 𝔪.]* σ ≤ 2ν has a density ψ. By (1.4) ψ(2u) > 0 and ψ(1u) = (2/3)ψ(u) almost everywhere. So {ψ = 0} lies in [1^k] for every k, up to null sets, and is null. As in (a), with one δ for both densities, some c > 0 bounds from below the overlap of any two of the laws σ∘γ, ν∘γ, γ ∈ G.
Let ℓ₀ℓ₁…ℓ_r be the row after |w| steps of the expansion of a 2 with first letters w. Put γ_k = g_{ℓ_{k−1}}⋯g_{ℓ₀}, μ₁ = σ and μ₂ = ν. If v lists the next first letters at the left end of the row, γ_kv lists those at ℓ_k. Lengths add over the row, so

  ν^w = Σ_k (ℓ_k/Σ_jℓ_j)·μ_{ℓ_k}∘γ_k.                (6.1)

As (ν∘C)^w = ν^{Cw}∘C, the other side is such an average as well. The minimum of two sums is at least the sum of the minima. So the overlap of two averages, with weights ω_k and ω′_l, is at least the average of the overlaps with weights ω_kω′_l. This gives (UO) with c.

**What (UO) gives.** Let c > 0 be the infimum in (UO), X_n(v) = log(ν^w[v₁…v_n]/(ν∘C)^w[v₁…v_n]), λ₀ = log(2/c) and λ₁ = λ₀+log 2. If a row has N letters, the next length lies between N and 2N. So ν[wj]/ν[w] lies in [1/3, 2/3], also for ν∘C, and X changes by at most log 2 in a step.
*[Change of law: from (ν∘C)^w to ν^w.]* Let V be the event X_n ≥ λ₀ for some n. Summing over the first such prefixes, (ν∘C)^w(V) ≤ e^{−λ₀} = c/2, so ν^w(V) ≤ c/2+1−c = 1−c/2. At the first such prefix v, X ≤ λ₁, and afterwards X is this value plus the same process for the string wv. By induction

  ν^w(sup_n X_n ≥ kλ₁) ≤ (1−c/2)^k for k = 0, 1, 2, …                (6.2)

So the ν^w-mean of X_n is at most 2λ₁/c for all n. For empty w this is the relative entropy of ν to ν∘C on n letters. Also, by (6.2) for empty w, L_n(x)/L_n(Cx) is bounded for ν-almost every x, so ν_s = 0 by Theorem 2. ∎

## 7. The computation

All 2^m lengths S_{m+1}(w), L_{m+1}(w), m ≤ 25, are computed as exact integers from (1.1) and (1.2). By (2.2), 3^m(J_{1,m} − log 2) and 2·3^m(J_{2,m} − log 2) are sums of terms ±v log v with integers v. Each logarithm is enclosed between two rational numbers; all else is exact and rounded outward. For m = 24 the rounded values are B_m = 1.2006·10⁻⁷, u_m = .79440, a_m = .99997 and ρ_m = .55969, and the proved bounds are ν_s < 2.61·10⁻⁷ (law ν) and 3.62·10⁻⁶ in Theorem 3 (law σ). The output in `expected/` covers m = 2 to 24 and shows that (O) holds for all n ≤ 26 and all rays (worst case), as Theorem 3 requires. `check.sh` runs the program and compares (1.1) to (1.4) with literal words on short strings.

## 8. What is open

- **Do (CR) and (O) hold?** Every string has positive σ-mass, so (O) holds if and only if the probability in Theorem 3 is 0.
- **Do (UO) and ν_s = 0 hold?** For the row ℓ₀ℓ₁… of (6.1) let r(w) = Σ(−1)^kℓ_k/Σℓ_k. Then ν^w[1] − (ν∘C)^w[1] = −(r(w)+r(Cw))/6. Let e_m = max_{|w|=m} |r(w)+r(Cw)| (worst case, no law). *Does e_m tend to 0?* Data (exact lengths of §7, rounded): e_m = .2968, .1176, .0394, .0167, .0060 for m = 6, 10, 14, 18, 23. They are not monotone (e₈ < e₉) and say nothing about larger m. If Σe_m² < ∞, then (UO) holds. Indeed, with a = ν^w[1] and b = (ν∘C)^w[1], both in [1/3, 2/3], the relative entropy of the next letter is at most (a−b)²/(b(1−b)) ≤ e_{|w|}²/8. So the relative entropy K of ν^w to (ν∘C)^w is at most Σe_m²/8 on any number of letters. The overlap is at least ½e^{−K}, by the inequalities of Cauchy–Schwarz and Jensen. That e_m → 0 alone suffices is not known to us.
- *K.* How the first letters at the cuts of K, or at the ancestors of its sites, are distributed is not known.

## References

[CO], [DL], [DZ], [LC] and [OR] are notes by the author in this repository.

- [CO] *Smooth words over {1,2}: when the count and the entropy have exactly the critical order*, [entropy/critical-order](../../entropy/critical-order/NOTE.md).
- [De] F. M. Dekking, *On the structure of self-generating sequences*, Séminaire de Théorie des Nombres de Bordeaux 1980–81, Exposé 31.
- [DL] *The size of windows under Dekking's law on smooth words*, [measures/dekking-law](../../measures/dekking-law/NOTE.md).
- [Du] R. Durrett, *Probability: Theory and Examples*, 5th ed., Cambridge University Press, 2019.
- [DZ] *A zero-one law for opposite-parity repeats, and Dekking's conjecture*, [structure/dekking-zero-one](../dekking-zero-one/NOTE.md).
- [GKV] R. Grigorchuk, R. Kogan and Y. Vorobets, *On Mealy–Moore coding and images of Markov measures*, preprint, arXiv:2102.05539.
- [Ke] M. S. Keane, *Ergodic theory and subshifts of finite type*, in: Ergodic Theory, Symbolic Dynamics and Hyperbolic Spaces, Oxford University Press, 1991, 35–70.
- [LC] *Comparing the two sides of a cut in iterated run-length expansions*, [structure/local-comparison](../local-comparison/NOTE.md).
- [OR] *Balance along one tower of the Kolakoski recursion*, [measures/one-ray](../../measures/one-ray/NOTE.md).
- [Mac] N. MacAulay, *Group theory of the Kolakoski sequence*, preprint, arXiv:2605.14234.
