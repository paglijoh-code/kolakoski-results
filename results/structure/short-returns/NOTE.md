# Without balanced ergodic laws, short words keep returning

**Author:** Johnny Paglino

*Version 1.2. The thresholds in Corollaries 7(b), D(c), U(a) and R(d) for ergodicity of Dekking's law are lower, by [FL, Theorem A]. Added in version 1.1: Theorems U and R and Corollaries U and R at the end of Section 5. With Corollary U Theorem 2 is stronger and has a shorter proof, and the sufficient estimate (2.1) and Corollary 9 have better numbers. The changes are listed in `CHANGELOG.md`.*

**Abstract.** A two-sided sequence over {1,2} is smooth if one can pass to its sequence of run lengths again and again without leaving the alphabet. These are the sequences around the Kolakoski sequence K. Call an ergodic shift-invariant probability on them *balanced* if it is invariant under exchange of 1 and 2. It is open whether a balanced ergodic law exists. If none exists, every ergodic law has the 2-adic odometer as a factor [OD]. We draw finite consequences from this second case.

Dekking's law [De] is a shift-invariant probability on the smooth sequences (Section 1). It is open whether it is ergodic. Choose a site at random, that is, a site of a sequence drawn from Dekking's law. The *piece of height n* around it is the n-fold expansion of one letter, n rows above. The *type* of the piece is this letter together with the n first letters of the piece in the rows below it; it determines the piece. Our simplest criterion is this. **If the probability that the type of the piece of height n around a random site occurs only once in the piece of height 2n around the same site does not tend to 0 as n → ∞, then Dekking's law is ergodic, and in almost every sequence drawn from it both letters have frequency 1/2** (Corollary R(d)). It is not proved that this happens. For n ≤ 11 this probability is at least 0.965, which proves nothing about large n.

A typical piece is the piece around a random site. If no balanced ergodic law exists, then

- the type of the piece of height n around a random site occurs again to the right after only e^{o(n)} pieces of height n, with probability tending to 1 (Theorem R);
- for every θ > 0, the type of the piece of height n around a random site occurs a second time in the piece of height (1 + θ)n around it, with probability tending to 1 (Corollary U);
- inside a typical large piece almost all sites lie in small pieces of only 2^{o(n)} types, although 2^{n+1} types exist, and the parity of the number of runs 22 before a small piece is almost a function of its type (Theorem 1);
- in the mean over the heights of the large pieces, the two halves of a typical large piece contain the small pieces of each type in almost equal proportions, unless one half is only a small part of the piece (Corollary D);
- for every γ > 0 and all large n there is a smooth word V of even length at most e^{γn} that returns at least the share e^{−3.5·10⁻¹⁰n} of all strings of n first letters to themselves (Theorem 2, with a computer-assisted constant);
- for such a word, and for almost all of these strings, high powers of 2 divide the lengths of almost all of the first n expansions of V (Corollary 9).

So if one of these conclusions fails, a balanced ergodic law exists. The first one gives a condition on returns: *a balanced ergodic law exists if, for infinitely many n and with probability bounded below, the type of the piece of height n around a random site next occurs to the right only after exponentially many pieces of height n* (Theorem R(b)). It also exists if, for some γ > 0 and infinitely many n, the divisibility in the last item is less probable than stated in (2.1) for every smooth word V of even length at most e^{γn}. None of these conditions is proved. We give the exact rule that governs the powers of 2 over two levels. We also show that the identities between lengths and letter imbalances behind it, together with any bound on the imbalance of the form c·length, cannot give the bound (2.1): there are formal towers of integers that satisfy these identities and such a bound, and stay divisible by any given power of 2 with probability close to 1 (Proposition 12).

We do not know whether a balanced ergodic law exists. Nothing here concerns the density of 2s in K.

**Status.** Theorem 1, Theorem 2 with the constant δ, Theorem 3, Propositions 4, 5, 6, 10, 12 and D, Theorems U and R and Corollaries 7, D, U and R are proved by hand, from [OD], [IG], [DZ], [DL] and [FL]. The thresholds changed in version 1.2 (Corollaries 7(b), D(c), U(a), R(d)) were checked by a separate AI reader. The *value* δ < 3.48·10⁻¹⁰ in Theorem 2, in the sufficient estimate (2.1) and in Corollary 9 is computer-assisted: it is [DZ, Theorem 23], which rests on the exhaustive search of [DB]. Proposition 11 uses the computer-assisted letter bound of [WF, Lemma 2]. Corollary R and the remark on sharpness after it were supplied by the version 1.1 reader named next and checked by another AI reader who was not blind. The other parts new in version 1.1 were read by a further independent blind AI reader (the version 1.1 reader), in two passes: first Theorem U and Corollary U with their proofs, the present form of Theorem 2 with the part of its proof after Claim 3, and the present form of (2.1) and Corollary 9; then Theorem R with its proof and the paragraph on the order of the sufficient conditions in Section 7. This reader checked them line by line, tested (5.8), Theorem U(a) and Step 2 of the proof of Theorem 2 by enumeration for n ≤ 7, and (5.11) and Theorem R(a) on periodic rows, and found no error in the proofs; the repairs of wording are applied. Remark 4 after Corollary U, with the bound c < 3/2 in Theorem 1(d) that rests on it, was supplied by the version 1.1 reader and checked by another AI reader who was not blind. Version 1 was read as follows. An independent blind AI reader read the whole text except the part on the two halves of a cell, checked every proof line by line, opened the quoted theorems except [De], and found no error in the proofs; the repairs of wording are applied. In a second pass the same reader read that part, checked its proofs line by line and by enumeration for n ≤ 6, and found no error in Proposition D and Corollary D(a), (c); the reading of Corollary D(b) was corrected. Corollary 7(b) with the constant 1/2 (replaced by 27/67 in version 1.2, from [FL]), the paragraph on formal towers in Section 8, the form of Corollary D(b) with ε and the details on H(T_h)/h in the proof of Corollary D(c) were supplied by that reader and checked by a second AI reader who was not blind. `check.sh` tests the finite identities on small cases, and `check-unique.sh` recomputes the values of U(n,n) for n ≤ 11. No proof depends on them.

**Disclosure.** This result was discovered with AI research tools, directed by the author.

---

## 1. Setting

**Words and sequences.** All letters are 1 or 2. A word has at least one letter, unless the empty word is named. For a letter c let c̄ = 3 − c. C exchanges the letters, S is the shift, (Sx)_n = x_{n+1}. For a word w, |w| is its length and χ(w) the sum of its letters. X is the space of *smooth* two-sided sequences: x has finite runs, its sequence of run lengths Δx is again over {1,2}, and so on without end. The run that contains site 0 has index 0 in Δx. A finite word is smooth if it occurs in some x ∈ X. A *law* is a shift-invariant Borel probability on X. Put q = 3/2.

For a word w and a letter c let I_c(w) be the word whose run lengths are the letters of w, whose first letter is c, and whose letters alternate from run to run. So |I_c(w)| = χ(w). For y ∈ X let E_c(y) ∈ X be the sequence with Δ(E_c(y)) = y whose run number 0 starts at site 0 and has the letter c.

**Columns.** A *column* of height n is a string s = (s₁, …, s_n) of letters. For a word V put

W₀ = V, W_j = I_{s_j}(W_{j−1}), L_j = |W_j|.  (1.1)

L_j depends only on s₁, …, s_{j−1}. *Crossing* V changes the column s into g_n(V)s: its entry number j is s_j if L_{j−1} is even and s̄_j if L_{j−1} is odd. This is the rule for the first letters of the n rows at the right end of V if they are s at its left end [OD, Section 3]. g_n(V) is a permutation of {1,2}^n, and g_n(VV′) = g_n(V′)g_n(V).

**Complement rule.** I₁(w) and I₂(w) are complementary, so

χ(I₁(w)) + χ(I₂(w)) = 3χ(w).  (1.2)

**Cells and types.** Let x ∈ X and n ≥ 0. The *n-cell* of site 0 is the piece of x that lies n rows below the letter c = (Δⁿx)₀. Its *type* is T_n(x) = (c; s₁, …, s_n), where s₁, …, s_n are the first letters of this piece in the rows Δ^{n−1}x, …, Δx, x. Let j_n(x) ≥ 0 be the number of sites of the cell to the left of site 0. The type v = (c; s) determines the cell as a word, W_n(v) (take V = c in (1.1)), with length L_n(v). There are 2^{n+1} types. By (1.2), with L₁ = c,

Σ_s L_n(c; s) = 2c·3^{n−1} for n ≥ 1, and Σ_v L_n(v) = 2·3ⁿ.  (1.3)

For n ≥ 1 every n-cell consists of whole runs. For H ≥ n every H-cell is a concatenation of n-cells, and its type determines their types. An H-cell as a word is called a *tile* of height H.

A word without 222 of length N has at most 2N/3 + 1 letters 2. So L_{k+1}(v) ≤ (5/3)L_k(v) + 1, where L₀ = 1. By induction L_n(v) + 3/2 ≤ (5/2)(5/3)ⁿ. We use the weaker bound

L_n(v) ≤ 4·(5/3)ⁿ.  (1.4)

Let F_n be the finite σ-field generated by (T_n, j_n). It increases with n. For every law μ, both ends of the n-cell of site 0 recede to infinity μ-almost surely, and the F_n together generate the Borel sets up to μ-null sets [OD, Proposition 12, proof].

**Laws of the derivative.** For a law μ let D_*μ be the law of Δx when x is drawn from μ conditioned on a run start at site 0. It is a law, and it is ergodic if μ is. **[law]** If x is drawn from μ itself, Δx has the density y₀/𝔼[y₀] with respect to D_*μ. So the two laws have the same null sets. An ergodic law μ with D_*μ = θ is a *lift* of θ. A *k-step lift* of θ is the last member of a chain θ = θ₀, θ₁, …, θ_k in which each θ_{i+1} is an ergodic lift of θ_i (k ≥ 0).

An ergodic law is *locked* if it has the eigenvalue −1, that is, if there is a measurable f = ±1 with f∘S = −f almost everywhere. Otherwise it is *free*. It is *balanced* if it is invariant under C. We use [OD, Lemma 3]:

- (L1) If θ is free it has exactly one ergodic lift. In it the colour of a run is a fair coin independent of Δx, and it is balanced.
- (L2) If θ is locked it has exactly two ergodic lifts, and C exchanges them. In each of them x₀ is almost surely a function of Δx.

So an ergodic μ is balanced if and only if D_*μ is free. (In (L1), [OD] shows that the base law of every lift is the product with the fair coin; so the lift is unique. In (L2) the letter of a run start is a function of Δx, and x₀ is the letter of the run start of its run, which has the same Δx.)

**The alternative.** [OD, Theorem 1] says for {1,2}: either a balanced ergodic law exists, and then for almost every point of it both letters have frequency exactly 1/2; or every ergodic law has all eigenvalues exp(2πi/2^k) and so has the 2-adic odometer as a measurable factor. Which case holds is open.

**Dekking's law.** Let ν be Dekking's law [De]. We use it in this form [IG, Definition 1.3 and Lemma 1.6]: for every n,

under ν the pair (T_n, j_n) is uniform on all 2·3ⁿ pairs (type, position).  (1.5)

So a tile of height H, seen from a site drawn from ν, has the law

P_H(t) = L_H(t)/(2·3^H),

and given the tile the site is uniform in it. ν is invariant under C, because C changes only the last entry of the type. Moreover D_*ν = ν, and at a run start the colour is a fair coin independent of Δx. *Proof.* Let u be the last entry of T_{n+1}(x). A run start of x with T_n(Δx) = v and j_n(Δx) = i has mass 1/(2·3^{n+1}) for each of the two values of u, and its colour is u or ū according to the parity of i. ∎

Let Ξ = Ξ(x) be the ergodic component of a point x drawn from ν, and π its law, a probability on the ergodic laws. Put

**𝔟 = π(balanced laws)**, the ν-mass of the balanced ergodic components.

If no balanced ergodic law exists, then 𝔟 = 0. All results below assume only 𝔟 = 0. We do not know whether 𝔟 > 0; if ν is ergodic then 𝔟 = 1.

## 2. Results

**The sign.** In a tile t of height H ≥ n ≥ 1 give each n-cell the *sign* + or − according to whether the number of runs 22 of t to the left of this cell is even or odd. Let p_t(v,σ) be the share of the sites of t that lie in n-cells of type v and sign σ, and p_t(v) = p_t(v,+) + p_t(v,−). Put

M_n(t) = Σ_v min{p_t(v,+), p_t(v,−)}, Ent_n(t) = −Σ_v p_t(v) log₂ p_t(v).

> **Theorem 1 (inside one tile).** (a) For all H ≥ n ≥ 1 and t with law P_H,
> 𝔼 Ent_n(t) ≤ A_n, where A_n/n → 𝔟.
> The numbers A_n do not depend on H.
>
> (b) If 𝔟 = 0, then sup_{H≥n} 𝔼_{P_H} M_n(t) → 0 as n → ∞.
>
> (c) So let 𝔟 = 0, for instance because no balanced ergodic law exists. For every ε > 0, uniformly in H ≥ n and with probability tending to 1 as n → ∞, a list of at most 2^{εn} types, each with one sign, contains the type and the sign of all n-cells of t except for a share at most ε of the sites. The list may depend on t.
>
> (d) Let 𝔟 = 0, H = 2n and 1 < c < 3/2. Choose a uniform site of t, and let v be the type of its n-cell. With probability tending to 1, t contains at least cⁿ cells of type v, and all but a share o(1) of them have the same sign.

*Sampling.* t is a finite tile drawn from P_H, that is, with weight proportional to its length; the site is uniform in t. K is not involved.

> **Theorem 2 (near returns).** For a word V let
> fix_n(V) = 2^{−n}·#{s ∈ {1,2}ⁿ : g_n(V)s = s},
> which is the probability, for fair letters s₁, …, s_n, that L₀, L₁, …, L_{n−1} in (1.1) are all even. Let δ ≥ 0 be the constant of Section 6; by [DZ, Theorem 23] (computer-assisted) δ < 3.48·10⁻¹⁰. Suppose that 𝔟 = 0.
>
> (a) *Word form.* For all γ > 0 and κ > δ and all large n there is a smooth word V of even length |V| ≤ e^{γn} with fix_n(V) ≥ e^{−κn}.
>
> (b) *Mean form.* Let (T′, i) have the law R_n: T′ is a tile type of height n with probability χ(U)/3^{n+1}, where U = W_n(T′), and i is a place in U = U₀U₁…U_{ℓ−1} chosen with probability U_i/χ(U). For all γ > 0 and η > δ and all large n
> 𝔼_{(T′,i)} Σ_{j : i<j≤i+e^{γn}, j<ℓ, U_j=U_i} fix_n(U_iU_{i+1}…U_{j−1}) ≥ e^{−ηn}.

So there are such words V_n with |V_n| = e^{o(n)} and fix_n(V_n) ≥ e^{−(δ+o(1))n}. Version 1 needed γ > δ in both parts, and κ > 2δ in (a). The statement is asymptotic: we have no bound for the n from which on it holds, and no finite computation can test it.

> **Theorem 3 (low powers of 2 are fatal).** Let V be a word of even length, s₁, s₂, … fair letters, L_j as in (1.1) and v_m = v₂(L_m), the exponent of 2 in L_m (v₂(0) = ∞). For a ≥ 1, 0 < ϱ < 1 and n ≥ 1
> Pr(L₀, …, L_{n−1} are even, and v_m ≤ a for at least ϱn of the levels m < n) ≤ (1 − 2^{−a})^{ϱn/(2a) − 2}.

Theorems 2 and 3 together say that in the second case of the alternative there are short words whose lengths stay divisible by high powers of 2 with a probability that is not very small (Corollary 9). Conversely:

> **Corollary (a sufficient estimate; computer-assisted through the value of δ).** Suppose that for some γ > 0 and infinitely many n every smooth word V of even length |V| ≤ e^{γn} satisfies, for fair letters,
> Pr(L₀, …, L_{n−1} are even, and 2¹¹ divides L_m for at least (1 − 10⁻⁵)n of the levels m < n) ≤ e^{−3.6·10⁻¹⁰n}.  (2.1)
> Then 𝔟 > 0. In particular a balanced ergodic law exists, and there are smooth sequences in which both letters have frequency exactly 1/2.

(2.1) is not proved. It asks for less than the estimate in version 1, which had γ = 3.5·10⁻¹⁰, the power 2⁹ and the bound e^{−7.2·10⁻¹⁰n}: now γ > 0 may be as small as we like, the event is smaller, and the bound is larger. Proposition 12 says that the identities of Section 7 do not suffice for it. A mean over the words of Theorem 2(b) is enough (Corollary 9(c)).

## 3. Runs 22 and balanced laws

We compute in F₂ = ℤ/2. A measurable d: X → F₂ *has a transfer* on an ergodic law μ if d = h∘S + h μ-almost everywhere for some measurable h: X → F₂. Sums and shifts of functions with a transfer have one. The constant 1 has a transfer on μ if and only if μ is locked (put f = (−1)^h). Let

d(x) = 1 if x₀ = x₁ = 2, else 0;  d₁(x) = 1 if x₀ = x₁ = 1, else 0.

**Lemma A.** Let θ be an ergodic law all of whose k-step lifts, k ≥ 0, are locked. Then for every r ≥ 1 there is a measurable h: X → ℤ/2^r with h(Sy) − h(y) = y₀ mod 2^r for θ-almost every y.

*Proof.* This is [OD, Proposition 6 and Lemma 7] with a weaker hypothesis. There it is assumed that no ergodic law is balanced, hence that every ergodic law is locked. The proofs use this only for the following laws η: F: X → {1,2}^k is a measurable section, F(Sy) = g_k(y₀)F(y) for θ-almost every y, and η is the normalised image of θ under the tower (y, j) ↦ S^j x(y), where x(y) is the row k steps below y that starts at the origin with the first letters F(y), and 0 ≤ j < L_k(y₀; F(y)). We show that η is a k-step lift of θ. For k = 0, η = θ. Let k ≥ 1, let F′ be F without its last entry, a section of depth k − 1, and η′ its law. By [OD] η and η′ are ergodic. If x = S^jx(y), then Δx is a shift of the row with the first letters F′(y), by a number of sites that stays inside the piece below y₀. So the law of Δx under η is absolutely continuous with respect to η′. It has the same null sets as D_*η. Both D_*η and η′ are ergodic, so D_*η = η′. Induction on k gives the claim. ∎

**Lemma B.** Let μ be an ergodic law such that θ = D_*²μ satisfies the hypothesis of Lemma A. Then d has a transfer on μ.

*Proof.* D_*μ and μ are lifts and 2-step lifts of θ, so they satisfy the hypothesis of Lemma A too.

*Step 1: a phase mod 4 on D_*μ.* Let h: X → ℤ/4 be as in Lemma A for θ and r = 2. For y ∈ X let j(y) be the position of site 0 in its run, 0 ≤ j(y) < (Δy)₀, and a(y) = h(Δy) + j(y) mod 4. Inside a run j grows by 1; at the end of a run j falls from (Δy)₀ − 1 to 0 and h(Δy) grows by (Δy)₀. So a(Sy) = a(y) + 1 for D_*μ-almost every y.

*Step 2: the letter 2.* By Lemma A for μ and r = 1, x₀ mod 2 has a transfer on μ. As μ is locked, 1 has one. So the function 1[x₀ = 2] = x₀ + 1 mod 2 has a transfer on μ.

*Step 3: starts of runs 22 or 2.* Let r(x) = 1 if a run of the letter 2 starts at site 0, else 0. Write x = S^jE_c(y) with y = Δx, c = x₀ and 0 ≤ j < y₀. For a = a(y), represented in {0,1,2,3}, put

G(y,c) = ⌊a/2⌋ + a·(1 + 1[c = 2]) mod 2, h′(x) = G(y,c) + 1[j ≥ 1]·1[c = 2].

First, G(Sy, c̄) + G(y,c) = 1[c = 2]. Indeed ⌊a/2⌋ changes under a ↦ a + 1 mod 4 exactly when a is odd. For c = 2 the sum is a + (a + 1) = 1, for c = 1 it is a + a = 0. Now h′(Sx) + h′(x) = r(x): from j = 0 to j = 1 inside a run it is 1[c = 2]; from j = 1 to the next run it is G(Sy,c̄) + G(y,c) + 1[c = 2] = 0; from j = 0 to the next run (y₀ = 1) it is 1[c = 2]. In each case this is r(x). So r has a transfer on μ.

*Step 4.* r(x) + 1[x₀ = 2] = 1 exactly if x₀ = 2 and no run starts at site 0, that is, if x₋₁ = x₀ = 2. So r(x) + 1[x₀ = 2] = d(S⁻¹x). The left side has a transfer, hence d has one. ∎

> **Proposition 4.** Over {1,2} a balanced ergodic law exists if and only if d has no transfer on some ergodic law.

*Proof.* If no balanced ergodic law exists, then all ergodic laws are locked by (L1), so Lemma B applies to every ergodic μ. Conversely let μ be balanced and ergodic. Then θ = D_*μ is free. We have

d + d₁ = 1[x₀ = x₁] = 1 + 1[x₀ = 2] + 1[x₁ = 2].

The sum of the last two terms has a transfer. If d and d₁ both had a transfer on θ, then 1 would have one, and θ would be locked. If d₁ has no transfer on θ, then d has none on C_*θ. ∎

This uses that a full run 22 has two sites. Over {1,8} the corresponding statement for runs of eight letters is not claimed.

*Remark (why 22).* Crossing 22 changes exactly the fourth entry of every column of height 4. Indeed the lengths L₀, L₁, L₂, L₃ are 2, 4, 6, 9, for every choice of first letters. A change of the last entry commutes with every permutation of {1,2}⁴ that respects prefixes. So, for a word U whose first and last runs are complete, let U′ be U with all its runs 22 deleted (U′ may be the empty word, and then g₄(U′) is the identity). Then g₄(U) and g₄(U′) are equal or differ by the change of the last entry, according to the parity of the number of runs 22 in U. The sign in Theorem 1 is this parity.

**Components of ν.** Let κ_θ be the ergodic decomposition of the lift of θ with fair colours: κ_θ is the point mass at the lift in case (L1), and it gives mass 1/2 to each of the two lifts in case (L2) (the two graphs carry copies of θ, with the same roof). Let e(θ) be the mean of y₀ under θ, 1 ≤ e(θ) ≤ 2. Since ν is its own lift with fair colours, and by the uniqueness of the ergodic decomposition,

π = ∫ (e(θ)/q) κ_θ dπ(θ).  (3.1)

**[law]** The factor e(θ)/q is there because long runs give more sites. Three consequences:

- (C1) The law of D_*Ξ has the density e(θ)/q with respect to π. So it has the same null sets as π.
- (C2) 𝔟 = ∫_{θ free} (e(θ)/q) dπ(θ). So 𝔟 = 0 if and only if π(free laws) = 0.
- (C3) If N is a Borel set of ergodic laws with π(N) = 0, then for π-almost every θ no lift of θ lies in N. By induction the same holds for all k-step lifts, k ≥ 0.

(The set of θ with κ_θ(N) > 0 is a Borel set, so the induction can be continued.)

**Lemma C.** If 𝔟 = 0, then d has a transfer on π-almost every ergodic law. If 𝔟 > 0, then the ergodic laws on which d has no transfer have positive π-measure.

*Proof.* Let 𝔟 = 0. By (C2) and (C3), for π-almost every θ all k-step lifts of θ are locked. By (C1), applied twice, this holds for θ = D_*²ξ for π-almost every ξ. Use Lemma B. Let 𝔟 > 0. Then π(free) > 0. By the proof of Proposition 4, on every free ξ either d has no transfer, or d has none on C_*ξ. As π is invariant under C, the laws on which d has no transfer have π-measure at least π(free)/2. (These sets are Borel by the proof of Proposition 5.) ∎

## 4. The sign inside a large tile

For a law λ let b_d(λ) be the mass of its ergodic components on which d has no transfer. Here T_H = T_H(x) with x drawn from λ, so T_H is the tile around a typical site.

> **Proposition 5.** For every law λ, lim_{n→∞} sup_{H≥n} 𝔼_λ M_n(T_H) = ½·b_d(λ).

*Proof.* Always M_n ≤ 1/2. First let λ = μ be ergodic.

*Case 1: d has a transfer h on μ.* Let n ≥ 1 and let h_n be an F_n-measurable function with values in F₂. We show for all H ≥ n

𝔼_μ M_n(T_H) ≤ 2μ(h_n ≠ h).  (4.1)

For an offset k in a tile let s(k) be the parity of the number of places i < k with letters 2, 2 at i, i + 1. If a tile starts at site m of x, then

h(S^{m+k}x) = h(S^m x) + s(k)  (4.2)

for all offsets k in it. If an n-cell starts at offset k of an H-tile, then s(k) is its sign, because n-cells consist of whole runs.

Fix x and look at its H-cell. For a type v let s_v be the function s for the word W_n(v). The function h_n is a function h_n(v,k) of type and offset. Let b(v) ∈ F₂ be a value that h_n(v,k) + s_v(k) takes for at least half of the offsets k of v. Consider a copy of v in the H-cell and the value of h at its start. If it is not b(v), then by (4.2) (for the n-cell) h_n ≠ h at at least half of the sites of the copy. If it is b(v), then the sign of the copy is b(v) + h(start of the H-cell), which is the same for all these copies. So, if J(x) is the share of the sites of the H-cell of x with h_n ≠ h, then M_n(T_H(x)) ≤ 2J(x).

The mean of J is μ(h_n ≠ h): for k ∈ ℤ the mean of 1[k is in the H-cell of 0]·g(S^kx)/L_H equals the mean of 1[−k is in the H-cell of 0]·g(x)/L_H, by invariance and because "to be in the same H-cell" is symmetric and moves with S; now sum over k, with g = 1[h_n ≠ h]. This proves (4.1). As the F_n generate the Borel sets up to null sets, we can choose h_n with μ(h_n ≠ h) → 0. So sup_{H≥n} 𝔼_μ M_n(T_H) → 0.

*Case 2: d has no transfer on μ.* Consider (x,e) ↦ (Sx, e + d(x)) on X × F₂ with the product of μ and the fair coin. It is ergodic: let h₀(x) + h₁(x)(−1)^e be bounded and invariant. Then h₀ is invariant, so constant, and h₁(Sx) = (−1)^{d(x)}h₁(x). So |h₁| is constant, and if it is not 0, the sign of h₁ gives a transfer (take real functions). So h₁ = 0. Fix n and v. By Birkhoff's theorem in both directions, for almost every (x,e) the frequency of the sites k at which an n-cell of type v starts and the second coordinate is i is ½μ(an n-cell of type v starts at 0), for i = 0, 1, both for k → ∞ and for k → −∞. Both ends of the H-cell of x recede as H → ∞. So the frequencies inside the H-cell converge to the same number. The second coordinate at the start of an n-cell is its sign plus the second coordinate at the start of the H-cell. Multiply by L_n(v): p_{T_H}(v,+) and p_{T_H}(v,−) both converge to ½μ(T_n = v). Hence M_n(T_H) → 1/2 almost surely, and 𝔼_μ M_n(T_H) → 1/2 as H → ∞, for every n.

*General λ.* For an ergodic ξ put G_n(ξ) = sup_{H≥n} 𝔼_ξ M_n(T_H). This is a Borel function of ξ, and G_n(ξ) → 0 or 1/2 according to the case. So the two sets of ergodic laws are Borel. Integrate over the components: sup_H 𝔼_λ M_n(T_H) is at most the integral of G_n, which tends to ½b_d(λ) by bounded convergence. It is at least the lower limit for H → ∞ of 𝔼_λ M_n(T_H), which is at least ½b_d(λ) by Fatou's lemma. ∎

So if, for one law λ, 𝔼_λ M_n(T_{H(n)}) ≥ c > 0 for infinitely many n and some H(n) ≥ n, then b_d(λ) > 0, and a balanced ergodic law exists by Proposition 4.

*Proof of Theorem 1(b).* Let 𝔟 = 0. By Lemma C, b_d(ν) = 0. Under ν, T_H has the law P_H. Use Proposition 5. ∎

## 5. Entropy inside a large tile

All logarithms in this section have base 2, and x is drawn from ν.

**Frequencies of types.** For an ergodic law ξ and a type v of height n let f_n(v; ξ) be the conditional ξ-probability, given that an n-cell starts at site 0, that it has type v. So f_n(·; ξ) is a probability vector. By invariance, {T_n = v, j_n = i} has the same ξ-mass for all i < L_n(v). With a_n(ξ) = ξ(an n-cell starts at 0),

ξ(T_n = v, j_n = i) = a_n(ξ)f_n(v; ξ), ξ(T_n = v) = a_n(ξ)L_n(v)f_n(v; ξ).  (5.1)

Write a type of height n + 1 as (v,u), where u is its last letter. Then T_{n+1}(x) = (T_n(Δx), u). An (n+1)-cell of x starts at 0 if and only if a run of x and an n-cell of Δx start at 0. So

f_{n+1}(v,1; ξ) + f_{n+1}(v,2; ξ) = f_n(v; D_*ξ).  (5.2)

Define A_n = 𝔼_ν[−log f_n(T_n(x); Ξ)] for n ≥ 0. Here f_n(T_n(x); Ξ) > 0 almost surely, by (5.1).

> **Proposition 6.** For every n ≥ 0
> A_{n+1} − A_n = ε_n, where ε_n = H_ν(x₀ | Ξ, F_n(Δx))
> is the conditional entropy of the letter x₀, given the ergodic component of x and the type and position of site 0 in the n-cell of the row Δx. Moreover 0 ≤ A₀ ≤ 1, and ε_n decreases to 𝔟. So A_n/n → 𝔟.

*Proof. Step 1: one more letter.* Put m = f_{n+1}(v,u; Ξ)/f_n(v; D_*Ξ) with (v,u) = T_{n+1}(x). We claim

𝔼_ν[−log m] = H_ν(x₀ | Ξ, F_n(Δx)).  (5.3)

Fix the component ξ, the type v = T_n(Δx) and the position i = j_n(Δx). Site 0 lies in the run number i of its (n+1)-cell. This run has the letter u if i is even and ū if i is odd. Its length is the letter number i of the word W_n(v). *It does not depend on u.* So by (5.1), for u = 1, 2,

ξ(T_{n+1}(x) = (v,u), j_n(Δx) = i) = (letter number i of W_n(v))·a_{n+1}(ξ)·f_{n+1}(v,u; ξ).

Hence the conditional probability of u, given ξ, v and i, is f_{n+1}(v,u; ξ)/Σ_{u′}f_{n+1}(v,u′; ξ) = m, by (5.2). Given i, x₀ and u determine each other. This proves (5.3). The outer mean on both sides is over x with law ν. The length of the whole cell and the length of the next cell do not enter the conditional probability.

*Step 2: change of row.* Put B_n = 𝔼_ν[−log f_n(T_n(Δx); D_*Ξ)]. By (5.3), A_{n+1} = B_n + ε_n. We claim B_n = A_n. For almost every x the component of Δx is D_*Ξ(x), because under an ergodic ξ the law of Δx is absolutely continuous with respect to the ergodic law D_*ξ. Let φ(x) = −log f_n(T_n(x); Ξ(x)). **[law]** Under ν, Δx has the density y₀/q with respect to ν. So

B_n = 𝔼_ν[φ(x)·x₀/q].

Now φ(Cx) = φ(x). Indeed Cx has the component C_*Ξ, and its type arises from T_n(x) by exchange of the last letter (of the only letter, if n = 0); and C_*ξ gives to the exchanged type the frequency that ξ gives to the type. As ν is invariant under C, and (Cx)₀ = 3 − x₀,

B_n = ½𝔼_ν[φ(x)(x₀ + 3 − x₀)/q] = 𝔼_ν φ = A_n.

(All terms are ≥ 0, so there is no question of convergence. A₀ is the mean of the entropy of the letter law of Ξ, so A₀ ≤ 1, and ε_n ≤ 1. So all A_n are finite.)

*Step 3: the limit.* For an ergodic ξ let H_ξ denote entropy under ξ. Then ε_n = ∫ H_ξ(x₀ | F_n(Δx)) dπ(ξ). The fields F_n(Δx) increase, and together they generate the σ-field of Δx up to ξ-null sets, since the law of Δx has the same null sets as the law D_*ξ. So H_ξ(x₀ | F_n(Δx)) decreases to H_ξ(x₀ | Δx). If D_*ξ is locked, this is 0 by (L2). If D_*ξ is free, that is, if ξ is balanced, then given Δx the letter x₀ is a fair coin by (L1), and it is 1. (Passing from run starts to sites changes the law of Δx by a density that depends on Δx only.) So ε_n decreases to 𝔟, and (A_n − A₀)/n, the mean of ε₀, …, ε_{n−1}, tends to 𝔟. ∎

*Proof of Theorem 1(a).* Fix ξ, and let p(v) = ξ(T_n = v). The entropy of T_n under ξ is at most the mean of −log f_n(T_n; ξ), since the difference Σ_v p(v) log(p(v)/f_n(v; ξ)) is a relative entropy, so it is ≥ 0. Hence

H(T_n | Ξ) ≤ A_n.  (5.4)

Let H ≥ n. Given T_H = t, the position j_H is uniform, also conditionally on Ξ. So it is independent of Ξ given T_H. T_n is a function of (T_H, j_H), and p_t(v) = ν(T_n = v | T_H = t). So

𝔼_{P_H} Ent_n(t) = H(T_n | T_H) = H(T_n | T_H, Ξ) ≤ H(T_n | Ξ) ≤ A_n. ∎  (5.5)

The entropy is taken inside each tile, and then averaged. The entropy of the averaged vector is H(T_n), which has order n in all cases: T_n = v has probability L_n(v)/(2·3ⁿ) ≤ 2(5/9)ⁿ.

*Proof of Theorem 1(c).* In t keep the types with p_t(v) ≥ 2^{−εn}. There are at most 2^{εn}. The other types have together at most the share Ent_n(t)/(εn), because each of their sites contributes at least εn to the mean of −log p_t(v). For each type kept choose its more frequent sign. The share of sites left out is at most Ent_n(t)/(εn) + M_n(t). By (a) and (b) its mean tends to 0, uniformly in H ≥ n. Use Markov's inequality. ∎

*Proof of Theorem 1(d).* For the number of copies with c < 3/2 see Remark 4 after Corollary U; its proof does not use (d). Here is a proof for c < 27/20 that needs only (1.4). Choose a and ε > 0 with 5c/3 < a < 9/4 and 2^ε < 3a/(5c). There are 2·4ⁿ tiles of height 2n, so

P_{2n}(L_{2n}(t) < aⁿ) ≤ 2·4ⁿ·aⁿ/(2·9ⁿ) = (4a/9)ⁿ → 0.

As in (c), p_t(v) ≥ 2^{−εn} for the sampled type v with probability tending to 1. In this case the number of copies of v is

p_t(v)L_{2n}(t)/L_n(v) ≥ ¼(3a/(5·2^ε))ⁿ,

by (1.4). This is more than cⁿ for large n. For the signs: the mean share of the copies of v that have the less frequent sign is 𝔼 M_n(t) → 0. ∎

**Consequences in the other direction.** Since (5.5) holds without any hypothesis, a lower bound for the entropy inside finite tiles says something about ν.

> **Corollary 7.** Let H(n) ≥ n be integers.
> (a) If 𝔼_{P_{H(n)}} Ent_n(t) ≥ cn for infinitely many n, then 𝔟 ≥ c. So for c > 0 a balanced ergodic law exists.
> (b) If 𝔼_{P_{H(n)}} Ent_n(t) ≥ cn for infinitely many n, with one constant c > 27/67, then ν is ergodic, and in ν-almost every sequence both letters have frequency 1/2.

*Proof.* (a) is Theorem 1(a). (b) By (a), 𝔟 ≥ c > 27/67. So ν is ergodic by [FL, Theorem A(b)]. It is invariant under C. Use Birkhoff's theorem. ∎

No such lower bound is proved.

**The two halves of a cell.** Let h ≥ 1. An h-cell that lies below the letter 1 is the (h−1)-cell of one letter 1 or 2 of the next row. An h-cell below the letter 2 consists of two (h−1)-cells, below the two equal letters of a run of length 2. We call them its *halves*. Let J_h(x) ∈ {0,1} be the number of the (h−1)-cell that contains site 0, inside its h-cell. For a tile t of height h > n below the letter 2 let λ_t be the share of the sites of t in the first half, let P_t and Q_t be the distributions of the n-type of a uniform site in the first and in the second half, and Δ_n(t) = ½Σ_v |P_t(v) − Q_t(v)| their total variation distance. Below the letter 1 put Δ_n(t) = 0 and λ_t = 1. I denotes mutual information under ν, in bits.

> **Proposition D.** Let H > n ≥ 1. Then
> 𝔼_{P_H} Ent_n(t) = Σ_{h=n+1}^{H} I(J_h ; T_n | T_h),  (5.6)
> and for every h > n
> (2/ln 2)·𝔼_{P_h}[λ_t(1 − λ_t)Δ_n(t)²] ≤ I(J_h ; T_n | T_h) ≤ 𝔼_{P_h} Δ_n(t).  (5.7)

*Proof.* By (5.5), 𝔼_{P_h} Ent_n(t) = H(T_n | T_h), for every h ≥ n, and it is 0 for h = n. Let h > n. T_h and J_h determine T_{h−1}. Given T_h and J_h, site 0 is uniform in its (h−1)-cell, so the conditional law of T_n is a function of T_{h−1}, namely the one that belongs to T_{h−1} alone. Hence H(T_n | T_h, J_h) = H(T_n | T_{h−1}), and

H(T_n | T_h) − H(T_n | T_{h−1}) = I(J_h ; T_n | T_h).

Sum over h. For (5.7) fix t = T_h below the letter 2, and write λ, P, Q, Δ. The mutual information given t is λD(P‖M) + (1 − λ)D(Q‖M) with M = λP + (1 − λ)Q. The distances of P and Q from M are (1 − λ)Δ and λΔ. Pinsker's inequality gives the lower bound (2/ln 2)(λ(1 − λ)² + (1 − λ)λ²)Δ² = (2/ln 2)λ(1 − λ)Δ². For the upper bound write P = (1 − Δ)R + ΔP′ and Q = (1 − Δ)R + ΔQ′ with probability vectors R, P′, Q′. Draw the type as follows: with probability 1 − Δ, independently of J, from R, and otherwise from P′ or Q′ according to J. The type tells about J at most what it tells together with the outcome of this first choice, and that is at most Δ bits. ∎

So the entropy inside a tile adds up what the n-type of a site tells about the half of the h-cell in which the site lies, over all levels h above n.

> **Corollary D.** (a) If the mean of I(J_h ; T_n | T_h) over n < h ≤ 2n is at least c for infinitely many n, then 𝔟 ≥ c. So a positive lower bound for the mean of 𝔼_{P_h}[λ_t(1 − λ_t)Δ_n(t)²] over n < h ≤ 2n, for infinitely many n, gives a balanced ergodic law.
> (b) If 𝔟 = 0, then for every integer R ≥ 2 the mean of 𝔼_{P_h}[λ_t(1 − λ_t)Δ_n(t)²] over n < h ≤ Rn tends to 0. Hence for every ε with 0 < ε < 1/2 the mean over these heights of P_h(ε ≤ λ_t ≤ 1 − ε and Δ_n(t) ≥ ε) tends to 0: in the mean over these heights, the two halves of a typical cell contain the n-types in almost equal proportions, unless one half has only a small share of the sites of the cell.
> (c) Let S_n be the mean over n < h ≤ 2n of the ν-probability that the n-type of site 0 occurs in both halves of its h-cell (this does not happen below the letter 1). Then 𝔟 ≥ log₂(3/2) − liminf S_n. So liminf S_n < 0.5849 gives a balanced ergodic law, and liminf S_n < 0.1819 gives that ν is ergodic.

*Proof.* (a) and (b): by (5.6), (5.7) and Theorem 1(a) the sum of I(J_h ; T_n | T_h) over n < h ≤ Rn is at most A_n, and A_n/n → 𝔟. On the event in (b), λ_t(1 − λ_t)Δ_n(t)² ≥ ε³(1 − ε). (c) Given T_h and an n-type that occurs in only one half, J_h is known. So H(J_h | T_h, T_n) is at most the probability in question, and by (5.6)

𝔼_{P_{2n}} Ent_n(t) ≥ Σ_{h=n+1}^{2n} H(J_h | T_h) − nS_n.

The pair (T_h, j_h) is uniform on 2·3^h values and j_h is uniform given T_h. So H(T_h) = log(2·3^h) − 𝔼 log L_h(T_h). The pair (T_h, J_h) gives the length of the h-cell and of the (h−1)-cell, and the share of the (h−1)-cell in the h-cell is the conditional probability of J_h. So H(J_h | T_h) = 𝔼 log L_h(T_h) − 𝔼 log L_{h−1}(T_{h−1}), and the sum is

𝔼 log L_{2n} − 𝔼 log L_n = n·log 3 − (H(T_{2n}) − H(T_n)).

H(T_h)/h converges to d/ln 2, where d ≤ ln 2 is the constant of Section 6: by (1.5) T_h = (2;x) has the probability ω[x₁…x_{h−1}]/3, and T_h = (1;1^k2x′) has 3^{−k−1} times the probability of T_{h−k−1} = (2;x′), as in Claim 3. Since k is bounded in probability, −(1/h) log of the probability of T_h converges to d/ln 2 in probability. The types with probability below 4^{−h} contribute at most 2^{h+1}·2h·4^{−h} to H(T_h), so these functions are uniformly integrable, and their means converge. So the sum is n·(log 3 − d/ln 2) + o(n) ≥ n·log(3/2) − o(n). By Theorem 1(a), 𝔟 ≥ log(3/2) − S_n − o(1). Now log₂(3/2) = 0.58496…. If liminf S_n < 0.1819, then 𝔟 > 0.58496 − 0.1819 > 27/67, and ν is ergodic by the proof of Corollary 7(b). ∎

The exception in (b) is not the rule. A cell lies below the letter 2 with probability 2/3, and H(J_h | T_h) is the mean of h₂(λ_t), h₂ the binary entropy. So by the proof of (c) the mean of h₂(λ_t) over the cells below the letter 2 and over n < h ≤ Rn is at least (3/2)log₂(3/2) − o(1), and (3/2)log₂(3/2) > 0.877.

No lower bound of the kind asked for in Corollary D is proved for infinitely many n. For n ≤ 6 and h ≤ 2n exact enumeration gives S_n ≤ 0.0034, and each term of (5.6) is at least 0.57. These are small cases and prove nothing about large n.

**The first height with a second copy.** For x ∈ X let ρ_n(x) be the least h > n such that the h-cell of site 0 contains at least two n-cells of the type T_n(x), and ρ_n(x) = ∞ if there is no such h. For r ≥ 1 put

U(n,r) = ν(ρ_n > n + r).

This is the probability that the n-type of site 0 occurs only once in the cell of height n + r of site 0. The h-cells of site 0 grow with h, so a second copy, once it is there, stays, and U(n,r) does not increase in r. Let L_h = L_h(T_h) be the length of the h-cell of site 0. It does not decrease in h. Put

α = log 3 − d/ln 2,

with the constant d ≤ ln 2 of Section 6. So α ≥ log₂(3/2) = 0.58496….

> **Theorem U.** (a) For H > n ≥ 1 and k = min{ρ_n − 1, H},
> 𝔼_{P_H} Ent_n(t) ≥ 𝔼_ν log(L_k/L_n).
> (b) Let B > 0, and let R(n) ≥ 1 be integers with R(n) ≤ Bn. Put K = min{ρ_n − 1, n + R(n)} − n. Then
> 𝔼_ν log(L_{n+K}/L_n) = α·Σ_{r=1}^{R(n)} U(n,r) + o(n),
> and therefore 𝔟 ≥ α·limsup_{n→∞} (1/n)Σ_{r=1}^{R(n)} U(n,r).

> **Corollary U.** (a) 𝔟 ≥ α·limsup_n (1/n)Σ_{r=1}^{n} U(n,r) ≥ α·limsup_n U(n,n). So if there is a c₀ > 0 such that for infinitely many n the n-type of site 0 occurs only once in its cell of height 2n with probability at least c₀, then a balanced ergodic law exists. If limsup_n U(n,n) ≥ 0.689, then ν is ergodic. (By Corollary R(d) any positive number can stand in place of 0.689.)
> (b) If 𝔟 = 0, for instance because no balanced ergodic law exists, then U(n,⌈θn⌉) → 0 for every θ > 0. In other words, (ρ_n − n)/n → 0 in probability under ν.

*Proof of Theorem U(a).* Let n < h ≤ H. We show

I(J_h ; T_n | T_h) ≥ 𝔼_ν[1[h < ρ_n]·log(L_h/L_{h−1})].  (5.8)

Fix t = T_h. If t lies below the letter 1, the h-cell and the (h−1)-cell of the site are the same, and both sides are 0 for this t. Let t lie below the letter 2. The information given t is Σ_v p_t(v)D_v, where p_t(v) is the share of the n-type v in t, and D_v ≥ 0 is the relative entropy of the law of J_h given t and T_n = v with respect to the law of J_h given t. If v occurs in one half only, J_h is known given v, and D_v = log(1/λ), where λ is the share of this half in t. For a site in an n-cell of type v this half is its (h−1)-cell, so 1/λ = L_h/L_{h−1}. Drop the types v that occur in both halves. So the information given t is at least the mean of log(L_h/L_{h−1}) over the uniform site of t, restricted to the sites whose n-type occurs in one half only. If h < ρ_n, the n-type of the site occurs only once in t, hence in one half only. The logarithm is ≥ 0. This proves (5.8).

Sum (5.8) over n < h ≤ H. On the right, for each x, the heights h = n + 1, …, k remain, and the logarithms add up to log(L_k/L_n). On the left use (5.6). ∎

*Proof of Theorem U(b).* *Growth of one cell.* By (1.5) T_h has the probability L_h/(2·3^h). By the proof of Corollary D(c), −(1/h) log of this probability converges to d/ln 2 in probability. So

(1/h) log L_h → α in probability under ν, as h → ∞.  (5.9)

*Uniformity.* We claim that

m_n := (1/n)·max_{0≤r≤Bn} |log(L_{n+r}/L_n) − αr| → 0 in probability under ν.  (5.10)

Let M ≥ 1 be an integer and g = ⌈n/M⌉. Consider the heights h_i = n + ig for 0 ≤ i ≤ I, where I is the least integer ≥ BM. Their number does not depend on n, they are at least n, they are at most (1 + (BM + 1)(1/M + 1/n))n, and h_I ≥ n + Bn. By (5.9), for every ε > 0, with probability tending to 1 we have |log L_{h_i} − αh_i| ≤ εn for all i at once. Let h_{i−1} ≤ h ≤ h_i. As log L_h does not decrease in h,

log L_h − αh ≤ log L_{h_i} − αh_i + αg ≤ εn + αg, and log L_h − αh ≥ log L_{h_{i−1}} − αh_{i−1} − αg ≥ −εn − αg.

Take this for h = n + r and for h = n. So m_n ≤ 2ε + 2αg/n ≤ 2ε + 2α(1/M + 1/n) with probability tending to 1. As ε > 0 and M are free, (5.10) follows.

*Integrability.* By (1.4) and L_n ≥ 1, 0 ≤ log(L_{n+r}/L_n) ≤ 2 + (1 + B)n·log(5/3) for 0 ≤ r ≤ Bn. So m_n is at most a constant that depends only on B, and (5.10) gives 𝔼_ν m_n → 0.

*The random height.* 0 ≤ K ≤ R(n) ≤ Bn. For every x, |log(L_{n+K}/L_n) − αK| ≤ n·m_n. No independence of K and the lengths is needed. So 𝔼_ν log(L_{n+K}/L_n) = α𝔼_ν K + o(n). For 1 ≤ r ≤ R(n), K ≥ r holds if and only if ρ_n > n + r. So 𝔼_ν K = Σ_{r=1}^{R(n)} U(n,r).

*The bound for 𝔟.* Use (a) with H = n + R(n), so that k = n + K. By Theorem 1(a), A_n ≥ α·Σ_{r=1}^{R(n)} U(n,r) − o(n). Divide by n, and use A_n/n → 𝔟. ∎

*Proof of Corollary U.* (a) Take R(n) = n. As U(n,r) does not increase in r, the mean over r ≤ n is at least U(n,n). If limsup U(n,n) ≥ 0.689, then 𝔟 ≥ 0.689·0.58496 > 27/67, and ν is ergodic by the proof of Corollary 7(b). (b) Take R(n) = ⌈θn⌉. The sum is at least θn·U(n,⌈θn⌉). So 0 = 𝔟 ≥ αθ·limsup U(n,⌈θn⌉). And ρ_n > n always, while ν(ρ_n > n + ⌈θn⌉) = U(n,⌈θn⌉). ∎

*Remarks.* 1. For a single height the bound 𝔟 ≥ αθ·limsup U(n,⌈θn⌉) needs only Theorem 1(a) and (5.10), not Proposition D. The entropy is the ν-mean of −log p_t(T_n) for t = T_H, and p_t(T_n) = L_n/L_H if the n-type of the site occurs only once in t. Proposition D gives the bound with the mean over all heights.

2. Corollary D(c) and Theorem U do not contain each other. If the type occurs twice in the h-cell, but in one half only, this counts against Theorem U at the height h and at all greater heights, and not against Corollary D(c) at the height h. On the other hand, Corollary D(c) subtracts a full bit whenever the type is in both halves, while (5.8) loses only the growth log(L_h/L_{h−1}).

3. No lower bound for U(n,n) for infinitely many n is proved. For small n exact enumeration gives values close to 1: U(n,n) = 1 for n ≤ 4, and 0.9890, 0.9797, 0.9755, 0.9690, 0.9658, 0.9693, 0.9748 for n = 5, …, 11 (rounded; the exact values are in `expected/unique.expected`). This proves nothing about large n.

4. *The number of copies.* Let N = N(n,r) be the number of n-cells of the type T_n(x) in the (n+r)-cell of site 0, and let θ > 0, r = ⌈θn⌉. The type has the share N·L_n/L_{n+r} in this cell. So for t with law P_{n+r}

𝔼 Ent_n(t) = 𝔼_ν log(L_{n+r}/L_n) − 𝔼_ν log N.

By Theorem 1(a) and (5.10), 𝔟 ≥ αθ − liminf_n (1/n)𝔼_ν log N(n,⌈θn⌉). So a balanced ergodic law exists if for some c > 0 and infinitely many n, 𝔼_ν log N(n,n) ≤ (α − c)n. If 𝔟 = 0, then (1/n) log N(n,⌈θn⌉) → αθ in probability. Indeed the difference log(L_{n+r}/L_n) − log N is ≥ 0, its mean is at most A_n = o(n), and (5.10) gives the first term. For θ = 1 this is the number of copies in Theorem 1(d), since 2^α ≥ 3/2.

**The next copy to the right.** The n-cells of x ∈ X form a two-sided sequence. Number them from left to right, so that the n-cell of site 0 has the number 0. For j ≥ 1 let τ_{n,j}(x) be the number of the j-th cell to the right of the cell 0 that has the type T_n(x), and τ_n = τ_{n,1}. (Put ∞ if there is no such cell. By (5.11) this has ν-probability 0.) So τ_n = 1 if the next n-cell has the same type.

> **Theorem R.** (a) For all n, j ≥ 1, 𝔼_ν log τ_{n,j} ≤ A_n + log j. Hence
> 𝔟 ≥ limsup_{n→∞} (1/n)𝔼_ν log τ_n,
> and if 𝔟 = 0, then (1/n) log τ_{n,j} → 0 in probability under ν, for every fixed j.
> (b) Suppose that for some γ > 0 and c₀ > 0, ν(τ_n > e^{γn}) ≥ c₀ for infinitely many n. Then 𝔟 ≥ c₀γ/ln 2. So a balanced ergodic law exists.
> (c) Let B > 0 and let R(n) ≥ 1 be integers with R(n) ≤ Bn. Then 𝔼_ν log τ_n ≥ α·Σ_{r=1}^{R(n)} U(n,r) − o(n). For all θ, ε > 0, ν(τ_n ≥ 2^{(αθ−ε)n}) ≥ U(n,⌈θn⌉) − o(1). So if U(n,n), or U(n,⌈θn⌉) for some θ > 0, is bounded below along a sequence of n, the condition in (b) holds.

By (a) and (c) the bound for 𝔟 in Theorem U(b) follows from Theorem R as well. The condition in (b) speaks of one direction only and needs no large tile. It is not proved.

*Proof of (a).* *Mean return (Kac's lemma [Kac]).* Fix an ergodic law ξ and n. Let Y be the set of all x at whose site 0 an n-cell starts, so ξ(Y) = a_n(ξ) > 0. Let ψ: Y → Y move the origin to the start of the next n-cell. This is the first return map of S to Y. So it is invertible, preserves ξ(·|Y) and is ergodic. Let v be a type with f = f_n(v; ξ) > 0 and A = {x ∈ Y : T_n(x) = v}. So ξ(A|Y) = f, and on A τ_n is the first return time of ψ to A. Almost every y ∈ Y visits A in the past and in the future. For i ≥ 0 the set ψ^i{x ∈ A : τ_n(x) > i} consists of the y whose last visit to A, up to the present, was i steps ago. So these sets are disjoint and cover Y up to a null set, and Σ_{i≥0} ξ(A ∩ {τ_n > i} | Y) = 1. Divide by f: the mean of τ_n under ξ(·|A) is 1/f. The return map x ↦ ψ^{τ_n(x)}x of A preserves ξ(·|A), and τ_{n,j} is the sum of τ_n over the first j points of an orbit of it. So the mean of τ_{n,j} under ξ(·|A) is j/f.

**[law]** *From the starts of cells to sites.* Now let x be drawn from ν. Given Ξ = ξ, x has the law ξ. By invariance {T_n = v, j_n = i} is the image of A under Sⁱ, for each i < L_n(v), and τ_{n,j} is the same for all sites of one n-cell. So given Ξ = ξ, T_n = v and j_n = i, τ_{n,j} has the same law as under ξ(·|A), whatever i is. Hence

𝔼_ν[τ_{n,j} | Ξ, T_n] = j/f_n(T_n; Ξ).  (5.11)

The lengths of the cells weight the types in the outer mean only, and there the weight is that of ν, the same as in the definition of A_n. No other law and no density enters.

*Conclusion.* The logarithm is concave. So by Jensen's inequality, given Ξ and T_n, 𝔼_ν log τ_{n,j} ≤ 𝔼_ν log(j/f_n(T_n; Ξ)) = log j + A_n. By Proposition 6, A_n/n → 𝔟. If 𝔟 = 0, then for ε > 0 Markov's inequality gives ν(log τ_{n,j} > εn) ≤ (A_n + log j)/(εn) → 0, as log τ_{n,j} ≥ 0. ∎

*Proof of (b).* As log τ_n ≥ 0, 𝔼_ν log τ_n ≥ c₀·γn/ln 2 for infinitely many n. Use (a). ∎

*Proof of (c).* Let N⁺_h be the number of n-cells in the h-cell of site 0 that lie to the right of the n-cell of site 0. We claim: for every ε > 0, with ν-probability tending to 1,

log(1 + N⁺_{n+r}) ≥ αr − εn for all r with 0 ≤ r ≤ Bn.  (5.12)

*One height.* Let h = h(n) ≥ n with h/n bounded. Let 0 < η < 1/3 and λ = 2^{(α+ε)n}. By (5.9), ν(L_n > λ) → 0. This is the mean of the share of the sites of T_h that lie in n-cells longer than λ. So with probability tending to 1 this share is at most η. Given T_h, site 0 is uniform in its h-cell. So the probability that fewer than 3ηL_h sites of the h-cell lie to the right of site 0 is at most 3η + 1/L_h, and L_h → ∞ in probability. Hence, except for an event of probability at most 3η + o(1), at least 2ηL_h sites to the right of site 0 lie in n-cells of length at most λ of the h-cell. These are the n-cell of site 0 or among the N⁺_h cells to its right. So (1 + N⁺_h)λ ≥ 2ηL_h. By (5.9), L_h ≥ 2^{αh−εn} with probability tending to 1. So log(1 + N⁺_h) ≥ α(h − n) − 2εn + log(2η) ≥ α(h − n) − 3εn for large n, except for an event of probability at most 3η + o(1). As η is free, this holds with probability tending to 1. *This settles the right end of the cell:* the site is close to it, on the scale of the cell, with small probability only.

*All heights.* Use the grid h_0, …, h_I with the step g from the proof of (5.10). With probability tending to 1 the last inequality holds for all h_i at once. N⁺_h does not decrease in h. So for h_{i−1} ≤ h ≤ h_i, log(1 + N⁺_h) ≥ α(h_{i−1} − n) − 3εn ≥ α(h − n) − αg − 3εn, and g ≤ n/M + 1. As M and ε are free, (5.12) follows.

*Conclusion.* Let ρ_n > n + r. Then no other n-cell in the (n+r)-cell of site 0 has the type T_n(x), so τ_n ≥ 1 + N⁺_{n+r}. With r = ⌈θn⌉ and (5.12) for B = θ + 1 this gives the second statement. For the first one let K = min{ρ_n − 1, n + R(n)} − n as in Theorem U(b). Then ρ_n > n + K, so τ_n ≥ 1 + N⁺_{n+K}, and by (5.12) log τ_n ≥ αK − εn with probability tending to 1. Always log τ_n ≥ 0 and αK ≤ αBn. So 𝔼_ν log τ_n ≥ α𝔼_ν K − εn − o(n), and 𝔼_ν K = ΣU(n,r), as in the proof of Theorem U(b). ∎

*Remark.* All this holds for the next copy to the left too, with the same proof.

*Relation to earlier work.* Parts (a) and (b) are not essentially new. By [DL, Theorem 7.1 and Corollary 7.4(b)] the frequency of the type of a random site in its ergodic component decays at a constant exponential rate, almost surely, and this rate is 𝔟 (see Corollary R). Theorem R(a) is this fact, in the mean form of Proposition 6, together with Kac's lemma and Jensen's inequality.

> **Corollary R.** (a) −(1/n) log f_n(T_n; Ξ) → 𝔟 ν-almost surely.
> (b) For every j ≥ 1, limsup_{n→∞} (1/n) log τ_{n,j} ≤ 𝔟 ν-almost surely.
> (c) If for some γ > 0 and c₀ > 0, ν(τ_n > e^{γn}) ≥ c₀ for infinitely many n, then 𝔟 ≥ γ/ln 2, whatever c₀ is.
> (d) If for some θ > 0 the numbers U(n,⌈θn⌉) do not tend to 0, then 𝔟 ≥ αθ. In particular, if U(n,⌈θn⌉) does not tend to 0 for one θ ≥ 0.689, for instance if U(n,n) does not tend to 0, then ν is ergodic, and in ν-almost every sequence both letters have frequency 1/2.

*Proof.* (a) Let Ξ_i be the ergodic component of Δⁱx and e(ξ) the mean letter of ξ. By (5.1), −log f_n(T_n; Ξ) = −log Ξ(T_n, j_n) + log a_n(Ξ), where Ξ(T_n, j_n) is the Ξ-mass of the points with the type and position of x. A run start of x has the ξ-mass 1/e(D_*ξ), so a_n(Ξ) = Π_{i=1}^n 1/e(Ξ_i). By [DL, Theorem 7.1], −(1/n) ln Ξ(T_n, j_n) → ln 3 − h_back almost surely. For i ≥ 1, Ξ_i is one fixed function of the independent labels Z_i, Z_{i+1}, … [DL, Section 7]. So by Birkhoff's theorem for the shift of the labels (1/n)Σ_{i≤n} ln e(Ξ_i) → 𝔼 ln e(Ξ₁) almost surely. By definition h_back = 𝔼Φ(Ξ₁), where Φ(ξ) = ln 3 − ln e(ξ) if ξ is not balanced, and Φ(ξ) = 0 if it is; in the second case ln 3 − ln e(ξ) = ln 2. **[law]** By (C1) Ξ₁ has the density e(θ)/q with respect to π, and e(θ) = q for balanced θ. So Ξ₁ is balanced with probability 𝔟, and h_back = ln 3 − 𝔼 ln e(Ξ₁) − 𝔟 ln 2. Hence −(1/n) ln f_n(T_n; Ξ) → 𝔟 ln 2.

(b) By (5.11) and Markov's inequality, given Ξ and T_n, ν(τ_{n,j} > n²j/f_n(T_n; Ξ)) ≤ n^{−2}. By the Borel–Cantelli lemma log τ_{n,j} ≤ −log f_n(T_n; Ξ) + 2 log n + log j for all large n, almost surely. Use (a).

(c) With probability at least c₀ the event happens for infinitely many n. So limsup (1/n) log τ_n ≥ γ/ln 2 with positive probability. Use (b). (d) Let U(n,⌈θn⌉) ≥ c₀ > 0 for infinitely many n, and 0 < ε < αθ. By Theorem R(c), ν(τ_n ≥ 2^{(αθ−ε)n}) ≥ c₀/2 for infinitely many n. As in (c), 𝔟 ≥ αθ − ε. For θ ≥ 0.689, 𝔟 ≥ αθ ≥ 0.689·0.58496 > 27/67. By the proof of Corollary 7(b) ν is ergodic. ∎

So U(n,⌈θn⌉) → 0 for every θ > 𝔟/α, without any hypothesis. As U(n,r) ≤ 1, this gives limsup (1/n)Σ_{r≤R(n)}U(n,r) ≤ 𝔟/α again. The threshold 0.689 in Corollary U(a) can be replaced by any positive number.

*Is the bound sharp?* For late returns it is: for fixed n, 𝔼_ν log τ_{n,j} − log j → A_n as j → ∞. Indeed, given Ξ and T_n, the ergodic theorem for the return map of A gives τ_{n,j}/j → 1/f_n in the mean; all these numbers are ≥ 1, where log is Lipschitz, so the conditional means of log(τ_{n,j}/j) converge to −log f_n; they lie between 0 and −log f_n, and 𝔼_ν[−log f_n] = A_n is finite. For the first return we do not know whether (1/n)𝔼_ν log τ_n → 𝔟 if 𝔟 > 0. By Corollary R this holds if and only if (1/n) log τ_n → 𝔟 in probability. It fails if, with probability bounded below, the copies of a type come in clusters, so that log τ_n ≤ (𝔟 − c)n for some c > 0 and infinitely many n. Ergodicity and Kac's lemma do not exclude this. Example: let φ₀, φ₁, … be independent random elements of F₂^ℕ with independent coordinates, the k-th one equal to 1 with probability p_k > 0, Σp_k ≤ ε < 1/2, and x_{i+1} = x_i + φ_i with x₀ uniform and independent of them. This stationary system is ergodic, and the first n coordinates of x₀ have 2ⁿ equally likely values. So the bound of Theorem R(a) is n. But τ_n = 1 with probability at least 1 − ε, and by Jensen's inequality 𝔼 log τ_n ≤ εn + 1. The system does not come from words.

## 6. Near returns: proof of Theorem 2

**The constant δ.** For letters x₁, …, x_r put ω[x₁…x_r] = L_{r+1}(2; x₁, …, x_r, ·)/(2·3^r); the last letter does not matter. By (1.2) these are the cylinder masses of a probability ω on {1,2}^ℕ. This is the length measure of [DZ, Theorem 16(b), (10.9)]. By [DZ, Theorem 22(b)] there is a constant d such that −(1/r) ln ω[x₁…x_r] → d for ω-almost every x. Put δ = ln 2 − d. Then δ ≥ 0 [DZ, Theorem 22(c)], and

δ < 3.48·10⁻¹⁰ [DZ, Theorem 23].  (6.1)

(6.1) is computer-assisted: its input is the exhaustive search of [DB]. Whether δ = 0 is open. The existence of d and δ ≥ 0 need no computer. ([DZ] works with pairs of reflected strings; the two strings of a pair have the same mass, so this changes −(1/r) ln ω by O(1/r).)

**The law of a site, seen from its n-cell.** Let t be a tile of height 2n with law P_{2n} and a uniform site in it. Let T′ be the type of height n formed by the ancestor letter and the first n first letters, U = W_n(T′) = U₀…U_{ℓ−1} the row n of t, and s the other n first letters. The row 2n is a concatenation of ℓ cells of height n. By the crossing rule the cell number i has the type (U_i; x_i) with

x_i = g_n(U₀…U_{i−1})s.  (6.2)

*Claim 1.* Let i be the number of the cell that contains the site, and x = x_i. The triple (T′, i, x) takes each possible value with probability

L_n(U_i; x)/(2·9ⁿ).  (6.3)

So (T′,i) has the probability U_i/3^{n+1}, which is the law R_n of Theorem 2(b). Given (T′,i), x has the probability L_n(U_i; x)/(2U_i·3^{n−1}).

*Proof.* P_{2n}(t)·L_n(U_i; x_i)/L_{2n}(t) = L_n(U_i; x_i)/(2·9ⁿ), and for fixed (T′,i) the map s ↦ x_i is a bijection. The rest is (1.3). ∎

*Claim 2.* For i < j the cells i and j have the same type if and only if U_i = U_j and g_n(U_i…U_{j−1})x_i = x_i. In this case j − i is even. This follows from (6.2); the first entry of a column changes if j − i is odd.

*Claim 3.* For every η > 0, with probability tending to 1, L_n(v) ≤ Λ := 2(3/2)ⁿe^{(δ+η)n} for the type v = (U_i; x) of the cell of the site.

*Proof.* Condition on (T′,i). Let U_i = 2. By Claim 1, (x₁, …, x_{n−1}) has the law ω. By the definition of d, with probability tending to 1

L_n(2; x) = 2·3^{n−1}ω[x₁…x_{n−1}] ≤ 2·3^{n−1}e^{−(d−η)(n−1)} = 2(3/2)^{n−1}e^{(δ+η)(n−1)} ≤ Λ.

Let U_i = 1. Suppose that x = 1^k2x′ with k ≤ n − 2. As I₁(1) = 1 and I₂(1) = 2, the first k rows below the letter 1 are the single letter 1, and the next one is the single letter 2. Hence L_n(1; x) = L_{n−k−1}(2; x′). By (1.3) the probability of this k is 4·3^{n−k−2}/(2·3^{n−1}) = 2·3^{−k−1}, and given k the string x′ has the law of Claim 1 for the letter 2 and height n − k − 1. For each fixed k the first case gives the bound with probability tending to 1, and k is bounded in probability. ∎

*Proof of Theorem 2.* Let 𝔟 = 0, γ > 0 and η > 0. Choose θ with 0 < θ < 1 and θ·ln(5/3) < γ. Let n be so large that r := ⌈θn⌉ ≤ n. Put G = ⌊e^{γn}⌋.

*Step 1: a copy in a short cell.* By Corollary U(b), with probability 1 − ν(ρ_n > n + r) → 1 the cell of height n + r of the site contains at least two n-cells of the type of the site's n-cell. *This is the only use of the hypothesis.* As n + r ≤ 2n, this cell is a part of t and consists of consecutive n-cells of t. Their number is the length of a cell of height r. By (1.4) it is at most 4(5/3)^{θn+1}, and this is ≤ G for all large n.

*Step 2: a copy to the right.* Given the (n+r)-cell of the site as a word and the type v of the site's n-cell, the site is uniform in the union of the n-cells of type v in this (n+r)-cell. These n-cells have equal lengths, so each of them is equally likely to contain the site. If there are N ≥ 2 of them, all except the last one have a copy to the right in the same (n+r)-cell, and (N − 1)/N ≥ 1/2. Let i be the number of the site's n-cell in t and x = x_i. By Claim 2, with probability at least 1/2 − o(1) there is a j with

i < j ≤ i + G, j < ℓ, U_j = U_i and x ∈ Fix(U_i…U_{j−1}),

where Fix(V) = {s : g_n(V)s = s}. By Claim 3 this and L_n(U_i; x) ≤ Λ hold together with probability at least 1/2 − o(1).

*Step 3: fair letters.* By Claim 1 and the union bound over j,

1/2 − o(1) ≤ 𝔼_{(T′,i)} Σ_j Σ_{x ∈ Fix(U_i…U_{j−1}), L_n(U_i;x) ≤ Λ} L_n(U_i; x)/(2U_i·3^{n−1}) ≤ 3e^{(δ+η)n}·𝔼_{(T′,i)} Σ_j fix_n(U_i…U_{j−1}),  (6.4)

where j runs over i < j ≤ i + G, j < ℓ, U_j = U_i. The last step holds because 2ⁿΛ/(2·3^{n−1}) = 3e^{(δ+η)n}. **[law]** This is the change from the length-weighted law of x to fair letters. It is made once. It costs only the typical length, not the largest one, because of Claim 3.

(b) Given γ > 0 and η′ > δ, choose η with δ + η < η′. Then (6.4) gives the claim with η′ for all large n.

(a) Let γ > 0 and κ > δ. We may make γ smaller, so let δ + γ < κ. Choose η > 0 with δ + γ + 2η < κ. The sum in (6.4) has at most G terms, so one of its words has fix_n(V) ≥ (1/2 − o(1))e^{−(δ+η)n}/(3G) ≥ e^{−(δ+γ+2η)n} ≥ e^{−κn} for large n, and |V| ≤ G ≤ e^{γn}. V is a factor of a row, so it is smooth, and |V| is even since fix_n(V) > 0. ∎

Step 2 gives a copy to the right, as in Theorem 2(b), without a second law: the site is not moved, and only the last copy in its cell is given up.

## 7. Powers of 2 along the expansions

V is a word of even length, s₁, s₂, … are letters, and W_j, L_j are as in (1.1). Put v_m = v₂(L_m). In the probabilistic statements s₁, s₂, … are independent fair letters and V is fixed. Then (s₁, …, s_{m−1}) determines L₀, …, L_m.

**Lemma 8.** Let m ≥ 1, let L_m be even, and let s, s′ differ only in the entry number m. Then L_m(s) = L_m(s′) and

L_{m+2}(s) + L_{m+2}(s′) = 9L_m/2.  (7.1)

So with k = v_m ≥ 1 the two numbers v_{m+2}(s), v_{m+2}(s′) are equal and ≤ k − 2, or one of them is k − 1 and the other is ≥ k. For fair letters

Pr(v_{m+2} ≤ v_m − 1 | s₁, …, s_{m−1}) ≥ 1/2 whenever v_m ≥ 1.  (7.2)

*Proof.* W_m(s′) = C W_m(s). The words W_{m+1}(s) = I_c(W_m(s)) and W_{m+1}(s′) = I_c(C W_m(s)), c = s_{m+1}, have the same number L_m of runs; the runs number i have the same letter, and their lengths add up to 3. So χ(W_{m+1}(s)) + χ(W_{m+1}(s′)) is 3 times the sum of an alternating sequence of L_m letters 1, 2, that is 3·(3/2)L_m, as L_m is even. This is (7.1). The right side of (7.1) has the exponent k − 1. If two integers have the same exponent e, their sum has an exponent ≥ e + 1; if not, the sum has the smaller exponent. This gives the second statement. For (7.2) fix s₁, …, s_{m−1} and s_{m+1}: for at least one of the two values of s_m, v_{m+2} ≤ k − 1. ∎

For v_m = 1 this says: if L_m ≡ 2 mod 4, then exactly one of the two values of s_m makes L_{m+2} odd.

*Proof of Theorem 3.* Call the event in question 𝒜, and call a level m *low* if v_m ≤ a. On 𝒜 at least ϱn − 1 of the levels 1, …, n − 1 are low. Let τ₁ be the first low level ≥ 1, and τ_{i+1} the first low level ≥ τ_i + 2a. Whether τ_i = T is determined by s₁, …, s_{T−1}.

*One trial.* Let τ_i = T. By (7.2), used at the levels T, T + 2, …, as long as the length is even, the exponent falls by at least 1 in each step with conditional probability at least 1/2. It starts with at most a. So with conditional probability at least 2^{−a}, given s₁, …, s_{T−1}, one of the lengths L_T, L_{T+2}, …, L_{T+2a} is odd. This event is determined by s₁, …, s_{T+2a−1}, hence by s₁, …, s_{τ_{i+1}−1}.

*Count.* The low levels from τ_i on and before τ_{i+1} lie among 2a levels. So on 𝒜 at least (ϱn − 1)/(2a) of the τ_i are ≤ n − 1. All of these except the last one satisfy τ_i + 2a ≤ n − 1. Let k be the least integer ≥ (ϱn − 1)/(2a) − 1. Then k ≥ ϱn/(2a) − 2. If k ≤ 0, the bound of the theorem is at least 1. If k ≥ 1, then on 𝒜 the first k trials start, end at a level ≤ n − 1 and find no odd length. Multiply the conditional probabilities: Pr(𝒜) ≤ (1 − 2^{−a})^k. ∎

> **Corollary 9.** (a) Suppose 𝔟 = 0. For every γ > 0 and all large n there is a smooth word V of even length at most e^{γn} such that with probability at least e^{−3.6·10⁻¹⁰n}, for fair letters, L₀, …, L_{n−1} are all even, 2²⁵ divides L_m for more than half of the levels m < n, and 2⁹ divides L_m for all levels m < n except for a share 1.5·10⁻⁶.
>
> (b) The sufficient estimate (2.1) implies 𝔟 > 0.
>
> (c) In (2.1) the maximum over V can be replaced by a mean: let 𝒟_n(V) be the event in (2.1). If for some γ > 0 and infinitely many n
> 𝔼_{(T′,i)} Σ_{j : i<j≤i+e^{γn}, j<ℓ, U_j=U_i} Pr(𝒟_n(U_i…U_{j−1})) ≤ e^{−3.6·10⁻¹⁰n},
> with (T′,i) as in Theorem 2(b), then 𝔟 > 0.

All three use (6.1), so they are computer-assisted.

*Proof.* For given a and ϱ the bound of Theorem 3 is at most 4·e^{−rn} with r = ϱ·2^{−a}/(2a), as 1 − z ≤ e^{−z} and (1 − 2^{−a})^{−2} ≤ 4.

(a) Take κ = 3.5·10⁻¹⁰ > δ in Theorem 2(a). For a = 24, ϱ = 1/2 we get r > 6.2·10⁻¹⁰. For a = 8, ϱ = 1.5·10⁻⁶ we get r > 3.66·10⁻¹⁰. So the two exceptional events have probability at most 4e^{−6.2·10⁻¹⁰n} + 4e^{−3.66·10⁻¹⁰n}. Subtract this from e^{−3.5·10⁻¹⁰n}.

(b) Suppose 𝔟 = 0, and let γ be as in (2.1). For a = 10, ϱ = 10⁻⁵ we get r > 4.8·10⁻¹⁰. So the word V of Theorem 2(a) for this γ and κ = 3.5·10⁻¹⁰ has Pr(𝒟_n(V)) ≥ e^{−3.5·10⁻¹⁰n} − 4e^{−4.8·10⁻¹⁰n} > e^{−3.6·10⁻¹⁰n} for all large n. This contradicts (2.1). By Section 1 a balanced ergodic law gives the frequencies 1/2.

(c) Suppose 𝔟 = 0. The sum in (c) does not grow if γ is made smaller, so let γ ≤ 10⁻¹⁰. By Theorem 2(b) with η = 3.5·10⁻¹⁰ the sum with fix_n in place of Pr(𝒟_n) is at least e^{−3.5·10⁻¹⁰n}. The difference is at most e^{10⁻¹⁰n}·4e^{−4.8·10⁻¹⁰n} = 4e^{−3.8·10⁻¹⁰n}. So the sum in (c) is larger than e^{−3.6·10⁻¹⁰n} for all large n. ∎

A power smaller than 2¹¹, or fewer levels, would make the event larger and the estimate (2.1) harder to prove. If δ = 0 were known, then any fixed power of 2, any fixed share < 1 of the levels and any fixed positive rate would do in (2.1).

**The order of the sufficient conditions.** (2.1) and the condition in Corollary 9(c) each imply the condition in Theorem R(b). For suppose that the latter fails for all γ > 0 and c₀ > 0. Then (1/n) log τ_n → 0 in probability under ν. Let γ > 0. By (5.12) with r = n, the 2n-cell t of the site contains at least 2^{αn/2} n-cells to the right of the site's n-cell, with probability tending to 1. As τ_n ≤ min{e^{γn}, 2^{αn/2}} with probability tending to 1, j = i + τ_n satisfies i < j ≤ i + ⌊e^{γn}⌋ and j < ℓ with probability tending to 1. So the cells i and j of t have the same type. This replaces Steps 1 and 2 in the proof of Theorem 2, with 1 − o(1) in place of 1/2 − o(1), and 𝔟 = 0 is used nowhere else in that proof and in the proof of Corollary 9(b), (c). So for all large n the conclusions of Theorem 2 hold, and (2.1) and the condition in Corollary 9(c) fail.

So the condition in Theorem R(b) is the weakest of those in Theorem R(b), Corollary U(a), (2.1) and Corollary 9(c). (If limsup (1/n)ΣU(n,r) = c > 0 in Corollary U(a), then U(n,⌈cn/4⌉) ≥ c/4 for infinitely many n, since U(n,r) ≤ 1 does not increase in r. So Theorem R(c) applies.) We do not know whether the conditions in Corollaries 7 and D and in Remark 4 after Corollary U imply it too. They concern the share of a type in a tile. A type with a small share can still return soon, if its copies come in clusters.

**The exact rule over two levels.** For a word w = w₁w₂…w_r put

d(w) = Σ_i (−1)^{i−1}w_i,  g(w) = Σ_{i : w_i=1} (−1)^{(number of letters 2 before place i)}.

Let σ_m = 1 if s_m = 2 and σ_m = −1 if s_m = 1.

> **Proposition 10.** Let m ≥ 1 and w = W_{m−1}. Then
> 2L_{m+1} = 3L_m + σ_m d(w).
> If L_m is even, then
> 4L_{m+2} = 9L_m + σ_m(3d(w) + σ_{m+1}g(w)).
> Let L_m be even and k = v_m.
> (a) For given s_{m+1} the second case of Lemma 8 (one exponent is k − 1, the other is ≥ k) occurs if and only if v₂(3d(w) + σ_{m+1}g(w)) = k.
> (b) v_{m+1} > v_m for some value of s_m if and only if v₂(d(w)) = k. Then v_{m+1} = k for one value of s_m, and v_{m+1} ≥ k + 1 for the other.

*Proof.* The run number i of W_m = I_{s_m}(w) has length w_i and the letter 3/2 + (−1)^{i−1}σ_m/2. So L_{m+1} = χ(W_m) = (3χ(w) + σ_m d(w))/2, and χ(w) = L_m. This is the first formula. Applied one level lower it reads 2L_{m+2} = 3L_{m+1} + σ_{m+1}d(W_m). We compute d(W_m). A run of length 2 contributes 0. A run of length 1, with number i, stands behind Σ_{j<i}w_j letters. This number has the parity of o_i, the number of letters 1 in w before place i. So

d(W_m) = Σ_{i : w_i=1} (3/2 + (−1)^{i−1}σ_m/2)(−1)^{o_i}.

The signs (−1)^{o_i} alternate along the letters 1 of w. Their number is 2|w| − χ(w), which is even as L_m is even. So the part with 3/2 is 0. And i − 1 − o_i is the number of letters 2 before place i. Hence d(W_m) = σ_m g(w)/2. Insert this and the first formula.

(a) For fixed s_{m+1} put E = 3d(w) + σ_{m+1}g(w). The two values of 4L_{m+2} are 9L_m ± E. If v₂(E) ≠ k, both have the exponent min(k, v₂(E)), and the two exponents are equal. If v₂(E) = k, both numbers are divisible by 2^{k+1}, and their sum 18L_m has the exponent k + 1. So exactly one of them has the exponent k + 1, and the two values of v_{m+2} are k − 1 and a larger number. (b) The two values of 2L_{m+1} are 3L_m ± d(w), with the sum 6L_m. The same argument applies. ∎

**The power of 2 against the length.** By [WF, Lemma 2] (computer-assisted) there is a constant C₀ such that for every smooth word T the numbers of letters 2 and 1 differ by at most β|T| + C₀, with β = 1.5·10⁻⁴.

> **Proposition 11.** Let V be smooth and call a level j *sharp* if 2^{v_j} > βL_j + C₀. If j and j + 1 are sharp, then L_{j+1} = (3/2)L_j. At most 9 consecutive levels are sharp. This holds for every column s.

*Proof.* All W_j are smooth. The difference of the numbers of letters 2 and 1 in W_j is D_j = 2L_{j+1} − 3L_j. So |D_j| ≤ βL_j + C₀. If j and j + 1 are sharp, D_j is divisible by the smaller one of 2^{v_j} and 2^{v_{j+1}+1}. Both are larger than βL_j + C₀, as L_{j+1} ≥ L_j. So D_j = 0. Let j, …, j + t be sharp. Then L_{j+t} = (3/2)^tL_j and v_{j+t} = v_j − t, so 2^{v_j−t} > β(3/2)^tL_j, that is 3^t < 2^{v_j}/(βL_j) ≤ 1/β < 6667. As 3⁹ = 19683, t ≤ 8. ∎

So the full power 2^{v_j} cannot stay within a constant factor (about 6667) of L_j for more than 9 levels, once L_j is large. This does not contradict Corollary 9, which asks only for 2⁹ or 2²⁵, while L_j grows exponentially.

## 8. These identities alone cannot prove the estimate

In a tower over a word the imbalance D_m of W_m is σ_m d(W_{m−1}), and by the last proof |D_m| = |g(W_{m−2})|/2 if m ≥ 2 and L_{m−1} is even. So |D_m| is known two levels earlier than its sign: it depends only on s₁, …, s_{m−2}. We collect what Lemma 8 and Theorem 3 use, and a bound on the imbalances. A *formal tower* with constant β > 0 consists of independent fair signs η₁, η₂, … and positive integers L₀, L₁, … and integers E₁, E₂, … ≥ 0, up to the first odd L_m, where it stops, such that

- (F1) 2L_{m+1} = 3L_m + η_mE_m for m ≥ 1, and L₀, L₁ are constants;
- (F2) L_m is a function of η₁, …, η_{m−1}, and E_m is a function of η₁, …, η_{m−2} (a constant for m ≤ 2);
- (F3) E_m ≤ βL_m.

A tower over a word of even length with fair letters gives a formal tower, if its imbalances satisfy (F3): put E_m = |D_m| and η_m = σ_m·(sign of d(W_{m−1})), where the sign of 0 is +1; given s₁, …, s_{m−1} this is a fair sign.

*Lemma 8 and Theorem 3 hold for formal towers.* Let m ≥ 1 and let L_m be even. The two values of L_{m+1} for η_m = ±1 add up to 3L_m, which is even. So both are odd or both are even. If both are odd, the tower stops at level m + 1. If both are even, reverse η_m and η_{m+1} together: E_{m+1} does not change, by (F2), and the two values of L_{m+2} add up to 9L_m/2, by (F1). So, given η₁, …, η_{m−1}, with probability at least 1/2 the tower stops at level m + 1 or v_{m+2} ≤ v_m − 1. This takes the place of (7.2). A tower that stops is outside the event of Theorem 3, so the proof of Theorem 3 goes through with η in place of s.

> **Proposition 12.** Let 0 < β ≤ 1, A ≥ 1 and K ≥ 1. There is a formal tower with constant β and L₀ = 2^K such that
> Pr(2^A divides L_m for all m ≥ 0) ≥ 1 − 2^{A+4−K}/β.

*Proof.* We may assume 2^K > 2^{A+4}/β. For even m put L_{m+1} = 3L_m/2, that is E_m = 0 for m ≥ 2, and L₁ = 3L₀/2. Let m = 2t and write ℓ_t = L_{2t}. Let 2^{J_t} be the largest power of 2 with 2^{J_t} ≤ βℓ_t/4, and z_t the multiple of 2^{J_t} nearest to 9ℓ_t/4 (the smaller one, if there are two). Put

E_{2t+1} = |2z_t − 9ℓ_t/2|.

*This is a formal tower.* By (F1), L_{2t+2} = 9ℓ_t/4 ± E_{2t+1}/2, so ℓ_{t+1} is one of the two numbers z_t and 9ℓ_t/2 − z_t, each with probability 1/2. As long as ℓ_t is even, these are integers. ℓ_t is a function of η₁, …, η_{2t−1}, so E_{2t+1} is one too, as (F2) requires. And E_{2t+1} ≤ 2^{J_t} ≤ βℓ_t/4 ≤ βL_{2t+1}. So (F3) holds. Both values of ℓ_{t+1} are at least 9ℓ_t/4 − βℓ_t/8 ≥ 2ℓ_t. Hence ℓ_t ≥ 2^{K+t}, and J_t does not decrease as t grows. In particular 2^{J_t} > βℓ_t/8 ≥ 2^{A+1}.

*Exponents.* Let u_t = v₂(ℓ_t). The sign of 2z_t − 9ℓ_t/2 is known before η_{2t+1}. Call t a *head* if η_{2t+1} is the sign that gives ℓ_{t+1} = z_t (for E_{2t+1} = 0: if η_{2t+1} = 1), and a *tail* otherwise; then ℓ_{t+1} = 9ℓ_t/2 − z_t. The heads and tails are independent and fair, and independent of the past. At a head u_{t+1} ≥ J_t. At a tail u_{t+1} ≥ min{J_t, u_t − 1}, since 9ℓ_t/2 has the exponent u_t − 1.

Suppose that u_T ≤ A for some T, and take the least such T. Then T ≥ 1, since u₀ = K > A. We claim that there is a t ≥ 0 such that t + 1, …, t + J_t − A are all tails. Suppose first that some number < T is a head, and let t be the last one. Then u_{t+1} ≥ J_t, and t + 1, …, T − 1 are tails, so A ≥ u_T ≥ J_t − (T − 1 − t). This is the claim. If 0, …, T − 1 are all tails, then u₁ ≥ min{J₀, K − 1} = J₀, since 2^{J₀} ≤ 2^K/4, and A ≥ u_T ≥ J₀ − (T − 1). So the claim holds with t = 0.

J_t is determined before the trials t + 1, t + 2, … are made. So the probability that such a t exists is at most

Σ_{t≥0} 𝔼 2^{A−J_t} ≤ Σ_{t≥0} 2^A·8/(β2^{K+t}) = 2^{A+4−K}/β.

If no such t exists, u_t ≥ A + 1 for all t. Then 2^{A+1} divides L_{2t}, 2^A divides L_{2t+1} = 3L_{2t}/2, and the tower never stops. ∎

Take L₀ = |V| = 2^K close to e^{γn} with a fixed γ > 0. Then the formal tower has all its lengths divisible by 2¹¹ with probability 1 − O(e^{−γn}), for all levels at once. An estimate like (2.1) fails for it. So (2.1) cannot follow from (F1)–(F3), and in particular not from Lemma 8, Theorem 3 and a bound β|w| on the imbalances, however small the constant β is.

This is an obstruction to a method. It is not a counterexample to (2.1): the formal towers do not come from words. In a real tower E_{m+1} = |g(W_{m−1})|/2 is not free. A proof of (2.1) has to use how these numbers arise from the word, or an average over the words V of Theorem 2(b).

## 9. Controls

*{1,3}.* The letters add up to 4. In the proof of Lemma 8 the right side of (7.1) becomes 4·2·L_m = 8L_m, and no power of 2 is lost. Indeed χ(w) ≡ |w| mod 2 for every word, so for a word V of even length all L_j are even and fix_n(V) = 1. A tile contains at most four types of n-cells, because the columns along a row are only s and its complement. No ergodic law over {1,3} is balanced [OD, Proposition 8]. So the statement of Theorem 1(c) about types (without the signs) and the conclusions of Theorem 2 hold there for a simple reason, and the proof of Theorem 3 fails. Lemma 8 is the place where {1,2} and {1,3} separate.

*{1,8}.* The letters add up to 9, and (7.1) becomes L_{m+2}(s) + L_{m+2}(s′) = 81L_m/2. So Lemma 8 and Theorem 3 hold with the same proofs. A balanced ergodic law exists over {1,8} [OD, Proposition 10]. There is no conflict: Theorem 3 does not decide the alternative. We have not proved Theorem 1(b), Theorem 2 or (2.1) over {1,8}; Section 3 uses that a run 22 has two sites.

## 10. Which law is sampled where

| Place | Object | Law |
|---|---|---|
| Theorem 1, Sections 4, 5 | tile t, site in it | P_H and uniform: a site of a ν-typical sequence, seen in its H-cell |
| Proposition 5 | tile around site 0 | the site law of an arbitrary law λ |
| Proposition D, Corollary D | h-cell, half, n-type of the site | P_h and uniform: a site of a ν-typical sequence |
| Theorem U, Corollary U | the h-cells of one site, h ≥ n | ν; ρ_n, K and the lengths L_h are functions of the same sequence |
| Theorem R, Corollary R | the n-cells of one sequence, seen from a site | ν; the mean return is first computed from the start of a cell, under ξ(·|Y), and is the same from every site of the cell |
| (3.1), (C1) | components of ν | from ξ to D_*ξ the masses change by the factor e(θ)/q |
| Proposition 6, Step 2 | row Δx | seen from a site of x; density y₀/q with respect to ν |
| Theorem 2(b) | (T′, i) | R_n: the letter n rows above a ν-typical site, in its n-cell |
| Claims 1, 3 | column x of the cell of the site | length-weighted, L_n(U_i; x)/(2U_i·3^{n−1}) |
| (6.4), Theorem 2(a) | column x | fair letters; the density of the length-weighted law is at most 3e^{(δ+η)n} on the event used |
| Theorem 3, (2.1), Corollary 9 | letters s₁, s₂, … | fair and independent; V is fixed. (2.1) is a worst case over V, Corollary 9(c) a mean |
| Proposition 12 | signs η_m | fair and independent; no word is involved |

## 11. What is not proved

- *Existence of a balanced ergodic law over {1,2}* stays open, and so does the value of 𝔟. Theorems 1 and 2 are conditional on 𝔟 = 0. Neither the estimate (2.1) nor its mean form is proved, and we know no lower bound of the kind asked for in Corollaries 7, D and U and in Theorem R(b). In particular we do not know whether U(n,n) tends to 0, or whether ν is ergodic.
- *The converse.* We do not know whether (2.1) follows from 𝔟 > 0.
- *The Kolakoski sequence.* Nothing here concerns the density of 2s in K, or the questions whether K is morphic, is recurrent or contains every smooth word. K is a single point. A balanced ergodic law, if there is one, says something about almost every point of that law only.
- In the second case of the alternative the frequency 1/2 is not excluded.

## 12. Earlier work

The alternative and the two-lift lemma are from [OD]; see there for the earlier sources. The maps g_n(V) are the run-length decoding automata studied by MacAulay [Mac]. The rule behind Lemma 8 rests on his work: he shows that if crossing w is trivial to depth 2k, then 2^k divides the sum of the letters of w ([Mac, Definition 10, Theorems 1(b) and 2(b)]; a direct proof is [OD, Lemma 4]), and Step 3 of that direct proof contains the same two sums as (7.1). Lemma 8 is the version for a single column. For a single column divisibility can fail (crossing 1212 fixes the column (2,1,1,1), and the sum is 6), which is why only a probabilistic statement remains. The mean 2(3/2)^{n−1} of the lengths, a form of (1.3), is the identity behind [CH, Theorem 1.31]. A word V that fixes a column to every depth is an ∞-regular row in the sense of Della Corte [DC], who conjectures that K has none; see [MR], where such words are shown to have length at least 10 by hand, and at least 16 by computer. That a power of 2 is lost at each level at which the two letters are balanced, the core of Proposition 11, is used in [FE, Lemma 6]. The structure of the component law of ν is from [IG], and the bound 𝔟 ≤ 27/67 used in Corollary 7(b) is from [FL]. The argument for (5.4) and (5.5) is standard. That the mean return time is the inverse of the frequency is Kac's lemma [Kac]; its use with Jensen's inequality is standard too. The exponential rate of the frequency of a type in its ergodic component is from [DL, Theorem 7.1, Corollary 7.4(b)], and the limit A_n/n → 𝔟 in Proposition 6 can also be derived from it. So Theorem R(a), (b) is a consequence of known facts, and Corollary R(a), (b) is a short step from them. We claim no novelty for these four statements.

We did not find Theorem 1, Theorem 2, Theorem 3 or Proposition 12 in the literature (arXiv listings for the Kolakoski sequence and smooth words, two web searches, and the notes in this repository, December 2026). MathSciNet and zbMATH were not searched. No separate search was made for Theorem U, Corollary U and the use of Theorem R and Corollary R as criteria.

## References

- [CH] J. Cassaigne, R. Henry, *The complexity of smooth words over binary alphabets*, arXiv:2603.10733 (preprint, v6).
- [DB] J. Paglino, *The frequency of 2s in the Kolakoski sequence lies in [0.499975, 0.500025]*, this repository, [density/density-bound](../../density/density-bound/NOTE.md).
- [DC] A. Della Corte, *Kolakoski sequence: links between recurrence, symmetry and limit density*, Open J. Discrete Appl. Math. 4 (2021), 29–44; arXiv:2002.08306.
- [De] F. M. Dekking, *What is the long range order in the Kolakoski sequence?*, in: The Mathematics of Long-Range Aperiodic Order, Kluwer, 1997, 115–125.
- [DL] J. Paglino, *The size of windows under Dekking's law on smooth words*, this repository, [measures/dekking-law](../../measures/dekking-law/NOTE.md).
- [DZ] J. Paglino, *A zero-one law for opposite-parity repeats, and Dekking's conjecture*, this repository, [structure/dekking-zero-one](../dekking-zero-one/NOTE.md).
- [FE] J. Paglino, *Entropies of the finite-depth shifts around the smooth hull*, this repository, [entropy/finite-depth-entropy](../../entropy/finite-depth-entropy/NOTE.md).
- [FL] J. Paglino, *If Dekking's law is not ergodic, its balanced components have mass at most 27/67*, this repository, [structure/free-levels](../free-levels/NOTE.md).
- [IG] J. Paglino, *An information gap for the symmetric Kolakoski-type measure*, this repository, [entropy/information-gap](../../entropy/information-gap/NOTE.md).
- [Kac] M. Kac, *On the notion of recurrence in discrete stochastic processes*, Bull. Amer. Math. Soc. 53 (1947), 1002–1010.
- [Mac] N. MacAulay, *Group theory of the Kolakoski sequence*, arXiv:2605.14234 (preprint).
- [MR] J. Paglino, *Marked repetitions in smooth two-letter words*, this repository, [structure/marked-repetitions](../marked-repetitions/NOTE.md).
- [OD] J. Paglino, *Letter frequency exactly 1/2, or a 2-adic odometer under every ergodic law on smooth sequences*, this repository, [structure/odometer-dichotomy](../odometer-dichotomy/NOTE.md).
- [WF] J. Paglino, *Explicit bounds for the frequency of every word of length up to 38 in the Kolakoski sequence*, this repository, [density/word-frequencies](../../density/word-frequencies/NOTE.md).
