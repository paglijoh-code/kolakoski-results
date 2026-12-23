# If Dekking's law is not ergodic, its alternating letter sums obey a rule modulo 8

**Author:** Johnny Paglino

*Version 1 (23 December 2026).*

**Abstract.** Dekking's law is a random two-sided sequence of 1s and 2s whose run lengths can be taken again and again. Whether it is ergodic is open. If it is not, it is a mixture of ergodic laws. We show what this would force on almost every law in the mixture without the eigenvalue −1: the places of the sequence can be given eight colours such that between two places of the same colour at even distance, the sum of the letters with alternating signs is divisible by 8. Whether such laws have positive total mass is open; if they do not, these statements are empty. If Dekking's law is ergodic, there is no such colouring. We add consequences for the groups attached to these laws: either these groups are large, or the rule holds modulo every power of 2. This does not decide the question, and it says nothing about the Kolakoski sequence.

**Status.** Proved by hand from results of our earlier notes, which are named where they are used. The constant 1/88 in Corollary 3 is computer-assisted (`code/tiles.py`, whole numbers only). *Reading.* An independent blind AI referee read version 1 in full, Propositions 6 and 7 in a second reading; that referee rebuilt the proofs, compared the cited statements with their sources, recomputed 1/88 and 1/17 and tested Proposition 6 with separate programs, and found no gap. An AI reader who was not blind had checked the statements and their first proofs before. The proof of Theorem 1(a), the counting behind 1/88 and the short proof of Proposition 4 come from that reader; these, the proof of (I), Remark 1, the step m(Cy) = 3 − m(y) and the text of Sections 1 to 5 have had one reader besides their author, the blind one. Proposition 6 was found by a contributor and checked by the same reader. Proposition 7 was found by this reader, from an argument of the contributor, who checked it before the blind reading. The last changes of wording were not read again. The paragraph on earlier work in Section 7 was added after these readings.

**Disclosure.** This result was discovered with AI research tools, directed by the author.

---

## 1. Setting and results

We use the notation of our note [FL, Sections 1 and 2]. S is the shift, C exchanges the letters, Δx is the sequence of run lengths of x, and E_c(y) is the sequence with run lengths y whose run number 0 starts at site 0 with the letter c. For an ergodic law μ, D_*μ is the law of Δx given a run start at site 0, and μ is a *lift* of D_*μ. An ergodic law is *locked* if it has the eigenvalue −1, otherwise *free*; it is *balanced* if C keeps it. A free law has one lift, a locked law has two, which C exchanges. A law is balanced if and only if it is the lift of a free law.

ν is Dekking's law, Ξ_i the ergodic component of Δⁱx for x drawn from ν, π the law of Ξ₀, and σ the law of Ξ_i for i ≥ 1. σ has the density e(ξ)/(3/2) with respect to π, where e(ξ) is the mean letter, so both have the same null sets; and Ξ_{i+1} = D_*Ξ_i [FL, (M1)]. "Almost every component" refers to these null sets.

Write φ ~ 1, and call φ a *coboundary* for η, if G(Sy) = φ(y)G(y) for η-almost every y, with a measurable G, |G| = 1. A constant is a coboundary if and only if it is an eigenvalue. Put χ₁(y) = (−1)^{y₀} and χ₂ = −χ₁. The *type* of η is 0, A1, A2, P or T if the coboundaries among 1, χ₁, χ₂, −1 are only 1; 1, χ₁; 1, χ₂; 1, −1; or all four. So 0, A1, A2 are free, and P, T are locked. *If ν is not ergodic, then almost surely type 0 does not occur, and the types of Ξ_{i+1} and Ξ_i are one of the pairs* [FL, Theorem A(a)]

P → A1, P → A2, A2 → P, A1 → T, T → P, T → T.  (1)

To a free law η belongs a closed group H of maps of columns, its Mackey group, and to h ∈ H that keeps the first bit a 2-adic integer d(h) (Section 2). Let ζ = e^{2πi/8}.

> **Theorem 1.** Suppose that ν is not ergodic. For almost every free component η of ν:
>
> (a) 8 divides d(h) for every h ∈ H that keeps the first bit.
>
> (b) There is a measurable G with values in the eighth roots of unity such that G(S²y) = ζ^{y₀−y₁}G(y) for η-almost every y.
>
> (c) On the lift of η the function ζ^{2x₀−3} is a coboundary. So this holds for almost every balanced component.

If 𝔟, the mass of the balanced components, is 0, then the free components have mass 0 too [FL, Section 4], and Theorem 1, Proposition 2 and Corollary 3 are empty. Whether 𝔟 > 0 is open if ν is not ergodic.

*In words.* (b) Between two places at even distance with the same value of G the alternating sum y_i − y_{i+1} + y_{i+2} − … is divisible by 8. (c) Between two places with the same value of the function that belongs to (c), the number of 2s minus the number of 1s is divisible by 8.

*Remark 1 (if ν is ergodic, (b) is false for η = ν, for every ζ^k, 1 ≤ k ≤ 7, in place of ζ).* Then ν is balanced and D_*ν = ν. So ν is free and its own lift, and it has type 0, because the lifts of types A1 and A2 are locked [FL, Lemma 1]. If some ζ^k would do in (b), so would its power −1: g(S²y) = χ₁(y)χ₁(Sy)g(y). Then r = (g∘S)/(χ₁g) satisfies r∘S = 1/r. As S² is ergodic for a free law, r is a constant ±1, and χ₁ or χ₂ is a coboundary, against type 0.

*Remark 2 (16 instead of 8).* The types, the groups and independent fair labels alone do not give 16: in [FL, Proposition E] the numbers d(h) of (a) fill 8ℤ₂, for both free groups.

> **Proposition 2 (orientation).** Suppose that ν is not ergodic. For almost every component η of type P exactly one of the two lifts has type A1. Let x₀ = a(Δx) in this lift, and let a′ be the same function for C_*η. Either a′(Cy) = a(y) almost everywhere, or a′(Cy) = 3 − a(y) almost everywhere. The first case holds if and only if η has the eigenvalue i.

For a free row y (its component is free) let M(y) be the group of [FL, Section 6.6], a conjugate of H that depends on y only. Its elements that move the first bit have images fρ^D in the dihedral group. By Theorem 1(a) their numbers D agree modulo 8; call the common residue m(y).

> **Corollary 3.** Suppose that ν is not ergodic. For almost every free component η the parity of m is constant, and each of the four residues of m modulo 8 of this parity has η-mass at least 1/88.

> **Proposition 4 (full support).** Suppose that ν is not ergodic, that T is almost never followed by T in (1), and that for almost every free component d(h) = 0 for all h ∈ H that keep the first bit. (This last condition holds if H has one generator, and by Proposition 7(a) if r(H) is finite.) Then for almost every free row y the elements of M(y) that move the first bit have one common image fρ^{m(y)}, m(y) ∈ ℤ₂, and for every k and r the set {y free : m(y) ≡ r mod 2^k} has positive ν-mass. So M takes infinitely many values.

Section 6 contains a relation between two limits (Proposition 5), an example of groups (Proposition 6) and a statement on groups of finite rank (Proposition 7).

**What this does not give.** No bound for 𝔟 in either direction, no ergodicity, and no contradiction to non-ergodicity. Nothing here concerns the Kolakoski sequence K; one known property of K is used in Proposition 4.

## 2. The group

We recall [FL, Section 6.1]. The words over {1,2} act on *columns*, strings of bits; the letter 1 is also written as the bit 0, and 2 as the bit 1. P_∞ is the closed group generated by the actions g(1), g(2) of the letters, and g(VV′) = g(V′)g(V). It has the following homomorphisms. α(g) = 1 if g moves the first bit, else 0. ω: P_∞ → ℤ₂ has ω(g(i)) = i, so ω(g(V)) is the letter sum of V. p maps P_∞ to the dihedral group with rotations ρ^k, k ∈ ℤ₂, and f with fρf = ρ⁻¹, and p(g(i)) = fρ^i. If α(g) = 0, then p(g) = ρ^{d(g)}; if α(g) = 1, then p(g) = fρ^D. For g = (u, v) with α(g) = 0 and the sections u, v after the bits 0 and 1,

d(g) = ω(v) − ω(u), 3ω(g) = ω(u) + ω(v), α(u) = α(v) = ω(g) mod 2, and d(v) = −d(u) if α(u) = 0.  (2)

For V of even length d(g(V)) is the alternating sum of V, since fρ^jfρ^i = ρ^{i−j}.

For an ergodic law η there are a closed group H ⊂ P_∞ and a measurable φ with φ(Sy)⁻¹g(y₀)φ(y) ∈ H such that this step gives an ergodic extension of η by H [SH, Lemma A.4]. H is unique up to conjugation. For a character κ of P_∞, κ(g(y₀)) is a coboundary if and only if κ = 1 on H [SH, Lemma A.5]. So the type can be read from H: on H we have α = 0 for the types P, T; ω even for A1, T; ω ≡ α mod 2 for A2, T; and only these relations. The group M(y) = φ(y)Hφ(y)⁻¹ depends on y only, M(Sy) = g(y₀)M(y)g(y₀)⁻¹, and if x starts a run of the letter c with Δx = y, then M(x) is the group of the sections after c of the elements of M(y) that keep the first bit [FL, (R1), (R2)]. So *up to conjugation, the groups of the lifts are the groups of these sections of H*. Let H⁰ be the part of H that keeps the first bit.

> **Lemma 1.** Let η be free and q a power of 2. Then q divides d(h) for all h ∈ H⁰ if and only if G(S²y) = e^{2πi(y₀−y₁)/q}G(y) η-almost everywhere for some measurable G, |G| = 1.

*Proof.* As −1 is not a coboundary, there is h₀ ∈ H with α(h₀) = 1. Replace φ(y) by φ(y)h₀ where α(φ(y)) = 1. The pair (H, φ) keeps its properties, and now α(φ) = 0. The step t(y) = φ(Sy)⁻¹g(y₀)φ(y) has α = 1. So the extension exchanges the halves α = 0 and α = 1 of H, and its square is ergodic on the first half: it is the extension of S² by H⁰ with the step t(Sy)t(y). All factors in d are rotations, so

d(t(Sy)t(y)) = y₀ − y₁ + d(φ(y)) − d(φ(S²y)).  (3)

If q divides d on H⁰, put G(y) = e^{2πi d(φ(y))/q}. Conversely, if there is such a G, then by (3) the character κ = e^{2πi d/q} of H⁰ has κ(t(Sy)t(y)) = F(S²y)/F(y) with |F| = 1. So κ(h)/F(y) is invariant under the ergodic square, hence constant, and κ = 1. ∎

## 3. Proof of Theorem 1

**Input.** *For almost every η of type A1 the lift of η has the eigenvalue i* [EP, Lemma 8]. On the group side this means:

(I) *Let L be the group of a free law η whose lift has the eigenvalue i. Then either ω ≡ 0 mod 4 on L, or ω ≡ 2α mod 4 on L.*

For at a run start the lift is the pair (y, c), with c a fair coin independent of y, and the next run start is (Sy, c̄), y₀ sites later. So there is F, |F| = 1, with F(Sy, c̄) = i^{y₀}F(y, c). Then r(y) = F(y,1)/F(y,2) satisfies r∘S = 1/r. By ergodicity of S² it is a constant ±1, and F(Sy, 1) = ±i^{y₀}F(y, 1). So one of the characters i^ω, i^ω(−1)^α of P_∞ is 1 on L.

**(a) for type A2.** Let η have type A2, and let H be its group. Let K be the group of the sections after the bit 0 of the elements of H⁰, that is, the group of the lift ξ of η. By (1) ξ has type P, and its two lifts have the types A1 and A2. The statements that hold for almost every law hold also for the lifts and the lifts of the lifts of almost every law [FL, (M3)]. So we may apply (I) to the lift of ξ of type A1.

*Step 1. There are ε = ±1 and κ ∈ {3, −1} with εd ≡ κω mod 8 on K.* The lift of ξ of type A1 has the group of the sections after one fixed bit of the elements of K. For x ∈ K let u be this section. By (2), ω(u) = (3ω(x) − εd(x))/2, with ε = 1 for the bit 0 and ε = −1 for the bit 1, and α(u) ≡ ω(x) mod 2. By (I) either ω(u) ≡ 0 mod 4 for all x ∈ K, and then εd(x) ≡ 3ω(x) mod 8; or ω(u) ≡ 2α(u) ≡ 2ω(x) mod 4 for all x ∈ K, and then εd(x) ≡ −ω(x) mod 8.

*Step 2. On the group of the sections of H⁰ after the bit 1 we have −εd ≡ κω mod 8.* As η is free, H contains some h = s(a, b), where s moves the first bit and does nothing else. As η has type A2, ω(h) is odd. By (2) and ω(s) = 0, α(a) = 1. Conjugation by h maps (x, y) ∈ H⁰ to (byb⁻¹, axa⁻¹). It maps H⁰ onto itself, so the sections after 1 form the group aKa⁻¹. Conjugation by a keeps ω, and it changes the sign of d, since p(a) = fρ^D for some D.

*Step 3.* Let w = (x, y) ∈ H⁰. By (2), d(y) = −d(x). So κω(y) ≡ −εd(y) = εd(x) ≡ κω(x) mod 8. As κ is odd, d(w) = ω(y) − ω(x) ≡ 0 mod 8. ∎

**(b), and type A1.** For type A2, (b) follows from (a) by Lemma 1 with q = 8; G has values in the eighth roots of unity. If η has type A1, then C_*η has type A2, and π is invariant under C. So almost surely there is G as in (b) for C_*η. Since (3 − y₀) − (3 − y₁) = −(y₀ − y₁), the function 1/G(Cy) satisfies (b) for η. Lemma 1 gives (a). By (1) there are no other free components, up to mass 0.

**(c).** ζ^{2x₀−3} is ζ⁻¹ for the letter 1 and ζ for the letter 2. Let G be as in (b). Put W(E₂(y)) = G(y) and W(E₁(y)) = ζ^{y₋₁}G(S⁻¹y) at run starts, and continue by W(Sx) = ζ^{2x₀−3}W(x) inside a run. A run of y₀ letters 2 leads from G(y) to ζ^{y₀}G(y) = W(E₁(Sy)), as it should; the next run, of y₁ letters 1, leads to ζ^{y₀−y₁}G(y) = G(S²y) = W(E₂(S²y)). Read backwards, this gives (b) from (c). Almost every balanced component is the lift of a free law to which (b) applies, as σ and π have the same null sets. ∎

## 4. Proof of Proposition 2

By (1) and [FL, Lemma 1(b)] one lift of η has type A1 and the other type A2, and by the C-invariance of π this also holds for C_*η. Let E = {y : a(y) = 1} and E′ = {y : a′(Cy) = 1}. The shift exchanges E and its complement O, also E′ and its complement. S² has at most two ergodic components on η, so E′ = E or E′ = O up to null sets.

By [FL, Lemma 1(b)] χ₁ is a coboundary for the lift x₀ = a(Δx) if and only if the function that is χ₁ on E and 1 on O is one for η. So this function is ~ 1. The same for C_*η, carried to η by C: the function that is χ₂ on E′ and 1 elsewhere is ~ 1.

*A function that is z on E and 1/z on O is a coboundary:* take G = 1 on E and G = z on O. With z = ±i this shows that the function −1 on E, 1 on O, and also its negative, differ from the constant i by a coboundary.

If E′ = E, the product of the two functions is −1 on E and 1 on O. So i ~ 1. If E′ = O, the product is χ₁ on E and −χ₁ on O. So iχ₁ ~ 1. Both cannot hold, since then χ₁ ~ 1, against type P. ∎

## 5. Proofs of Corollary 3 and Proposition 4

If two elements of M(y) have the images fρ^D and fρ^{D′}, their quotient has the image ρ^{±(D−D′)}. Conjugation changes d on H⁰ at most by the sign. So D is determined modulo 8 by Theorem 1(a), and in ℤ₂ in Proposition 4. From fρ^i·fρ^m·fρ^i = fρ^{2i−m} we get

m(Sy) = 2y₀ − m(y), m(S²y) = m(y) − 2(y₀ − y₁).  (4)

**Corollary 3.** By (4) the parity of m is constant on η. Cut y into *tiles*, the expansions through 12 rows of the letters of Δ¹²y. Such a tile is given by its top letter and the 12 first letters. To a tile of length ℓ we give the sites 1, …, ℓ, counted from its first site 0; so site ℓ is the first site of the next tile, and each site of y is given to one tile. By (4) the residue of m at site 0 and the letters of the tile determine the residues at these ℓ sites. For each of the 2·4096 tiles let v be the least number of these sites with m ≡ r mod 8, over all residues at site 0 and all r of the same parity. The program finds

88v − ℓ ≥ 95 for all tiles with top letter 2, 88v − ℓ ≥ −47 for all tiles with top letter 1.

Between two letters 2 of Δ¹²y there are at most two letters 1, since 111 is not smooth. Join each tile with top letter 1 to the next tile with top letter 2. In each group the sum of 88v − ℓ is at least 95 − 2·47 > 0. So in long pieces of y the share of the sites with m ≡ r is at least 1/88, up to an error that tends to 0. Use the ergodic theorem. ∎ (With 16 rows the same count gives 1/17. Equal shares would be 1/4.)

**Proposition 4.** If H has one generator h, then H⁰ is generated by h², and p(h²) = 1. *C sends m to 3 − m.* On a free component put m̃(y) = 3 − m(Cy). By (4) for Cy, m̃(Sy) = 3 − 2(3 − y₀) + m(Cy) = 2y₀ − m̃(y). So δ = m̃ − m satisfies δ∘S = −δ. It is invariant under S², hence constant, and δ = −δ gives δ = 0.

*Prefixes of K.* Let K = K₀K₁… = 1, 2, 2, 1, 1, … be the Kolakoski sequence and D_j = Σ_{i<j}(K_{2i} − K_{2i+1}). After its first 2j runs K has −D_j more letters 2 than 1. Two such places in succession are at most four letters apart, and the difference of the two counts is unbounded along K [RT, Theorem 1]. So D is unbounded. As it changes by at most 1, there is L such that D₀, …, D_L take 2^{k−1} consecutive values. Let w be the prefix of K of length max(2, 2L).

*Three rows.* Given a run start at site 0, under ν the row Δx has the law ν and x₀ is a fair coin independent of Δx, and run starts have mass 2/3 [SH, Proposition 2.1]. So for a set Q of rows, x begins at site 0 with a run of 1s and Δx ∈ Q with probability (2/3)(1/2)ν(Q). Hence with probability ν[w]/9 > 0 the row Δ²x begins at site 0 with w, and Δx and x begin at site 0 with a run of 1s. Since K is the sequence of its own run lengths and begins with 1, all three rows then begin with w. One of the three is free: otherwise, by (1), Δ²x and Δx have type T, which has probability 0 by assumption.

*End.* In this free row y the numbers m(S^{2j}y) = m(y) − 2D_j, 0 ≤ j ≤ L, run through all residues modulo 2^k of the parity of m(y). One of r and 3 − r has this parity. So with positive probability one of the finitely many rows S^{2j}Δ^hx, j ≤ L, h ≤ 2, is free with m ≡ r or m ≡ 3 − r mod 2^k. The law of Δ^hx has the null sets of ν, and ν is invariant under S. So one of {m ≡ r}, {m ≡ 3 − r} has positive ν-mass, and by C both have. ∎

So the groups M(y) of the rows of ν do not all belong to the six groups of [FL, Proposition D]: these have one generator each, and there T is never followed by T. Groups conjugate to them, with a conjugator that changes along the row without end, are not excluded; neither are finitely many values for larger groups, such as those of [FL, Proposition E]. The proposition concerns all free rows together; we do not know it for each single component.

## 6. Two limits, an example, and small groups

Let β_q be the limit in [EP, Theorem 1] for ν: the mean share of those pairs of equal small pieces in a large piece between which the number of runs is not divisible by 2^q. By that theorem β₂ = B₂/2 and β₃ = B₂/4 + B₃/2, where B_j is the σ-mass of the laws that do not have the eigenvalue e^{2πi/2^j}. All masses in this section are under σ. Let τ be the mass of the laws of type T that are lifts of a law of type T, and

p = mass of type P with eigenvalue i, a = mass of type P with eigenvalue ζ, g = mass of type T with eigenvalue ζ, u = mass of type T without eigenvalue i.

> **Proposition 5.** Suppose that ν is not ergodic. Then 2β₂ = 2𝔟 − p + u with 0 ≤ u ≤ τ, and 1 + β₂ − 2β₃ = g + a with 0 ≤ a ≤ p and −τ ≤ g − p ≤ 2τ − u. If τ = 0, then p = 2(𝔟 − β₂), 1 + β₂ − 2β₃ = p + a, and
>
> ½ + (5/2)β₂ − 2𝔟 ≤ β₃ ≤ ½ + (3/2)β₂ − 𝔟.

*Proof.* The balanced laws have σ-mass 𝔟 [FL, (M2)]. They are the lifts of the free laws, and by (1) the free laws are the lifts of the laws of type P. As Ξ₁, Ξ₂, Ξ₃ all have the law σ, the free laws and type P have mass 𝔟 each. Free laws have none of the eigenvalues i, ζ. So B₂ = 𝔟 + (𝔟 − p) + u and B₃ = 1 − g − a, which gives the two equations. Laws of type T below A1 have the eigenvalue i, so u ≤ τ. Since ζ² = i, a ≤ p.

(i) *The lift of a law of type A2 does not have the eigenvalue i:* by (I) ω would be even on its group. (ii) *Let λ be balanced of type T. A lift of λ has the eigenvalue i if and only if λ has ζ.* For the lift is a graph over λ, so it has i if and only if i^{y₀} ~ 1 on λ. By Theorem 1(c), i^{y₀} = ζ^{2y₀} ~ ζ³ on λ, and ζ³ ~ 1 if and only if ζ = (ζ³)³ ~ 1.

Let ξ = Ξ₁ and λ = Ξ₂. If λ has type T, it is a lift of a law of type A1 or T, and it is balanced in the first case. If ξ has type P and the eigenvalue i, then λ has type T by (i) and (1). If λ is balanced, it has ζ by (ii). So p ≤ g + τ. Now let λ have type T and ζ, but let ξ not be of type P with i. If λ is not balanced, it is a lift of a law of type T and has i; this has mass at most τ − u. If λ is balanced, ξ has i by (ii), so ξ has type T; this has mass at most τ. So g − p ≤ 2τ − u. For τ = 0 we have u = 0 and g = p, and 0 ≤ a ≤ p gives the bounds. ∎

**For groups, p > 0 is possible.** In [FL, Propositions D and E], and in the examples with free share 2/(4 + n) in the remark after [FL, Proposition D], p = 0. The next example concerns groups only; we do not claim that it occurs for ν.

> **Proposition 6.** There are closed subgroups P, U, V, T of P_∞ of the types P, A1, A2, T and an a ∈ P_∞ such that the groups of the sections after 0 and 1 are U, V for P; T, aTa⁻¹ for U; P, sPs for V; P, P for T; and ω = 0 on U and on T.

*Proof.* Take h = (u, v), a = (h⁻³, sh⁻³s), u = s(a, a⁻¹), v = s(sh⁵, h⁴s) from the proof of [FL, Proposition E]. There ω(h) = 1, d(h) = 3, ω(u) = 0, p(u) = fρ⁴, u² = 1, ω(v) = 3, p(v) = fρ⁻¹, v² = (h⁹, sh⁹s). For a closed group Q ∋ h with α = 0 and d = 3ω on Q put

T(Q) = {(l, r) : l, r ∈ Q, ω(l) + ω(r) = 0}, W(Q) = {(l, srs) : l, r ∈ Q, ω(l) = ω(r)}, K(Q) = {(t, at′a⁻¹) : t, t′ ∈ T(Q), d(t) + d(t′) = 0}, U(Q) = K(Q) ∪ uK(Q), V(Q) = W(Q) ∪ vW(Q), F(Q) = {(x, y) : x ∈ U(Q), y ∈ V(Q), α(x) = α(y)}.

By (2) and [FL, (G1)] all these pairs lie in P_∞, and ω = 0 on T(Q), ω = d = 0 on K(Q), d = 0 and ω is even on W(Q). (But t = (h, h⁻¹) ∈ T(Q) has d(t) = −2.) Since u(t, at′a⁻¹)u⁻¹ = (t′, ata⁻¹) and v(l, srs)v⁻¹ = (h⁴rh⁻⁴, sh⁵lh⁻⁵s), all six sets are closed groups. As ω = 0 on U(Q), we have d = 3ω on F(Q); and h ∈ F(Q). Let Q₀ be the closed group generated by h, and Q_{n+1} = F(Q_n). They increase. Let P, T, U, V be the closures of the unions of the Q_n, T(Q_n), U(Q_n), V(Q_n). At each stage the sections fill the groups of the table: choose r = l⁻¹ in T(Q), r = l in W(Q), t′ = t⁻¹ in K(Q), and an element of the same parity in F(Q). By compactness this passes to the closures. The values of ω on h, u, v and on the groups give the types. ∎

With a fair bit at P the types form a chain with the masses 2/5, 1/5, 1/5, 1/5 for P, A1, A2, T. We read off eigenvalues as for laws. If ω = 0 on a group, the lifts have all eigenvalues e^{2πi/2^k}; so T below U and P below T have them. P below V does not have i, by (i). So 𝔟 = 2/5, g = p = a = 1/5 and u = τ = 0, and the formulas of Proposition 5 give β₂ = 3/10 and β₃ = 9/20. On U and V we have d = 0 on H⁰, so the example satisfies Theorem 1(a) for every modulus.

**Small groups.** For a closed group H let b(H) be the dimension of the space of continuous homomorphisms H → ℚ₂, and r(H) ≤ ∞ the supremum of b(L) over the open subgroups L of H. If the closed subgroups of H have a bounded number of generators, then r(H) < ∞.

> **Proposition 7.** Suppose that ν is not ergodic. Then r(H) has one value for almost every component. If it is finite, then almost surely
>
> (a) d = 0 on H⁰ for every free component; so y₀ − y₁ = f(S²y) − f(y) with a measurable f with values in ℤ₂;
>
> (b) d = 0 on the group of every law of type T below a law of type A1, and no law of type P below such a T has the eigenvalue i.
>
> If also τ = 0, then p = 0, β₂ = 𝔟, β₃ = ½ + 𝔟/2, and M takes infinitely many values.

*Proof.* *Step 1: r is constant.* Restriction of homomorphisms to an open subgroup is injective, since each element has a positive power in the subgroup and ℚ₂ has no torsion. So b(H) ≤ b(H⁰) and r(H⁰) = r(H). The group H′ of a lift is, up to conjugation, the image of H⁰ under a section map θ. For open L′ ⊂ H′ we get b(L′) ≤ b(θ⁻¹L′). So r(H′) ≤ r(H). For i ≥ 1 the row Δⁱx is a function of the independent, equally distributed digits d_{i−1}, d_i, … of x [SH, Proposition 3.1]. So the values r of Ξ₁, Ξ₂, … form a stationary ergodic sequence, and it is monotone. Hence it is constant; and σ and π have the same null sets. (b and r are universally measurable functions of M(y), and do not change under conjugation.)

*Step 2: homomorphisms extend.* Let r be finite and b(L′) = r(H′) = r. Then b(θ⁻¹L′) ≤ r, so all homomorphisms of θ⁻¹L′ come from L′ and are 0 on ker θ ⊂ θ⁻¹L′. So those of H⁰ are 0 on ker θ, and b(H′) = b(H⁰) ≥ b(H). Now b is finite, monotone and stationary along Ξ₁, Ξ₂, …, so b(H⁰) = b(H) almost surely. *That is, every continuous homomorphism H⁰ → ℚ₂ is the restriction of one of H. So conjugation by elements of H does not change it.*

*Step 3.* (a) If H is free, an element with α = 1 changes the sign of d on H⁰ by conjugation. So d = 0 on H⁰. Now (3) gives f = d(φ). (b) Let H have type A1. For w = (z, z′) ∈ H⁰, ω(w) is even, so α(z) = α(z′) = 0 and d(z′) = −d(z) by (2). An element s(b, c) ∈ H has α(b) = α(c) = 0 in the same way, and conjugation by it maps w to (cz′c⁻¹, bzb⁻¹). So the homomorphism w ↦ d(z) changes its sign and is 0; the elements z form the group of T. If a law of type P below T has i, then ω ≡ 0 mod 4 on this group, as in (ii). Some z in it has a section with odd ω. The values of ω on its two sections have the sum 3ω(z) ≡ 0 mod 4, so their difference d(z) is 2 mod 4, against d = 0.

*Last statement.* If τ = 0, every T is below an A1, and by (i) type P has i only below T. So p = a = 0, and Proposition 5 gives β₂ and β₃. Proposition 4 gives the rest. ∎

So if ν is not ergodic, either r = ∞ for the groups of almost all components, or the rule of Theorem 1 holds modulo every power of 2. We exclude neither. The proof of Proposition 7 also applies to the stationary chains of groups in Proposition 6 and in [FL, Proposition E]. In both r = ∞: in the first d ≠ 0 on T, in the second d ≠ 0 on H⁰. As d = 0 on H⁰ in Proposition 6, (a) has no converse for groups.

## 7. Checks, origin, earlier work

`check.sh` (about 35 seconds, Python 3) counts the tiles for Corollary 3 (`code/tiles.py`) and runs finite tests, on which no proof depends (`code/check.py`, and `code/model.py` for Proposition 6 on 8 levels).

Theorem 1 and Propositions 2 and 5 were found and proved by a second contributor; the proof of Theorem 1(a) given here is a different one. Propositions 4 and 6, the main step of Proposition 7 and a first form of Corollary 3, with 1/789, are due to the contributor of [FL, Proposition D]. The group, the letter sum ω, the rotation number d and formula (2) are due to MacAulay [Mac, Definitions 10 to 13], in other notation. Mitchell, Walton and Whittaker proved that the full shift of smooth sequences has no non-trivial finite factor [MWW, Corollary 5.5]; the functions in Theorem 1(b) and (c) are only measurable, one for each component. In a search of the literature in December 2026 we did not find Theorem 1 or Proposition 7. The steps in the proof of Proposition 7 are standard facts on characters of subgroups of finite index.

## References

[EP], [FL], [RT] and [SH] are in this repository.

- [EP] J. Paglino, *When do equal pieces occur at both phases?*, version 1.1, [structure/equal-types-phases](../equal-types-phases/NOTE.md).
- [FL] J. Paglino, *If Dekking's law is not ergodic, its balanced components have mass at most 27/67*, version 1.2, [structure/free-levels](../free-levels/NOTE.md).
- [RT] J. Paglino, *The 1s–2s discrepancy of the Kolakoski sequence is unbounded*, [discrepancy/range-theorem](../../discrepancy/range-theorem/NOTE.md).
- [SH] J. Paglino, *The smooth Kolakoski hull*, [structure/smooth-hull](../smooth-hull/NOTE.md).
- [Mac] N. MacAulay, *Group theory of the Kolakoski sequence*, arXiv:2605.14234 (preprint).
- [MWW] A. C. Mitchell, J. J. Walton, M. F. Whittaker, *Self-similarity and chain mixing of the full Kolakoski shift*, arXiv:2611.06878v2 (preprint).
