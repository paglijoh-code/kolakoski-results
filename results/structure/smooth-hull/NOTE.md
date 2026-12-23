# The smooth Kolakoski hull: a discrepancy–irreversibility involution, an exact discrepancy transfer, and the invariant measures

**Author:** Johnny Paglino

*Version 1.4 (23 December 2026): two remarks in Section 4.4 point to a later note; no result has changed.*

**Abstract.** Let X be the two-sided smooth hull over {1,2} (the full Kolakoski shift): all bi-infinite words whose run-length derivatives of every order are again words over {1,2}. We collect structural results about X and its invariant measures. (1) An explicit involution I of smooth words, defined at second-derivative cuts, exchanges the letter discrepancy #2 − #1 with the four-letter current #1212 − #2121 up to a coboundary of size at most 2, and conjugates reflection R to complemented reflection CR (IR = CRI). Applied to the Kolakoski sequence K it gives an explicit smooth sequence Z = IK such that K has density 1/2 (Keane's question) if and only if the frequency of 1212 minus that of 2121 in Z tends to 0. By an elementary expansion, λ[1212] − λ[2121] is Pomeau's third-order time-reversal indicator of a stationary law λ; universal letter balance on X is equivalent to its vanishing for every invariant measure on X. (2) For complement-invariant η with complement-invariant derivative Dη, an exact identity T_{n+1}(η) = T_n(Dη) for the total variation from Dekking's measure on a natural nested partition; a fair lift shifts the whole discrepancy profile one place. (3) Every ergodic measure on X other than Dekking's measure ν_sym is singular to ν_sym, with an explicit separating set; ν_sym's ergodic decomposition gives no mass to laws of "type 0" other than ν_sym; and X is uniquely ergodic if and only if ν_sym is ergodic and weak*-isolated among ergodic measures, so the number of ergodic measures is 1 or infinite. (4) For the five lift types of an ergodic law (by which characters are coboundaries), a character identity in the run-length decoding group shows: if an ergodic law of type A1 has a fair lift of type P, then the graph lifts of that fair lift, or of the fair lift of its complement, are of type 0; the proof uses a description of the ergodic components of iterated fair lifts (the Dictionary), proved and refereed in Appendix A. These results are structural. None of them bounds the density of K, and Keane's question remains open.

**Status:** Every result is proved here. Results labelled *Refereed* were checked by independent blind referees, with the referees' repairs applied; other labels say what was checked. Appendix A (the Dictionary, on which Theorem 4.5, Corollary 4.6 and Proposition 4.7 rest) was written after the first refereeing round and was refereed afterwards, together with Proposition 4.7 and the uses of the Dictionary in §4. Known results that we restate (Pomeau's indicator, zero entropy, absence of periodic points, Dekking's measure, the hierarchical coding) are credited and not claimed. Computations are finite, use only the Python standard library, and were rerun.

**Disclosure:** This note was produced with AI research tools, directed by the author; proofs refereed by independent blind referees; computations rerun.

**Prior art.** The measure ν_sym is Dekking's measure [De95], and Dekking conjectured that it is the unique invariant measure on X [De95; MWW]. The hierarchical (digit) coding of X, as a homeomorphism onto a path space, and the self-similar description of the shift are due to Mitchell, Walton and Whittaker [MWW, Prop. 3.1, §3.2]. Zero topological entropy follows from the polynomial complexity of smooth words [CH, Thm. 1.21, Cor. 1.38; MWW, Lemma 2.3]; aperiodicity goes back to Oldenburger [O] (see [CH, Prop. 1.10]). The run-length decoding group of §4 is MacAulay's group K_n^{1,2} [Mac]. The identity J = ⅛E[X₀X₃(X₂ − X₁)] is Pomeau's indicator Ψ₁(1) [JLLP, eq. (4)], and length 4 is the first word length at which a binary stationary process can be irreversible [AL]. The dichotomy "ν_sym ergodic, or its ergodic decomposition has no atoms" is Theorem A(1) of our earlier note [IG]; §3.3 gives an equivalent statement with a new proof. We found the involution I, the exchange identity, IR = CRI, the discrepancy transfer, the no-type-0-mass theorem, the contrast theorem (which is elementary) and the A1 → P dichotomy nowhere in the literature.

---

## 0. Setting and notation

**Words and the hull.** A *derivative* of a word over {1,2} is the sequence of its run lengths. For bi-infinite x the *aligned derivative* Δx lists the run lengths with the run containing site 0 given index 0; x^{(n)} := Δⁿx. X is the set of x ∈ {1,2}^ℤ such that x^{(n)} is defined and lies in {1,2}^ℤ for all n ≥ 0 (the full Kolakoski shift of [MWW]). S is the shift, C the letterwise complement x ↦ 3 − x, and R the reflection (Rx)_n = x_{−1−n} about the cut before site 0. X is closed and invariant under S, C and R. Every factor of K is a finite smooth word, hence lies in the language of X [MWW, Lemma 2.3], so every weak limit of empirical measures of K (a *prefix limit*) is an S-invariant probability on X.

**Derivative of a measure.** Let B = {x : x_{−1} ≠ x₀} (run starts). For S-invariant μ with μ(B) > 0, **Dμ** := Δ_*(μ|_B)/μ(B) is the Palm derivative: the law of the run-length sequence read from a μ-typical run start [IG, §1.1]. It is S-invariant, ergodic if μ is, and μ(B) = 1/b(Dμ) where b(ρ) := E_ρ[y₀] is the mean run length (Kac). On X every derivative avoids 111 and 222, so b ∈ [4/3, 5/3]. The law of x^{(1)} under μ is (y₀/b(Dμ))·Dμ [IG, F2]; iterating, the law of x^{(n)} under μ has a density with respect to Dⁿμ that is bounded above and below.

**Free, locked, lifts.** An ergodic μ is *locked* if −1 is an eigenvalue (a measurable f = ±1 with f∘S = −f), otherwise *free*; *symmetric* if C_*μ = μ, otherwise *split*. Given ergodic μ′, the ergodic μ with Dμ = μ′ (its *lifts*) are [IG, Lemma 2.1]: if μ′ is free, exactly one, the *fair lift* L_fair(μ′), the tower with roof y₀ over μ′ ⊗ uniform on the colour of the run; if μ′ is locked with lock a (a∘S = 3 − a), exactly two *graph lifts* {x₀ = a(Δx)} and {x₀ = 3 − a(Δx)}, exchanged by C. For any invariant μ′ we write L_fair(μ′) for the tower over μ′ ⊗ uniform (for locked ergodic μ′ it is the average of the two graph lifts). For ergodic μ: μ is symmetric ⟺ Dμ is free [IG, Lemma 2.2]. **LFF** [IG, Lemma 2.3]: in a chain of ergodic laws μ_j, μ_{j+1} = Dμ_j, the pattern "μ_j locked, μ_{j+1} free, μ_{j+2} free" does not occur.

**Types.** For ergodic μ on {1,2}^ℤ put χ₁(y) = (−1)^{[y₀ = 1]}, χ₂(y) = (−1)^{[y₀ = 2]} (so χ₁χ₂ = −1), and let G(μ) be the set of characters among {1, χ₁, χ₂, −1} that are measurable coboundaries g∘S/g. G(μ) is a subgroup and defines the *type*:

| type | G(μ) | μ | its lifts |
|---|---|---|---|
| 0 | {1} | free | free |
| P | {1, −1} | locked | free |
| A1 / A2 | {1, χ₁} / {1, χ₂} | free | locked |
| T | all four | locked | locked |

**Proposition 0.1 (type transitions).** *(Proved here; the rows appear in earlier unpublished work.)* Let μ be an ergodic lift of μ′, with μ′ a law on {1,2}^ℤ.
1. If μ′ is free (type 0, A1, A2), then type(μ) ∈ {0, P, T}; −1 ∈ G(μ) ⟺ type(μ′) ∈ {A1, A2}; χ₁ ∈ G(μ) ⟺ χ₂ ∈ G(μ) ⟺ (Q): some g has g∘S² = χ₁g μ′-a.e.; and (Q) ⟹ χ₁ ∈ G(μ′). Hence 0 → 0, A2 → P, A1 → P or T.
2. If μ′ is locked (type P, T) with lock a and μ is the graph lift x₀ = a(Δx): −1 ∈ G(μ) ⟺ type(μ′) = T; χ_i ∈ G(μ) ⟺ ψ_i := (−1)^{[y₀=1][a(y)=i]} is a coboundary on μ′; ψ₁ψ₂ = χ₁. Hence P → 0, A1 or A2, T → P or T, and the other graph lift exchanges A1 and A2.

*Proof.* μ is the tower with roof y₀ over an ergodic invariant measure m of R(y, c) = (Sy, 3 − c) on X × {1,2} projecting to μ′; m = μ′ ⊗ uniform if μ′ is free and a graph if μ′ is locked [IG, §1.2, Lemma 2.1]. A ±1 cocycle on a tower is a coboundary iff its product over one column is a coboundary on the base. The column over (y, c) is the run c^{y₀}, so χ_i has column product χ₁(y)^{[c = i]}, and −1 has χ₁(y). Free case, F_c := F(·, c): the equation for χ₁ is F₂∘S = χ₁F₁, F₁∘S = F₂, i.e. F₁∘S² = χ₁F₁; for χ₂ it is F₂∘S² = χ₁F₂; both are (Q). If g solves (Q), k = g·g∘S has k∘S = χ₁k, so χ₁ ∈ G(μ′). For −1: F∘R = χ₁F; F₁F₂ is S-invariant, so F₂ = ±F₁ and χ₁ or −χ₁ = χ₂ is a coboundary on μ′. Locked case: the base is (X, μ′, S) with c = a(y); read off the column products. ∎

Complement exchanges χ₁ and χ₂, so C_*μ has type A2 when μ has type A1. In this language LFF says 0 → 0: a lift of a type-0 law is again of type 0, so no locked law appears two levels below a type-0 law.

**The measure ν_sym.** For x ∈ X let c_n = x^{(n)}₀ be the letter of the level-n run at the origin and k_n ∈ [0, c_{n+1}) the offset of the origin in that run. Put d_n := (k_n, c_{n+1}) ∈ {A, B, C} with A = (0,1), B = (0,2), C = (1,2). ν = **ν_sym** is the law under which c₀ is uniform on {1,2}, d₀, d₁, … are i.i.d. uniform on {A, B, C}, and all are independent [IG, Def. 1.3]; every depth-n cylinder (c₀; d₀, …, d_{n−1}) has mass ½·3^{−n}. It is Dekking's measure [De95] (`check_transfer.py` confirms that its word masses equal Dekking's μ[w] = 1/((1 + |w^{(n)}|)3ⁿ) on all 8190 words of length ≤ 12). ν is S- and C-invariant with Dν = ν and density 1/2 [IG, Thm 2.5(a)], and R-invariant [De95, p. 8]. We also use from [IG, Thm 2.5]: an ergodic chain on X all of whose levels n ≥ 1 are free starts at ν; every ergodic μ ≠ ν on X has infinitely many locked levels Dⁿμ; and X is uniquely ergodic ⟺ ν is the only ergodic measure on X. [IG] imports two facts without proof: F1, the digit coding and carry rule, which is supplied by [MWW, Prop. 3.1] together with Prop. 3.1(1) below, and F2, the size-biasing formula for the law of x^{(1)} quoted above, which is the standard Palm inversion. Throughout, ν = ∫ ξ dρ(ξ) is the ergodic decomposition of ν.

---

## 1. Equivalent forms of Keane's question

Signed letters: 2 ↦ +1, 1 ↦ −1. For a stationary law λ on {1,2}^ℤ put **J(λ) := λ[1212] − λ[2121]**.

**Block data.** Let z be a bi-infinite word over {1,2} whose derivative y and second derivative x are again words over {1,2}. A *root* is a cut that is a boundary between second-derivative blocks: the *block* of z associated with a letter of x is the stretch of z produced by the corresponding run of y. Index the blocks by i ∈ ℤ so that block 1 begins at the root, and write

- q_i = x_i ∈ {1,2} (the number of runs of z in the block),
- u_i ∈ {1,2}, the letter of y in that run of y, and t_i = 2u_i − 3,
- s_i ∈ {±1}, the sign of the first letter of the block.

Block i is s_i^{u_i} if q_i = 1 and s_i^{u_i}(−s_i)^{u_i} if q_i = 2. The *admissible data* are the triples with q a word over {1,2}, t_{i+1} = −t_i and s_{i+1} = (−1)^{q_i}s_i. (A one-sided word whose first two derivatives start with complete runs, such as K ← K ← K, is handled the same way with i ≥ 1.)

**Definition (the involution).** I(q, u, s) := (3 − q, u, s·t), i.e. q′_i = 3 − q_i, u′_i = u_i, s′_i = s_i t_i.

**Proposition 1.1.** *(Refereed, with repairs.)* z ↦ (q, u, s) is a bijection from rooted words onto admissible data; I maps admissible data to admissible data and I² = id. Hence I is an involution of rooted words; it keeps the root, the second derivative of Iz is Cx, and I maps rooted points of X to rooted points of X. I commutes with the block shift, not with letter shifts.

*Proof.* Admissibility of the image: s′_{i+1} = (−1)^{q_i}s_i·(−t_i) = (−1)^{q_i+1}s′_i = (−1)^{3−q_i}s′_i. Given admissible data, the word built from the blocks has alternating runs inside each block and, by s_{i+1} = (−1)^{q_i}s_i, across blocks; so its runs are exactly the u_i-runs and y = ∏ u_i^{q_i}. Since t alternates, consecutive blocks carry different u, so the runs of y are exactly the blocks and Δy = q. Applying I twice restores (q, u, s). Cx has the same derivatives as x, so Iz ∈ X when z ∈ X. ∎

Corresponding blocks of z and Iz have lengths q_iu_i and (3 − q_i)u_i.

**Proposition 1.2 (exchange identity).** *(Refereed, with repairs.)* For blocks a, …, a + m − 1 let D_m be the letter discrepancy #2 − #1 of z on these blocks, and J_m the signed number of occurrences of 1212 (+1) or 2121 (−1) whose two middle letters lie in these blocks (the flanking letters may lie in blocks a − 1 and a + m). Then

  D_m(z) − J_m(Iz) = s_a − s_{a+m},  D_m(Iz) − J_m(z) = s′_a − s′_{a+m}.  (1.1)

If J^{phys} counts only occurrences lying entirely inside the m blocks, then |D_m(z) − J^{phys}(Iz)| ≤ 4.

*Proof.* A block with q_i = 2 has zero discrepancy, so D_m(z) = Σ_{q_i=1} s_iu_i. An occurrence w₀w₁w₂w₃ of 1212 or 2121 has w₁, w₂ singleton runs; conversely two adjacent singleton runs have forced flanks. So occurrences correspond to adjacent pairs 11 in y; since y has no 111, each is a whole y-run 11, that is, a block with q_i = 2, u_i = 1, which reads s_i(−s_i): an occurrence of 1212 when s_i = +1. Both middle letters lie in one block. Hence J_m(z) = Σ_{q_i=2, u_i=1} s_i. In Iz these blocks are those with q_i = 1, u_i = 1, with sign s_it_i = −s_i, so J_m(Iz) = −Σ_{q_i=1,u_i=1} s_i and D_m(z) − J_m(Iz) = 2Σ_{q_i=1} s_i. Finally 2s_i·1{q_i = 1} = s_i − s_{i+1} by admissibility, and the sum telescopes. The second identity is the first applied to Iz (I² = id). J^{phys} differs from J_m by at most 2 (only the first block can lose its left flank and only the last its right flank). ∎

**Proposition 1.3 (IR = CRI).** *(Refereed, with repairs.)* Let R reflect about the root cut. In data, R(q_i, u_i, s_i) = (q_{1−i}, u_{1−i}, (−1)^{q_{1−i}−1}s_{1−i}), again admissible. As maps of rooted words, IC = CI and **IR = CRI**.

*Proof.* Rz is rooted at the same cut and its block j is the reversal of block 1 − j of z, whose first sign is the last sign of the original, (−1)^{q−1}s. C negates s and nothing else, which gives IC = CI. For IR and RI the q- and u-entries agree, and the s-entries are (−1)^{q−1}st and (−1)^{(3−q)−1}st, which are opposite. ∎

Letter discrepancy is R-even and C-odd; the four-letter current is R-odd and C-odd (R maps 1212 to 2121, CR fixes each). I exchanges the two symmetry types.

**Theorem 1.4 (Keane's question as a four-letter current).** *(Refereed, with repairs. The bound 4 in (1.3) is proved; the observed maximum 1 is computed.)* Apply I to the hierarchy K ← K ← K (K equals its own derivative; all runs are complete at the start) and put **Z := IK**. Then q_i = K_i, u_i = 1 for odd i and 2 for even i, Z has derivative ∏u_i^{3−K_i} and second derivative CK, so Z is a one-sided smooth word; Z = 21221221121221211211…. With P(n) = K₁ + ⋯ + K_n, S(n) = Σ_{k≤n}(2K_k − 3), and L_m the length of the first m blocks of Z:

  L_m = 3⌊3m/2⌋ − P²(m),  (1.2)
  |S(P²(m)) − J(Z[1, L_m])| ≤ 4,  (1.3)

where J(Z[1, N]) = #1212 − #2121 among occurrences inside Z[1, N]. Consequently

  **K has density 1/2 ⟺ (#1212 − #2121)(Z[1, N])/N → 0.**  (1.4)

*Proof.* Σ_{i≤m}u_i = ⌊3m/2⌋, and Σ_{i≤m}K_iu_i = P²(m) because blocks 1, …, m of z = K are runs 1, …, P(m) of y = K, i.e. letters 1, …, P(P(m)) of K; this gives (1.2) and also D_m(K) = S(P²(m)). Prop. 1.2 on blocks 1, …, m (for the one-sided word J_m counts middle pairs; the computation is the same) gives |S(P²(m)) − J_m(Z)| ≤ 2, and passing to occurrences inside Z[1, L_m] costs at most 2 more. The left boundary is genuine: block 1 of Z is 21, which is a middle pair with no left flank. For (1.4): every block of Z has length 1 to 4, so m ≤ L_m ≤ 4m; likewise m ≤ P²(m) ≤ 4m and P²(m+1) − P²(m) ≤ 4. For L_m ≤ N < L_{m+1}, J(Z[1,N]) = J(Z[1,L_m]) + O(1), and for P²(m) ≤ n < P²(m+1), S(n) = S(P²(m)) + O(1), each O(1) at most 4. Hence S(n)/n → 0 ⟺ S(P²(m))/m → 0 ⟺ J(Z[1,L_m])/m → 0 ⟺ J(Z[1,N])/N → 0. ∎

`check_involution.py` verifies (1.2) for m ≤ 40,000 and finds max |S(P²(m)) − J(Z[1,L_m])| = 1 for m ≤ 39,998 (with the opposite sign the difference reaches 104).

If Keane fails, a weak limit λ of empirical measures of Z along a subsequence has J(λ) ≠ 0 and lives on X (Z's derivatives beyond the first are CK, K, K, …); since CR fixes [1212] and [2121], the symmetrisation ½(λ + (CR)_*λ) has the same J.

**Lemma 1.5 (Pomeau's indicator).** *(Refereed; known.)* For every stationary process on {1,2} with X_i = 2z_i − 3,

  J(λ) = ⅛ E[X₀X₃(X₂ − X₁)].

*Proof.* 1{1212} = 2^{−4}∏_k(1 + ε_kX_k) with ε = (−,+,−,+), and 1{2121} is the same with −ε. Their difference is 2^{−3} times the odd-degree part. The linear part has mean Σε_kE X_k = 0. The cubic terms are −E[X₁X₂X₃] + E[X₀X₁X₂] + E[X₀X₂X₃] − E[X₀X₁X₃], and the first two cancel by stationarity. ∎

The right side is Pomeau's time-reversal indicator Ψ₁(τ) = ⟨x(t)[x(t+2τ) − x(t+τ)]x(t+3τ)⟩ at τ = 1 [JLLP, eq. (4)], and it is known that no binary stationary process is irreversible at word lengths below 4 [AL]. (`check_involution.py` checks the identity exactly on 2000 random cyclic words.)

*(Elementary; verified by exact linear algebra in `check_reversal.py`; not part of the refereed text.)* Let λ be stationary and CR-invariant. Words of length ≤ 3 are reversal-symmetric for every stationary binary law, so CR-invariance makes them complement-symmetric as well. At length 4 the antisymmetric part d(w) := λ[w] − λ[Rw] is one-dimensional: d(1121) = d(1212) = d(2122) = −d(1122) = J(λ), d(Rw) = −d(w), and d vanishes on the other eight words. So at length 4 a CR-invariant law has exactly one irreversibility parameter, and J measures it.

**Theorem 1.6 (universal form).** *(Refereed; the proof was completed during refereeing.)* The following are equivalent:
(i) every S-invariant probability λ on X is letter-balanced (λ[1] = λ[2]);
(ii) every S-invariant probability λ on X with (CR)_*λ = λ has J(λ) = 0;
(iii) every S-invariant probability λ on X has J(λ) = 0.

*Proof.* (iii) ⟹ (ii) is trivial, and (ii) ⟹ (iii) by symmetrising (CR fixes [1212] and [2121]). (ii) ⟹ (i): suppose μ is invariant on X with δ := μ[2] − μ[1] ≠ 0. Some ergodic component has the same sign of δ; take a generic point z for it and root it at a block boundary. For m large, D_m(z) ≈ δ·(length of the m blocks), so |D_m(z)| ≥ |δ|m/2. By Prop. 1.2, |J^{phys}(Iz over m blocks)| ≥ |δ|m/2 − 4 on a window of length at most 4m. A weak limit λ of the empirical measures of Iz on these windows (along a subsequence of constant sign) is invariant, lives on X (closed and invariant under S, C, R and limits), and has |J(λ)| ≥ |δ|/8; its CR-symmetrisation violates (ii). (i) ⟹ (iii): the same argument with z and Iz exchanged turns an invariant law with J ≠ 0 into an unbalanced one. ∎

Statement (i) is the universal balance of smooth words, which is stronger than Keane's question and open. It is conjectured by Cassaigne and Henry (arXiv:2603.10733, preprint, Remark 1.37) and implied by Chvátal's Conjecture 1. Cassaigne and Henry state it for all mixed alphabets; over {1,b} with b divisible by 8 it is false ([relatives/mixed-alphabets](../../relatives/mixed-alphabets/NOTE.md)), and for {1,2} it is open. Unique ergodicity of X implies (i).

**Remark 1.7.** *(Computed; not in the refereed text.)* The periodic word (112122)^∞ is letter-balanced, its orbit is CR-invariant, and J = 1/6; its derivative is (2112)^∞, whose derivative is the constant word 2, so it is not smooth. Any proof that J vanishes on CR-invariant laws must therefore use more than two derivatives. ν_sym itself is R-invariant [De95, p. 8], so J(ν_sym) = 0 (ν_sym[1212] = ν_sym[2121] = 1/18).

---

## 2. Exact discrepancy transfer

For laws ρ, τ and s ≥ 1 put v_s(ρ, τ) := ½Σ_{|w|=s}|ρ[w] − τ[w]| = 1 − Σ_w min(ρ[w], τ[w]) and v_s(ρ) := v_s(ρ, ν). Total variation does not increase under coarsening, so v_s is nondecreasing in s. Put

  l(s) := s + max(1, ⌊s/3⌋),  u(s) := s + ⌈2s/3⌉ + 2.

**The cells.** Let η be an S-invariant law on X. For x ∈ X let a = x₀. If x₀ = x₁, put e = 1 and let w be the first s run lengths read from site 0 (site 0 is then the start of a 2-run). Otherwise put e = 0 and let w be the first s run lengths read from site 1 (a run start of colour 3 − a). The *cell* of x is (a, e, w). Expanding w with alternating colours (preceded by the letter a when e = 0, and followed by the next colour when w ends in 1, to certify the last run), each cell is a cylinder at site 0 of length s + #2(w) + 1[e = 0] + 1[w ends in 1]. Cells whose w contains 111 or 222 are null on X and are dropped.

**Proposition 2.1 (cell masses).** *(Refereed, with repairs; a standard Palm computation.)* If η is complement invariant and ρ := Dη, the cell (a, e, w) has η-mass ρ[w]/(2b(ρ)). In particular, if ρ is also complement invariant, it has mass ρ[w]/3. The non-null cells partition X up to a null set; this partition refines the partition by words of length l(s) and is refined by the partition by words of length u(s).

*Proof.* The cell (a, 1, w) is {site 0 is a run start of colour a, run lengths from there begin with w}; the cell (a, 0, w) is the shift of {site 0 is a run start of colour 3 − a, run lengths begin with w}. Run starts have intensity 1/b(ρ), and given the run lengths the colour is fair by C-invariance of η, so each has mass ρ[w]/(2b(ρ)). The cells are disjoint, and x₀ = x₁ forces a run start at 0 (no triples), so they are exhaustive: the total is (1/b(ρ))(1 + ρ[w₀ = 2]) = 1. If ρ is C-invariant its mean is 3/2. On the support ⌊s/3⌋ ≤ #2(w) ≤ ⌈2s/3⌉ (no triples), and for s ≤ 2 the extra length is at least 1 (e = 0, or e = 1 and w₀ = 2); so every non-null cell is a cylinder of length in [l(s), u(s)], which gives both refinement statements. ∎

**Theorem 2.2 (transfer).** *(Refereed, with repairs; checked in exact arithmetic.)* Let η and ρ = Dη be complement-invariant S-invariant laws on X. Then

  v_{l(s)}(η) ≤ v_s(ρ) ≤ v_{u(s)}(η) for all s ≥ 1.  (2.1)

Moreover, define depth-n cells by starting from the single letters (depth 0) and applying the cell construction with w replaced by a depth-n cell word of the derivative. They form a complement-closed family of cylinders of length ≥ n + 1 that partition X up to a null set, and each has ν-mass ½·3^{−n}. With T_n(η) the total variation from ν on the depth-n cells,

  T₀(η) = 0,  **T_{n+1}(η) = T_n(Dη)**.  (2.2)

So the fair lift of a symmetric law shifts its whole discrepancy profile one place, and Q := Σ_n 2^{−n−1}T_n satisfies Q(η) = ½Q(Dη).

*Proof.* Apply Prop. 2.1 to η and to ν (ν = L_fair(ν) is symmetric with Dν = ν). Above each w there are 2w₀ cells (a ∈ {1,2}; e = 1 only if w₀ = 2), each with discrepancy |ρ[w] − ν[w]|/3. Pair w with its complement w̄: both ρ and ν are C-invariant, so the discrepancies agree, and w₀ + w̄₀ = 3; the average multiplicity is 3, which cancels the factor 1/3. So the total variation on cells is exactly v_s(ρ). Coarsening to l(s)-words and refining to u(s)-words gives (2.1). The same pairing applies verbatim to depth-n cells: the complement of the cell (a, e, W) is (3 − a, e, W), the family is closed under complement, ν-masses follow by induction from ν[1] = ν[2] = ½, and T₀(η) = 0 by C-invariance. ∎

Symmetry of ρ, not only of η, is essential: for ρ the (periodic) orbit of 122 and η its fair lift, T₁(η) = 2/15 ≠ 1/6 = T₀(ρ) (`check_transfer.py`).

**Corollary 2.3.** *(Refereed.)* Let η₀, η₁, …, η_t be complement-invariant laws on X with Dη_{j+1} = η_j. Then v_{l^t(1)}(η_t) = 0 and v_{u^t(s)}(η_t) ≥ v_s(η₀), where l^t, u^t are iterates; l^t(1) ≥ 2 + (4/3)^{t−2} for t ≥ 2 and u^t(s) ≤ (s + 5)(5/3)^t. So a chain of symmetric lifts above η₀ agrees with ν on all words of length ≤ l^t(1), while it keeps the discrepancy of η₀ at the longer length u^t(s).

*Proof.* v₁(η₀) = 0 by C-invariance; iterate (2.1). l²(1) = 3 and l(s) − 2 ≥ (4/3)(s − 2) because ⌊s/3⌋ ≥ (s − 2)/3; u(s) + 5 ≤ (5s + 23)/3 ≤ (5/3)(s + 5). ∎

By LFF and Lemma 2.2 of [IG], if ξ is ergodic with Dξ and D²ξ free, then every ergodic lift of ξ at every depth is free, hence every such chain is symmetric and Corollary 2.3 applies to it.

`check_transfer.py` verifies Prop. 2.1, the exact cell identity, (2.1) for s ≤ 5 and (2.2) for n ≤ 2 on five symmetric periodic laws with their fair lifts, in exact rational arithmetic, together with the ν-masses of depth-n cells for n ≤ 3. Periodic laws are not laws on X (Prop. 3.6), so this tests the algebraic identities, whose proofs use only the absence of 111 and 222 at the levels involved; it is not a check on laws of X.

---

## 3. The invariant measures of the smooth hull

### 3.1 Digit coding

Let Ω = {1,2} × {A, B, C}^ℕ and Ω_good ⊂ Ω the set where B and C each occur infinitely often among d₀, d₁, ….

**Proposition 3.1 (digit coding).** *(The coding is that of Mitchell, Walton and Whittaker: their edge labels A–F are the pairs (c_n, d_n), with A, B, C for c_n = 1 and D, E, F for c_n = 2, and since c_{n+1} is read off d_n their path space is Ω. They prove that the coding is a homeomorphism of X onto Ω and describe the shift self-similarly [MWW, Prop. 3.1, §3.2]. Our additions, refereed with repairs: the statement about Ω_good, the explicit carry rule (also [IG, F1]) and part 2.)*
1. The map x ↦ (c₀; d₀, d₁, …) is a homeomorphism of X onto Ω [MWW, Prop. 3.1]. For every S-invariant μ on X, μ-a.e. x has digits in Ω_good. Ω_good is invariant under the *carry map* and its inverse, and on Ω_good the shift becomes the carry map: let k be the least index with d_k = B; then d_k ↦ C; d_{k−1} ↦ A if it was A and ↦ B if it was C; for j ≤ k − 2, A ↦ B and C ↦ A; c₀ flips iff k ≥ 1. Consequently S-invariant laws on X correspond bijectively to carry-invariant probabilities on Ω_good.
2. If η is complement invariant with digit law Unif(c₀) ⊗ Q_η, then L_fair(η) has digit law Unif(c₀) ⊗ Unif{A, B, C} ⊗ Q_η. In particular ν's digits are i.i.d.

*Proof.* (1) The homeomorphism is [MWW, Prop. 3.1]. The event "d_m ∈ {A, B} for all m ≥ N" says that x^{(N)} is a run start at all levels; its Dᴺμ-probability is at most ∏_{j≤n} b(D^{N+j}μ)^{−1} ≤ (3/4)ⁿ for every n (Kac), and the law of x^{(N)} under μ has bounded density with respect to Dᴺμ, so the event is μ-null; the same holds for run ends ("d_m ∈ {A, C} for all m ≥ N"), and a countable union over N shows that B and C occur infinitely often μ-a.e. The carry rule: moving the origin one site right, the levels j < k sit at the last letter of their runs (A or C) and each moves to the first letter of the next run, whose colour flips; at level k the origin moves from the first to the second letter of a 2-run (B ↦ C) and c_k is unchanged, so d_{k−1} = (0, c_k) keeps its letter type (A ↦ A, C ↦ B), while for j ≤ k − 2 the new c_{j+1} is flipped (A ↦ B, C ↦ A); c₀ flips iff the origin changed level-0 run. The carry map needs a B and its inverse needs a C; both change only finitely many digits, so they preserve Ω_good. Hence the homeomorphism conjugates S on the S-invariant set of points with digits in Ω_good, which is full for every invariant law, to the carry map on Ω_good. (2) Under μ = L_fair(η), (c₀, k₀, x^{(1)}) has law uniform(c₀)·(1/b(η))·1[k₀ < z₀]·η(dz). If η is C-invariant, b(η) = 3/2 and the colour c₁ of x^{(1)} is fair given its digits, so each value of d₀ = (k₀, c₁) receives weight Q_η(·)/3, independently of c₀. ∎

`check_adic.py` checks the carry rule against the self-reading tower of K at 199,999 consecutive positions (30 levels), with no mismatch.

**Caveat (orbits versus tails).** *(Refereed.)* Two digit sequences that differ in finitely many places need not lie in one carry orbit: tail-equivalent sequences can carry complementary colourings at the level where they first differ. ν is the unique probability on Ω invariant under changing finitely many digits (all depth-n cylinders get mass ½·3^{−n}), but the carry map is not the Vershik map of that tail relation, so this uniqueness does not give unique ergodicity of X.

### 3.2 Zero entropy

**Proposition 3.2.** *(Known; the second proof was refereed.)* Every S-invariant probability on X has entropy 0.

*Proof.* The language of X is the set of finite smooth words [MWW, Lemma 2.3], which has polynomial growth (Dekking, as reported in [CH, p. 1]; [CH, Thm. 1.21, Cor. 1.38]); so X has zero topological entropy (see also [CH, Cor. 1.22] for single smooth sequences), and the variational principle applies. A self-contained proof: for ergodic μ on X, μ is a tower over its run starts, of mean height b(Dμ), and the base is isomorphic to the two-point extension (y, c) ↦ (Sy, 3 − c) of Dμ (free case) or to Dμ itself (locked case). Abramov's formula and the vanishing of fibre entropy for finite extensions give h(Dμ) = b(Dμ)h(μ) ≥ (4/3)h(μ). Iterating, (4/3)ⁿh(μ) ≤ h(Dⁿμ) ≤ log 2 for all n, so h(μ) = 0; the non-ergodic case follows by affinity of entropy. ∎

### 3.3 Singularity

**Theorem 3.3.** *(Refereed.)* Every ergodic S-invariant η ≠ ν on X is singular to ν. Explicitly, there are levels 2 ≤ n₁ < n₂ < ⋯ and sets S_j ⊂ {A, B, C} with |S_j| ∈ {1, 2}, each a Borel function of (d_{n_j−1}, d_{n_j}, …), such that E := ∩_j {d_{n_j−2} ∈ S_j} has η(E) = 1 and ν(E) = 0. Consequently either ν is ergodic, or its ergodic decomposition ρ has no atoms.

The dichotomy is Theorem A(1) of [IG], proved there by a different (mass-doubling) argument; for ergodic η, "η ⊥ ν" is equivalent to "ρ({η}) = 0", so the two statements are equivalent. What is new is the digit-forcing proof and the explicit separating set.

*Proof.* By [IG, Thm 2.5(d)] choose locked levels 2 ≤ n₁ < n₂ < ⋯ of η: D^{n_j}η is locked, so D^{n_j−1}η is a graph lift, y₀ = a_j(Δy) for D^{n_j−1}η-a.e. y. This also holds at non-initial sites of a run, since the letter and the aligned derivative do not change inside a run. The law of x^{(n_j−1)} under η has bounded density with respect to D^{n_j−1}η, so c_{n_j−1} = a_j(x^{(n_j)}) η-a.e. On Ω_good, x^{(n_j)} is a Borel function of (c_{n_j}; d_{n_j}, …) and c_{n_j} = 1 ⟺ d_{n_j−1} = A; so c_{n_j−1} = ã_j(d_{n_j−1}, d_{n_j}, …) η-a.e. with ã_j Borel. Since c_{n_j−1} = 1 ⟺ d_{n_j−2} = A, put S_j = {A} where ã_j = 1 and S_j = {B, C} where ã_j = 2; then η(E_j) = 1 for E_j := {d_{n_j−2} ∈ S_j}. For j ≥ 2, n_j − 2 ≥ n₁ − 1, so F_m := ∩_{j=2}^m E_j ∈ σ(d_{≥ n₁−1}). Under ν, d_{n₁−2} is uniform and independent of σ(d_{≥ n₁−1}), so ν(E₁ ∩ F_m) ≤ (2/3)ν(F_m). The same step applied from n₂, n₃, … gives ν(∩_{j≤m}E_j) ≤ (2/3)^m → 0. If ν were not ergodic and ρ had an atom at some η ≠ ν with weight w > 0, then η ≤ ν/w would contradict singularity. ∎

### 3.4 No type-0 mass

**Theorem 3.4.** *(Refereed, with repairs.)* Let Θ be the set of ergodic laws ξ ≠ ν on X of type 0. Then ρ(Θ) = 0. More strongly, for ρ-a.e. η, no ergodic ξ ≠ ν on X with D^kξ = η (any k ≥ 0) has type 0.

The first statement is equivalent to ρ{ξ ≠ ν : Dξ and D²ξ free} = 0 (such ξ are of type 0 by Prop. 0.1, and every ξ ∈ Θ pulls back into that set). An earlier unpublished argument used the transfer of §2; the proof below is shorter and does not use ergodicity of ν.

*Proof.* *(This first paragraph was added in writing this note and is not part of the refereed text.)* Lockedness of an ergodic law is a Borel condition: ξ is locked iff some cylinder function f has lim_n ‖n^{−1}Σ_{k<n}(−1)^kf∘S^k‖²_{L²(ξ)} > 0, a limit of continuous functions of ξ. The same argument with the unitary g ↦ χ_i·(g∘S) (whose eigenvectors for the eigenvalue 1 satisfy a real equation; one of Re g, Im g is nonzero and also solves it, its modulus is invariant, hence a positive constant by ergodicity, and dividing by that constant gives a ±1 solution) shows that the types are Borel conditions, so the sets below are Borel.
(a) Since Dν = ν and run starts have ν-density 2/3, D(∫ξ dρ) = ∫ b(Dξ)^{−1}Dξ dρ / ∫ b(Dξ)^{−1} dρ, and uniqueness of the ergodic decomposition gives D_*ρ̃ = ρ with dρ̃/dρ(ξ) = (3/2)/b(Dξ) ∈ [9/10, 9/8].
(b) Let Θ_k ⊂ Θ be the laws whose first locked derivative is D^kξ (k ≥ 1 exists by [IG, Thm 2.5(d)]; Θ = ⊔_k Θ_k). For ergodic ξ and k ≥ 2: ξ ∈ Θ_k ⟺ Dξ ∈ Θ_{k−1}. Indeed, if ξ ∈ Θ_k then Dξ is free with the free lift ξ, so by Prop. 0.1 Dξ has type 0, and Dξ ≠ ν (if Dξ = ν then ν is ergodic and free and its only lift is ν, so ξ = ν); conversely type 0 lifts to type 0, and ξ = ν would give Dξ = ν. Hence ρ(Θ_{k−1}) = ρ̃(Θ_k) for k ≥ 2.
(c) For k ≥ 3 and ξ ∈ Θ_k, D²ξ is free, so Dξ is symmetric and b(Dξ) = 3/2: ρ̃(Θ_k) = ρ(Θ_k). Thus ρ(Θ₂) = ρ(Θ₃) = ⋯; the Θ_k are disjoint, so all vanish, and ρ(Θ₁) = ρ̃(Θ₂) = 0 because ρ̃ ~ ρ.
(d) Let P(η, ·) be the one-step lift kernel: δ_{L_fair(η)} if η is free and ½δ_{η⁺} + ½δ_{η⁻} (the two graph lifts) if η is locked. From L_fair(ν) = ν and L_fair(∫η dρ) = ∫ L_fair(η)·(b(η)/(3/2)) dρ (both graph towers over a locked η have mass b(η)), uniqueness of the decomposition gives ∫g dρ̃ = ∫Pg dρ. So ρ(Θ) = 0 gives P(η, Θ) = 0 for ρ-a.e. η; since ρ̃ ~ ρ, induction gives P^k(η, Θ) = 0 for all k and ρ-a.e. η. Every ergodic k-fold lift of η receives P^k-mass at least 2^{−k}. ∎

### 3.5 A contrast theorem

**Theorem 3.5.** *(Refereed, with repairs; elementary.)* X is uniquely ergodic if and only if ν is ergodic and isolated, in the weak* topology, in the set E(X) of ergodic measures. In particular |E(X)| ∈ {1, ∞}.

*Proof.* "Only if" is trivial. Suppose ν is ergodic and isolated, and μ ∈ E(X) \ {ν}. For k ≥ 1, ν_k := L^k_fair(μ) is a finite convex combination of ergodic η with D^kη = μ; each such η ≠ ν since D^kν = ν ≠ μ. By Prop. 3.1(2), ν_k has c₀ uniform and d₀, …, d_{k−2} i.i.d. uniform, so it agrees with ν on all digit cylinders of depth k − 1. A word cylinder on [−r, r] is determined by the depth-n digits unless a boundary between level-n letters (a level-(n−1) run boundary) falls among the 2r cuts inside the window; by invariance and Kac this has probability at most 2r(3/4)ⁿ under every invariant measure on X. So ν_k → ν weak*, ν lies in the closed convex hull of the compact set K := closure of E(X) \ {ν}, and since ν is an extreme point of the invariant measures, Milman's theorem puts ν in K, contradicting isolation. If E(X) is finite, ν is a finite mixture of ergodic laws, so by Theorem 3.3 ν is ergodic; it is isolated in a finite set, so X is uniquely ergodic. ∎

That ν is the only invariant probability on X is also a conjecture of Dekking [De95, p. 9]; it would answer Keane's question. Since every cylinder of X has positive ν-mass, it would also imply that X is minimal and that K contains every smooth word, the statement called Dekking's conjecture in our other notes. We know no converse.

### 3.6 No periodic points

**Proposition 3.6.** *(Known: Oldenburger [O, Thm 2] for K; [CH, Prop. 1.10] for all smooth sequences; [PL, Lemma 1] for the hull of K, by an argument that transfers verbatim. The short proof below was written for this note and was not separately refereed.)* X has no periodic points.

*Proof.* A periodic point is not constant. Measured from a run start, the number of runs in a period is even and at most 3/4 of the period (mean run length ≥ 4/3 once the derivative avoids 111), and it is a period of the derivative. Descent ends at a constant word, which is not in X. ∎

---

## 4. Lift types and the A1 → P dichotomy

### 4.1 The column group

Write w = (d, w′) ∈ {1,2}^k with top digit d. Define permutations a₁, a₂ of {1,2}^k recursively by a_g(d, w′) = (3 − d, a_d^g(w′)); in wreath notation, with σ(g₁, g₂)(1, w′) = (2, g₁w′) and σ(g₁, g₂)(2, w′) = (1, g₂w′),

  a₁ = σ(a₁, a₂),  a₂ = σ(a₁², a₂²).

G_k := ⟨a₁, a₂⟩ acts on the binary tree of depth k, and G_∞ := lim← G_k is a closed subgroup of the automorphism group of the infinite binary tree. This is MacAulay's run-length decoding group K_k^{1,2} [Mac, Def. 5]; |G_k| = 2, 4, 8, 32, 256, 16384 for k = 1, …, 6 [Mac, §3.4; `check_column_group.py`].

*Meaning.* Let A_k ⊂ X be the points that are run starts at levels 0, …, k − 1, coded by (y; d₁, …, d_k) with y = x^{(k)} and d_j = c_{k−j} the colour j levels below y. Advancing y by one traverses one level-(k−1) run of length y₀ and colour d₁, which flips d₁ and advances the digits below by a_{d₁}^{y₀}. So the map induced by S on A_k is the skew product V_k(y, w) = (Sy, a_{y₀}w).

The quotient G_k → G₂ ≅ C₂ × C₂ (a₁ ↦ (1,0), a₂ ↦ (0,1)) has three nontrivial characters, with kernels
M_P (a₁, a₂ ↦ −1; the stabiliser of the top digit), M_{A1} (a₁ ↦ −1, a₂ ↦ +1) and M_{A2} (a₁ ↦ +1, a₂ ↦ −1); their intersection is Φ := ker(G_∞ → G₂). For h ∈ M_P write h = (proj₁h, proj₂h) for its actions on the two subtrees.

**Lemma 4.1.** *(Refereed; checked at levels 2–10.)* With u := a₁^{−1}a₂ and v := a₂a₁^{−1}: u = (a₁, a₂), v = (a₂, a₁), vu = a₁², and (a₂^{−1}a₁²)² = 1.

*Proof.* σ(g₁, g₂)σ(h₁, h₂) = (g₂h₁, g₁h₂) and a₁^{−1} = σ(a₂^{−1}, a₁^{−1}). Then u = (a₁^{−1}a₁², a₂^{−1}a₂²), v = (a₂²a₂^{−1}, a₁²a₁^{−1}), and a₁² = (a₂a₁, a₁a₂) = vu. So a₂a₁^{−2}a₂ = a₁², i.e. a₂^{−1}a₁²a₂^{−1} = a₁^{−2}, which is the last identity. ∎

**Proposition 4.2.** *(Refereed.)*
1. G_∞ is a 2-generated pro-2 group and Φ(G_∞) = Φ. A closed subgroup of G_∞ whose image in G₂ is G₂ is G_∞.
2. M_P is the closure of ⟨u, v⟩; M_P ∩ G₃ ≅ C₂ × C₂ (computed); Φ(M_P) = ker(M_P → G₃); proj₁(M_P) = G_∞; and a closed H ≤ M_P with proj₁(H) = G_∞ equals M_P.

*Proof.* (1) G_k lies in the iterated wreath product of C₂, so G_∞ is pro-2; it is 2-generated, so |G_∞/Φ(G_∞)| ≤ 4 = |G₂| and Φ(G_∞) = Φ; the last claim is Burnside's basis theorem. (2) The stabiliser of the top digit in ⟨a₁, a₂⟩ consists of the words of even length, and every such word is a product of factors (xa₁)(a₁^{−1}y) with x, y ∈ {a₁^{±1}, a₂^{±1}}; each factor lies in ⟨u, v⟩ (a₁² = vu, a₂a₁ = v·vu, a₂^{−1}a₁ = u^{−1}, a₁^{−1}a₂ = u, a₁^{−2} and a₁^{−1}a₂^{−1} are inverses of these). M_P is open, so it is the closure of ⟨u, v⟩. Being 2-generated, |M_P/Φ(M_P)| ≤ 4, and M_P maps onto the elementary abelian group M_P ∩ G₃ of order 4, so Φ(M_P) is that kernel. proj₁(u) = a₁ and proj₁(v) = a₂, so proj₁(M_P) = G_∞, and π₂∘proj₁: M_P ∩ G₃ → G₂ is an isomorphism (both have order 4). If proj₁(H) = G_∞, then H maps onto M_P ∩ G₃, so HΦ(M_P) = M_P and H = M_P. ∎

### 4.2 Mackey groups

For ergodic μ′ on {1,2}^ℤ the cocycle y ↦ a_{y₀} into the compact group G_∞ has a *Mackey range* H_∞(μ′): a closed subgroup, defined up to conjugacy, with a measurable φ such that φ(Sy)^{−1}a_{y₀}φ(y) ∈ H_∞(μ′) and the H_∞(μ′)-skew product is ergodic (standard; Lemma A.4 constructs one from finite levels). Put H_k := π_k(H_∞) ≤ G_k; together with π_k∘φ it is a Mackey range of the level-k cocycle (Lemma A.4). A character κ of G_∞ makes κ(a_{y₀}) a coboundary iff κ is trivial on H_∞(μ′) (Lemma A.5). With the three characters of G₂ this gives χ₁ ↔ M_{A1}, χ₂ ↔ M_{A2}, −1 ↔ M_P, so

  type 0 ⟺ H₂ = G₂ (⟺ H_∞ = G_∞, by Prop. 4.2(1)); A1 ⟺ H_∞ ≤ M_{A1}, H_∞ ⊄ Φ; A2 likewise; P ⟺ H_∞ ≤ M_P, ⊄ Φ; T ⟺ H_∞ ≤ Φ.

**Dictionary.** *(Proved in Appendix A, Theorem A.6; refereed after writing.)* Let μ′ be ergodic on {1,2}^ℤ and k ≥ 1. The ergodic components of L^k_fair(μ′) correspond bijectively to the H_k-orbits O on {1,2}^k. For the component λ_O belonging to O, the law j − 1 steps below μ′ along O, namely D^{k−j+1}λ_O (j = 1 is μ′ itself), is free iff |π_j(O)| = 2|π_{j−1}(O)|, and locked iff |π_j(O)| = |π_{j−1}(O)|. Recording F (free) or L (locked) for j = 1, …, k gives the *profile* of the orbit; |O| = 2^{number of F}, and profiles are invariant under conjugation in G_∞.

So a type-A1 law has all profiles beginning F L F F (its fair lift goes to type 0, written A1 → P → 0), F L F L (A1 → P → A), or F L L (A1 → T).

**Lemma 4.3 (graph lifts).** *(Refereed, with repairs.)* Let μ′ be ergodic and locked and choose H′ := H_∞(μ′) ≤ M_P. The two graph lifts of μ′ have Mackey ranges proj₁(H′) and proj₂(H′), up to conjugacy.

*Proof.* Let γ̃(y) = φ(Sy)^{−1}a_{y₀}φ(y) = (γ̃₁, γ̃₂) ∈ H′ with ergodic H′-extension. Let c(y) be the top digit of φ(y)(i, ·). Since a_{y₀} flips the top digit and γ̃ fixes it, c(Sy) = 3 − c(y), so c is a lock, and {x₀ = c(Δx)} is a graph lift μ^{(i)}. One base step of μ^{(i)} traverses a run of colour c(y) and length y₀, so its column cocycle over its run-start base (X, S, μ′) is the section of a_{y₀} at c(y). With ψ(y) the section of φ(y) at i, φ(Sy)γ̃(y) = a_{y₀}φ(y) restricted to the subtree under i reads ψ(Sy)γ̃_i(y) = (a_{y₀})|_{c(y)}ψ(y). So this cocycle is cohomologous to γ̃_i, which takes values in proj_i(H′), and its proj_i(H′)-extension is a factor of the ergodic H′-extension, hence ergodic. The Mackey range does not change on passing between a tower and its base. ∎

**Corollary 4.4.** *(Refereed.)* An ergodic law of type P has graph lifts of type 0 if and only if its Mackey range is exactly M_P.

*Proof.* By Lemma 4.3 and §4.2, a graph lift has type 0 iff proj₁(H′) = G_∞ (up to conjugacy), and by Prop. 4.2(2) this holds iff H′ = M_P. ∎

### 4.3 Five characters and an identity

Put r := a₁ and s := a₂a₁a₂^{−1}. Then M_{A2} = closure of ⟨r, s⟩ (from a₂² = s²r², a consequence of Lemma 4.1, with Schreier transversal {1, a₂}), and M_{A1} = closure of ⟨a₂, a₁², a₁a₂a₁^{−1}⟩. Define:

- κ₁ on G_∞: a₁ ↦ i, a₂ ↦ −1 (values ±1 on M_{A1});
- ν_r, ν_s on M_{A2}: (r, s) ↦ (+1, −1) and (−1, +1); N_r := ker ν_r, N_s := ker ν_s = a₂N_ra₂^{−1};
- τ^{(2)}, τ^{(1)} on M_{A1}: (a₂, a₁², a₁a₂a₁^{−1}) ↦ (−1, −1, +1) and (+1, −1, −1).

*(Computed, `check_column_group.py`.)* Each is a well-defined homomorphism. κ₁, ν_r and ν_s factor through level 4 (not level 3), and τ^{(1)}, τ^{(2)} factor through level 3. Let L := proj₁^{−1}(M_{A1}) ∩ M_P = closure of ⟨v, u², uvu^{−1}⟩, with v = (a₂, r), u² = (a₁², s²r²), uvu^{−1} = (a₁a₂a₁^{−1}, s). Then proj₂(L) ⊆ M_{A2}, and on L

  (κ₁∘proj₁)·(ν_r∘proj₂) = τ^{(2)}∘proj₁,  (κ₁∘proj₁)·(ν_s∘proj₂) = τ^{(1)}∘proj₁.  (4.1)

| generator of L | κ₁(proj₁) | ν_r(proj₂) | ν_s(proj₂) | τ^{(2)}(proj₁) | τ^{(1)}(proj₁) |
|---|---|---|---|---|---|
| v = (a₂, r) | −1 | +1 | −1 | −1 | +1 |
| u² = (a₁², s²r²) | −1 | +1 | +1 | −1 | −1 |
| uvu^{−1} = (a₁a₂a₁^{−1}, s) | −1 | −1 | +1 | +1 | −1 |

*(Refereed; computed.)* (4.1) holds on the generators (table) and hence on L. Since every factor is pulled back from level 5, the check on all 4096 elements of the image of L at level 6 in `check_column_group.py` is a complete proof.

Three finite facts, checked over all subgroups (`check_column_group.py`, refereed):
- **(F1)** every type-A1 subgroup of G₄ (contained in M_{A1}, not in Φ) whose orbits all have profile FLFL lies in ker κ₁;
- **(F2)** every type-A2 subgroup of G₄ whose orbits all have profile FLFL lies in N_r or N_s;
- **(F3)** every type-A1 subgroup of G₃ contained in ker τ^{(1)} or ker τ^{(2)} has all profiles FLL.

Since κ₁, ν_r, ν_s factor through level 4 and τ^{(i)} through level 3, (F1)–(F3) hold for closed subgroups of G_∞.

### 4.4 The dichotomy

**Theorem 4.5 (A1 → P dichotomy).** *(Refereed, with repairs: retitled as a dichotomy; characters taken from finite levels; type P of Dμ″ from Prop. 0.1. The proof rests on the Dictionary, Appendix A, refereed after writing; the conjugacy remark at the end of the proof was repaired then.)* Let μ″ be an ergodic law of type A1 on {1,2}^ℤ whose derivative is again a law on {1,2}^ℤ. If L_fair(μ″) has type P, then the graph lifts of L_fair(μ″) or the graph lifts of L_fair(C_*μ″) have type 0.

*Proof.* μ″ is free. If Dμ″ were free, Prop. 0.1(1) would give type(μ″) ∈ {0, P, T}; so Dμ″ is locked with the free lift μ″, i.e. of type P. Its two graph lifts are μ″ and C_*μ″ [IG, Lemma 2.1], of types A1 and A2. Let H := H_∞(Dμ″) ≤ M_P. By Lemma 4.3 (labelling the subtrees suitably) proj₁H and proj₂H are Mackey ranges of μ″ and C_*μ″. M_{A1} is normal, so proj₁H ≤ M_{A1} and H ≤ L; hence proj₂H ≤ M_{A2}. L_fair(C_*μ″) has type P (A2 → P). Suppose that neither L_fair(μ″) nor L_fair(C_*μ″) has graph lifts of type 0. Then, by the Dictionary at level 4 (μ″ is free, L_fair(μ″) is locked, the graph lifts of L_fair(μ″) are free of type A1 or A2 by Prop. 0.1(2), type 0 being excluded by hypothesis, and their lifts are locked by Prop. 0.1(1)), all orbits of proj₁H and of proj₂H have profile FLFL (Theorem A.6(2) identifies the laws along each orbit as ergodic lifts of μ″, respectively C_*μ″). By (F1), κ₁ is trivial on proj₁H; by (F2), proj₂H ≤ N_r or N_s. By (4.1), proj₁H ≤ ker τ^{(2)} or ker τ^{(1)}, and by (F3) all its level-3 profiles are FLL. But the level-3 profiles of π₃(proj₁H) are the length-3 prefixes of its level-4 profiles (π₃ maps π₄(proj₁H)-orbits onto π₃(proj₁H)-orbits), which are FLF. Contradiction. (Equivalently: by the Dictionary at level 3, L_fair(μ″) has a locked lift, so it has type T by Prop. 0.1(2), not P.) The conjugacy ambiguity is harmless: if (H, φ) is a Mackey pair, so is (gHg^{−1}, φg^{−1}) (Lemma A.3), so all statements above are made for proj₁H and proj₂H themselves, and profiles are conjugation invariant (Theorem A.6). Both identities in (4.1) are needed because (F2) does not say which of N_r, N_s (exchanged by conjugation with a₂) contains proj₂H. ∎

*Added in version 1.4.* A direct proof without the Dictionary, and without the hypothesis on the derivative of μ″, is [FL, Lemma 2].

The theorem is not specific to X: it holds for every ergodic A1 law whose derivative is over {1,2}. On X it gives the following.

**Corollary 4.6.** *(Refereed; conditional on its hypothesis. Uses the Dictionary, Appendix A, only through Theorem 4.5.)* Suppose that no ergodic law ≠ ν on X has type 0 (equivalently, no ergodic ξ ≠ ν on X has Dξ and D²ξ free). Then no ergodic law of type A1 on X has a fair lift of type P: every A1 law on X goes to T.

*Proof.* The two forms of the hypothesis are equivalent: if μ ≠ ν on X has type 0, then ξ := L_fair(L_fair(μ)) is ergodic with Dξ and D²ξ = μ free, and ξ ≠ ν; conversely, if Dξ and D²ξ are free then D²ξ has type 0, and D²ξ = ν would force ξ = ν (ν would be ergodic and free, with ν as its only lift). Now a graph lift of L_fair(μ″) or of L_fair(C_*μ″) is a law on X with second derivative μ″ or C_*μ″, which is of type A1 or A2, hence ≠ ν. Apply Theorem 4.5. ∎

The hypothesis of Corollary 4.6 is implied by unique ergodicity of X; we do not know whether it is weaker. By Theorem 3.4, ν's own decomposition gives no mass to type-0 laws other than ν, but every law that would violate the hypothesis is ν-singular (Theorem 3.3), so Theorem 3.4 says nothing about it.

*Added in version 1.4.* Without the hypothesis, A1 → T holds for almost every component of ν if ν is not ergodic [FL, Theorem A(a)]. A balance of masses then shows that in this case the components invariant under C have mass at most 27/67 [FL, Theorem A(b)].

**Proposition 4.7 (Mackey index of ν's components).** *(Refereed after writing; rests on the Dictionary, Appendix A, and on Theorem 3.4.)* For ρ-a.e. ergodic component η ≠ ν of ν, [G_∞ : H_∞(η)] = ∞.

*Proof.* G_k is transitive on {1,2}^k: a₁ moves the top digit, and the stabiliser M_P of the top digit maps onto G_∞ under proj₁ (Prop. 4.2(2)), so induction on k applies. Hence every H_k-orbit has at least |H_k|·2^k/|G_k| points, and the number N_k of H_k-orbits satisfies N_k ≤ [G_k : H_k] ≤ [G_∞ : H_∞(η)]. By the Dictionary, N_k is also the number of ergodic components of L^k_fair(η). Take η in the ρ-full set of Theorem 3.4 and an H_k-orbit O. If its profile had F at two consecutive positions j, j + 1 (1 ≤ j ≤ k − 1), the law ξ := D^{k−j+1}λ_O, j − 1 steps below η, would be free with a free lift, hence of type 0 by Prop. 0.1(1); it is an ergodic law on X with D^{j−1}ξ = η, and ξ ≠ ν because D^{j−1}ν = ν ≠ η. Theorem 3.4 excludes this. So no profile contains FF, each has at most ⌈k/2⌉ letters F, |O| ≤ 2^{⌈k/2⌉}, and N_k ≥ 2^k/2^{⌈k/2⌉} = 2^{⌊k/2⌋}. Hence [G_∞ : H_∞(η)] ≥ 2^{⌊k/2⌋} for every k. ∎

---

## 5. What this note does not do

- **No progress on the density.** Nothing here bounds the frequency of 2s in K or in any law on X. Theorem 1.4 restates Keane's question for the explicit sequence Z, and Theorem 1.6 shows that the universal four-letter statement is exactly as strong as universal letter balance; I is invertible, so the reformulation gives no reason to expect the new form to be easier.
- **ν_sym's ergodicity is not decided.** Theorems 3.3–3.5 constrain what a nonergodic ν_sym or a second ergodic measure would look like. They prove neither that ν_sym is ergodic nor that X is uniquely ergodic (Dekking's conjecture on invariant measures).
- **The Dictionary was refereed after writing.** Theorem 4.5, Corollary 4.6 and Proposition 4.7 use it; §§1–3, Lemma 4.3 and Corollary 4.4 do not.
- **The dichotomy runs in one direction.** Theorem 4.5 excludes no law of type 0 and decides none of the cases "type P over A1, A2 or T". Corollary 4.6 is a consequence of the hypothesis it assumes, not a step towards it.
- **No statement about K's genericity.** Even unique ergodicity of X would give Keane's answer only because every prefix limit of K lives on X; none of the results here is about how K samples the hull.

## 6. Computations

All scripts use only the Python standard library; they are in `code/`, and `./check.sh` compares each output with the stored file in `expected/`.

- `check_involution.py`: random admissible block data (3000 strings): Prop. 1.1, both identities of Prop. 1.2, the physical-window bound, IR = CRI and IC = CI; the hierarchy K ← K ← K with 40,000 blocks: the derivatives of Z, the exact formula (1.2), the bound (1.3) (observed maximum 1); Lemma 1.5 exactly on 2000 random cyclic words, and up to boundary terms on prefixes of K and Z; Remark 1.7.
- `check_reversal.py`: the length-4 reversal space of stationary CR-invariant laws (the remark after Lemma 1.5), by exact linear algebra.
- `check_transfer.py`: exact word tables of ν (from the cell recursion) and their agreement with Dekking's formula on all words of length ≤ 12; Prop. 2.1, the exact cell total variation, (2.1) for s ≤ 5 and (2.2) for n ≤ 2 on five symmetric periodic laws (a test of the algebraic identities; periodic laws are not on X); the failure of (2.2) for a non-symmetric derivative; the growth of l^t(1).
- `check_adic.py`: the carry rule against K's self-reading tower; ν's word tables against K's word frequencies (total variation 0.0002, 0.0007, 0.0013 at lengths 4, 8, 12 on 2^20 letters).
- `check_column_group.py`: |G_k| for k ≤ 6; Lemma 4.1 at levels 2–10; the finite inputs of Prop. 4.2; the five characters; (4.1) on all of L at level 6 and the generator table; (F1)–(F3). A sanity check of the Dictionary (not a proof): for random periodic base laws and k ≤ 6, the orbit profiles of the holonomy group equal the free/locked profiles of the actual lift tree.

## Appendix A. The Dictionary

*(Proved here; refereed after writing, with presentation repairs applied.)*

Throughout, Y := {1,2}^ℤ with the shift S, μ′ is an ergodic S-invariant probability on Y, and i, k ≥ 0 are integers. Digit strings w = (d₁, …, d_i) ∈ {1,2}^i are read from the top: d₁ is the colour one level below y. (In this appendix, as in §4.1, d_j denotes a colour, not a digit in {A, B, C} as in §3.1.) π_j denotes restriction to the first j digits, on {1,2}^i and on G_i. Since G_i acts by tree automorphisms, π_j(g·w) = π_j(g)·π_j(w). We write a_g for the action of a_g ∈ G_∞ (g ∈ {1,2}) on {1,2}^i, as in §4.1.

**Integration.** For z ∈ Y and c ∈ {1,2} let Int(z, c) ∈ Y be the sequence whose runs have lengths …, z_{−1}, z₀, z₁, … in order and alternate in colour, the run of length z₀ having colour c and starting at site 0. Thus Int(z, c) is the unique x with aligned derivative Δx = z, x₀ = c and a run start at 0. Put Ψ₀(y) := y and Ψ_i(y, (d₁, w″)) := Ψ_{i−1}(Int(y, d₁), w″): integrate i times, using colour d_j at the j-th step. Equivalently, by induction, Ψ_i(y, (w′, d)) = Int(Ψ_{i−1}(y, w′), d) for w′ ∈ {1,2}^{i−1}. Every site of Ψ_i(y, w) descends from exactly one letter of y, via the run structure at the intermediate levels. The sites descending from y₀ form an interval [0, r_i(y, w)) with 1 ≤ r_i ≤ 2^i, and r₀ ≡ 1.

**Lemma A.1.** S^{r_i(y,w)}Ψ_i(y, w) = Ψ_i(Sy, a_{y₀}·w). If w = (w′, d) with w′ ∈ {1,2}^{i−1}, then the last digit of a_{y₀}·w is d flipped r_{i−1}(y, w′) times.

*Proof.* Induction on i; i = 0 is trivial. Write w = (d₁, w″) and z₁ := Int(y, d₁). The letters z₁ at sites 0, …, y₀ − 1 are the run of length y₀, all equal to d₁, and the sites of Ψ_i(y, w) = Ψ_{i−1}(z₁, w″) that descend from y₀ are those that descend from these y₀ letters. Applying the induction hypothesis y₀ times to z₁ moves the origin past them and gives Ψ_{i−1}(S^{y₀}z₁, a_{d₁}^{y₀}w″). Since S^{y₀}z₁ = Int(Sy, 3 − d₁), this is Ψ_i(Sy, (3 − d₁, a_{d₁}^{y₀}w″)) = Ψ_i(Sy, a_{y₀}w), by the recursion of §4.1.

For the second claim write Ψ_i(y, w) = Int(z, d) with z := Ψ_{i−1}(y, w′). The sites descending from y₀ are the runs of Int(z, d) belonging to the letters z₀, …, z_{r−1}, where r := r_{i−1}(y, w′). Moving past them leaves the origin at the start of a run whose colour is d flipped r times. That colour is the letter at site 0 of Ψ_i(Sy, a_{y₀}w), which is the last digit of a_{y₀}w. ∎

**Lemma A.2 (towers).** Let V_i(y, w) := (Sy, a_{y₀}·w) on Y × {1,2}^i. For a finite V_i-invariant measure m on Y × {1,2}^i, let Tower_i(m) be the normalised image of {(y, w, h) : 0 ≤ h < r_i(y, w)}, carrying m ⊗ counting, under Γ_i(y, w, h) := S^hΨ_i(y, w).
1. Γ_i is injective with a Borel inverse on its image, which is Borel (the image of an injective Borel map is Borel, by Lusin–Souslin). Tower_i(m) is S-invariant, and it is ergodic iff m is.
2. L^i_fair(μ′) = Tower_i(μ′ ⊗ unif), where unif is the uniform law on {1,2}^i.
3. If i ≥ 1, then D Tower_i(m) = Tower_{i−1}(p_*m), where p(y, w) := (y, π_{i−1}w); note that p intertwines V_i and V_{i−1}, so p_*m is V_{i−1}-invariant.

*Proof.* (1) Given x = Γ_i(y, w, h), the aligned derivative Δx is Γ_{i−1}(y, π_{i−1}w, t), where t is the index, counted from the start of the column, of the level-0 run containing site 0. By induction Δx determines (y, π_{i−1}w, t). Then h is the sum of the first t letters of Ψ_{i−1}(y, π_{i−1}w), plus 1 if site 0 is the second letter of its run, which x shows. Finally the last digit of w is x_{−h}. Each step is Borel. Invariance and the ergodicity statement are the usual properties of a Kakutani tower, because S^{r_i}Ψ_i = Ψ_i∘V_i (Lemma A.1).
(2) By induction on i. Let λ := L^{i−1}_fair(μ′) = Tower_{i−1}(m) with m := μ′ ⊗ unif. By §0, L_fair(λ) is the normalised image of λ ⊗ unif(c), with heights 0 ≤ s < z₀, under (z, c, s) ↦ S^s Int(z, c). Write z = S^hΨ_{i−1}(y, w′) with 0 ≤ h < r_{i−1}(y, w′). Then Int(z, c) = S^{h*}Int(Ψ_{i−1}(y, w′), c*), where h* is the sum of the first h letters of Ψ_{i−1}(y, w′) and c* is c flipped h times. As (h, s) ranges over its domain, h* + s runs once over [0, r_i(y, (w′, c*))), and c* is uniform and independent of (y, w′). This is Tower_i(μ′ ⊗ unif).
(3) In the column over (y, w) with w = (w′, d), write Ψ_i(y, w) = Int(z, d) with z = Ψ_{i−1}(y, w′). The run starts in the column are the sites h = z₀ + ⋯ + z_{t−1}, for 0 ≤ t < r_{i−1}(y, w′), and Δ(S^hInt(z, d)) = S^tz. So Δ maps the run starts in the column over (y, w) bijectively onto the column over p(y, w), and the image of m ⊗ counting on run starts is p_*m ⊗ counting on the tower over p_*m. After normalisation this is D Tower_i(m). ∎

**Lemma A.3 (Mackey reductions at a finite level).** Let G be a finite group and α : Y → G measurable. There are a subgroup H ≤ G and a measurable φ : Y → G with α̃(y) := φ(Sy)^{−1}α(y)φ(y) ∈ H a.e., such that the skew product (y, h) ↦ (Sy, α̃(y)h) is ergodic for μ′ ⊗ counting on Y × H. If (H, φ) is such a pair and β : G → G′ is a homomorphism, then (β(H), β∘φ) is such a pair for β∘α.

*Proof.* The skew product V_α(y, g) = (Sy, α(y)g) on Y × G preserves μ′ ⊗ counting and commutes with right translations. For an invariant set E, y ↦ |E_y| is S-invariant, hence a.e. constant. So there are at most |G| disjoint invariant sets of positive measure, and the invariant σ-algebra has finitely many atoms; let E be one. Its right translates Eg are atoms, so each equals E or is disjoint from it (mod null sets). Let H := {h : Eh = E}. For a.e. y, E_y ≠ ∅, since {y : E_y ≠ ∅} is S-invariant and not null. For each of the finitely many g ∉ H the set E ∩ Eg is null, and for each h ∈ H the sets E and Eh agree up to a null set. So, for a.e. y: E_yh = E_y for h ∈ H, and E_y ∩ E_yg = ∅ for g ∉ H. For such y and g₀ ∈ E_y, g₀g ∈ E_y forces g₀g ∈ E_y ∩ E_yg, hence g ∈ H; so E_y = g₀H. Let φ(y) be the least element of E_y in a fixed order of G. Then E_{Sy} = α(y)E_y gives φ(Sy)H = α(y)φ(y)H, that is, α̃(y) ∈ H. The map (y, h) ↦ (y, φ(y)h) carries the α̃-skew product on Y × H onto (E, V_α), which is ergodic. For the second claim, (y, h) ↦ (y, β(h)) maps the ergodic H-skew product onto the β(α̃)-skew product on Y × β(H), and it carries μ′ ⊗ counting to a multiple of μ′ ⊗ counting (the fibres of H → β(H) have equal size). A factor of an ergodic system is ergodic. Finally, if (H, φ) is a pair for α and g ∈ G, then (gHg^{−1}, φg^{−1}) is again a pair: (φg^{−1})(Sy)^{−1}α(y)(φg^{−1})(y) = g α̃(y) g^{−1} ∈ gHg^{−1}, and (y, h) ↦ (y, ghg^{−1}) conjugates the two skew products. The sets E_O of Theorem A.6 built from (gHg^{−1}, φg^{−1}) and the orbit gO coincide with those built from (H, φ) and O, since φ(y)g^{−1}·gO = φ(y)O. ∎

**Lemma A.4 (the profinite level).** For the cocycle α_∞(y) = a_{y₀} into G_∞ = lim← G_k there are a closed H_∞ ≤ G_∞ and a measurable φ_∞ : Y → G_∞ with φ_∞(Sy)^{−1}a_{y₀}φ_∞(y) ∈ H_∞ and the H_∞-skew product ergodic for μ′ ⊗ Haar. For any such pair and every k, (π_k(H_∞), π_k∘φ_∞) is a pair as in Lemma A.3 for π_k∘α_∞.

*Proof.* Let p_k(y, g) := (y, π_kg) from Y × G_{k+1} to Y × G_k. It intertwines the skew products, so it maps atoms of the invariant σ-algebra at level k + 1 onto invariant ergodic sets at level k, that is, onto atoms. Choose atoms E^{(k)} with p_k(E^{(k+1)}) = E^{(k)}. Given E^{(k)}, the preimage p_k^{−1}(E^{(k)}) is invariant and not null, so it contains an atom, whose image is an atom inside E^{(k)} and hence equal to it. By the proof of Lemma A.3, E^{(k)}_y is a left coset of a subgroup H^{(k)}, and p_k(E^{(k+1)}) = E^{(k)} gives π_k(H^{(k+1)}) = H^{(k)}. Let φ_∞(y) be the element of lim← E^{(k)}_y obtained by taking at each level the least element over the previous choice; it is measurable. Put H_∞ := lim← H^{(k)}. Then φ_∞(Sy)^{−1}a_{y₀}φ_∞(y) has image in H^{(k)} at every level, so it lies in H_∞. If F is an invariant L² function for the H_∞-skew product, then its conditional expectation on the σ-algebra of (y, π_kh) is invariant (that σ-algebra is invariant). Via the conjugacy (y, h) ↦ (y, π_kφ_∞(y)h) from Y × H^{(k)} onto E^{(k)}, which holds because π_kφ_∞(y) ∈ E^{(k)}_y = π_kφ_∞(y)H^{(k)}, it is an invariant function for the ergodic level-k system on E^{(k)}, and so constant. (All set equalities above hold off one null set of y, chosen once for the countably many levels.) By martingale convergence F is constant. The last claim follows as in Lemma A.3, with Haar measure in place of counting measure. ∎

**Lemma A.5 (characters).** Let (H, φ) be a pair as in Lemma A.3 or A.4 for a cocycle α, and let κ be a continuous homomorphism from the ambient group to the unit circle. Then κ∘α is a measurable coboundary g∘S/g (with |g| = 1) iff κ is trivial on H.

*Proof.* If κ|_H = 1, then κ(α(y)) = κ(φ(Sy))/κ(φ(y)). Conversely, suppose κ(α(y)) = g(Sy)/g(y), and put g̃ := g/κ∘φ. Then κ(α̃) = g̃∘S/g̃, and F(y, h) := κ(h)/g̃(y) is invariant under the α̃-skew product, hence a.e. constant. So κ is constant on H (Haar-a.e., hence everywhere by continuity), that is, κ|_H = 1. For a ±1-valued κ, as in the definition of G(μ) in §0, a circle-valued solution g gives a ±1-valued one: g² is invariant, hence a constant c, and g/√c takes values ±1. ∎

For the cocycle y ↦ a_{y₀}, Lemma A.5 with the three characters of G₂ gives the type criterion of §4.2, and Lemma A.4 makes H_k := π_k(H_∞) a legitimate choice at level k. The Dictionary below holds for every pair (H, φ) at level k, so it does not depend on the choice.

**Theorem A.6 (Dictionary).** Let k ≥ 1, and let (H, φ) be a pair as in Lemma A.3 for α(y) := π_k(a_{y₀}) ∈ G_k. For an H-orbit O ⊆ {1,2}^k and 0 ≤ i ≤ k put O_i := π_i(O) and

  E^{(i)}_O := {(y, π_i(φ(y))·u) : u ∈ O_i} ⊆ Y × {1,2}^i,  λ^{(i)}_O := Tower_i(μ′ ⊗ counting on E^{(i)}_O).

1. The sets E^{(k)}_O partition Y × {1,2}^k and are V_k-invariant and V_k-ergodic. The laws λ_O := λ^{(k)}_O are ergodic and pairwise mutually singular, and L^k_fair(μ′) is a convex combination of them with positive weights. They are therefore the ergodic components of L^k_fair(μ′), and they correspond bijectively to the H-orbits.
2. D^{k−i}λ_O = λ^{(i)}_O for 0 ≤ i ≤ k. In particular λ^{(0)}_O = μ′.
3. For 1 ≤ j ≤ k, the law D^{k−j+1}λ_O = λ^{(j−1)}_O (j − 1 steps below μ′) is free if |O_j| = 2|O_{j−1}|, and locked if |O_j| = |O_{j−1}|. One of the two cases always holds, and a law is not both free and locked, so these are equivalences: λ^{(j−1)}_O is free iff |O_j| = 2|O_{j−1}|, and locked iff |O_j| = |O_{j−1}|.

Consequently |O| = 2^{f}, where f is the number of F in the profile. Replacing (H, O) by (gHg^{−1}, gO) does not change the profile, because |π_j(gO)| = |π_j(O)|.

*Proof.* (1) V_k(y, φ(y)u) = (Sy, α(y)φ(y)u) = (Sy, φ(Sy)·α̃(y)u), and α̃(y)u ∈ O, so E^{(k)}_O is invariant. The sets E^{(k)}_O partition Y × {1,2}^k because φ(y) is a bijection and the orbits partition {1,2}^k. Fix u₀ ∈ O. The map (y, h) ↦ (y, φ(y)hu₀) intertwines the ergodic α̃-skew product on Y × H with V_k on E^{(k)}_O, because φ(Sy)α̃(y)hu₀ = α(y)φ(y)hu₀. It carries μ′ ⊗ counting to |Stab_H(u₀)| times μ′ ⊗ counting on E^{(k)}_O. So E^{(k)}_O is ergodic, and λ_O is ergodic by Lemma A.2(1). Since Γ_k is injective with a Borel inverse, the images of the disjoint towers over the sets E^{(k)}_O are disjoint Borel sets, so the λ_O are mutually singular. Finally μ′ ⊗ unif = 2^{−k} Σ_O (μ′ ⊗ counting on E^{(k)}_O), and Lemma A.2(2) gives L^k_fair(μ′) = Σ_O c_Oλ_O with c_O > 0. By uniqueness of the ergodic decomposition these are the ergodic components.
(2) The map (y, w) ↦ (y, π_i w) intertwines V_k and V_i and maps E^{(k)}_O onto E^{(i)}_O, since π_i(φ(y)u) = π_i(φ(y))π_i(u). Let 1 ≤ i ≤ k. Over each point (y, v) of E^{(i−1)}_O, the number of points of E^{(i)}_O is the number of u ∈ O_i with π_{i−1}(u) = π_{i−1}(φ(y))^{−1}v. This is |O_i|/|O_{i−1}|: O_i → O_{i−1} is an equivariant surjection between transitive π_i(H)-sets, so its fibres have equal size. So p_*(counting on E^{(i)}_O) = (|O_i|/|O_{i−1}|)·(counting on E^{(i−1)}_O), and Lemma A.2(3) gives Dλ^{(i)}_O = λ^{(i−1)}_O. The same fibre count, from level k down to level i, shows that the image of μ′ ⊗ counting on E^{(k)}_O is a constant multiple of μ′ ⊗ counting on E^{(i)}_O; so E^{(i)}_O is V_i-invariant and V_i-ergodic, as a factor of the ergodic E^{(k)}_O. Iterate from i = k. Consequently each λ^{(i)}_O is an ergodic law with D^iλ^{(i)}_O = μ′, and it is the component λ_{O_i} for the level-i pair (π_i(H), π_i∘φ) (Lemma A.3), hence an ergodic component of L^i_fair(μ′) and an ergodic i-fold lift of μ′. For i = 0, E^{(0)}_O = Y × {∅} and r₀ = 1, so λ^{(0)}_O = μ′.
(3) Put ξ := λ^{(j−1)}_O and ϑ := |O_j|/|O_{j−1}|. Over each point of E^{(j−1)}_O the fibre of E^{(j)}_O consists of ϑ of the two possible last digits, so ϑ ∈ {1, 2}. Recall from Lemma A.1 that V_j flips the last digit r_{j−1}(y, w′) times, where (y, w′) is the image point in E^{(j−1)}_O.

If ϑ = 1, the last digit is a function f(y, w′) on E^{(j−1)}_O. Invariance of E^{(j)}_O gives f(V_{j−1}(y, w′)) = f(y, w′) flipped r_{j−1}(y, w′) times. Define ℓ(Γ_{j−1}(y, w′, h)) := f(y, w′) flipped h times. Then ℓ∘S = 3 − ℓ holds inside each column, and also from the top of a column to the base of the next, by Lemma A.1 and the identity just stated. So ℓ is a lock and ξ is locked.

If ϑ = 2, suppose ξ has a lock ℓ, and put g(y, w′) := ℓ(Ψ_{j−1}(y, w′)). Since ℓ flips at every step, g(V_{j−1}(y, w′)) = g(y, w′) flipped r_{j−1}(y, w′) times. The last digit d flips the same number of times under V_j, so F(y, (w′, d)) := 1[d = g(y, w′)] is V_j-invariant on E^{(j)}_O. It is therefore a.e. constant. But every fibre contains both values of d, so F takes the values 0 and 1 on sets of equal positive measure, a contradiction. Hence ξ is free.

The formula |O| = 2^f follows from |O₀| = 1 and |O_j|/|O_{j−1}| ∈ {1, 2}. Finally, π_j(gO) = π_j(g)π_j(O), and π_j(g) is a bijection. ∎

*Remarks.* (i) Nothing in the proof uses X: μ′ is any ergodic law on {1,2}^ℤ. (ii) The proof is the one sketched in an earlier unpublished note, with the tower identity (Lemmas A.1–A.2), the finite-level reduction (Lemmas A.3–A.4) and the lock argument in part 3 written out.

---

## References

- [IG] J. Paglino, *An information gap for the symmetric Kolakoski-type measure, and the exact rate of reverse branch entropy*, kolakoski-results, [results/entropy/information-gap](../../entropy/information-gap/NOTE.md). Used: §1 (definitions, F1, F2), Lemmas 2.1–2.3, Theorem 2.5, Theorem A(1).
- [FL] J. Paglino, *If Dekking's law is not ergodic, its balanced components have mass at most 27/67*, kolakoski-results, [results/structure/free-levels](../free-levels/NOTE.md).
- [PL] J. Paglino, *Parity lock is equivalent to morphicity for the Kolakoski word*, kolakoski-results, [results/structure/parity-lock-morphicity](../parity-lock-morphicity/NOTE.md). Lemma 1 (stated there for the hull of K).
- [AL] L. Arola-Fernández, L. Lacasa, *Irreversibility of symbolic time series: a cautionary tale*, arXiv:2303.11868; Phys. Rev. E 108 (2023), 014201, doi:10.1103/PhysRevE.108.014201.
- [CH] J. Cassaigne, R. Henry, *The complexity of smooth words over binary alphabets*, arXiv:2603.10733 (preprint). Prop. 1.10, Thm. 1.21, Cor. 1.22, Cor. 1.38.
- [De95] F. M. Dekking, *What is the long range order in the Kolakoski sequence?*, Report 95-100, TU Delft, 1995; published in *The Mathematics of Long-Range Aperiodic Order* (NATO ASI C 489), Kluwer, 1997, 115–125. The measure μ and its shift, mirror and reversal invariance (p. 8 of the report) and the conjecture that it is the unique invariant measure (p. 9).
- [JLLP] C. Josserand, M. Le Berre, T. Lehner, Y. Pomeau, *Turbulence: does energy cascade exist?*, arXiv:1610.00455; J. Stat. Phys., doi:10.1007/s10955-016-1642-5. Eq. (4), citing Y. Pomeau, *Symétrie des fluctuations dans le renversement du temps*, J. Physique 43 (1982), 859.
- [Mac] N. MacAulay, *Group theory of the Kolakoski sequence*, arXiv:2605.14234 (preprint). Definition 5 and the order table in §3.4.
- [MWW] A. C. Mitchell, J. J. Walton, M. F. Whittaker, *Self-similarity and chain mixing of the full Kolakoski shift*, arXiv:2611.06878 (preprint). §1, Lemma 2.3, Proposition 3.1, §3.2.
- [O] R. Oldenburger, *Exponent trajectories in symbolic dynamics*, Trans. Amer. Math. Soc. 46 (1939), 453–466. Theorem 2.
- V. Chvátal, *Notes on the Kolakoski sequence*, DIMACS Technical Report 93-84, 1993 (uniform frequency bounds over all smooth words; his Conjecture 1 implies the universal balance statement of Theorem 1.6).
- M. S. Keane, *Ergodic theory and subshifts of finite type*, in *Ergodic Theory, Symbolic Dynamics and Hyperbolic Spaces*, Oxford Univ. Press, 1991, 35–70 (the density question).
- W. Kolakoski, Problem 5304: Self generating runs, Amer. Math. Monthly 72 (1965), 674.
