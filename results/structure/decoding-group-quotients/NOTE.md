# Finite 2-quotients of the run-length decoding group: the exact level

**Author:** Johnny Paglino

**Abstract.** Let G be the group of binary tree automorphisms that drives iterated run-length decoding over {1,2}, and let S_n be the subgroup of elements that act trivially on strings of length n. The subgroups S_n are the analogue of congruence subgroups. G does not have the congruence subgroup property, since it has finite quotients that no S_n detects. We show that for quotients of 2-power order the property holds, with a sharp bound on the level in terms of the index. We prove that every normal subgroup of G of index 2^k contains S_{2k}, and already S_{2k−2} if the quotient is not cyclic. Both levels are attained for every k (k ≥ 2 in the second case). For k ≥ 2 we list all quotients that attain them: cyclic groups, and the products of a cyclic group of order 2^{k−1} with a group of order 2 that inverts, fixes or twists it. All other normal subgroups of index 2^k, k ≥ 2, contain S_{2k−3}, and this is attained for every k ≥ 3. The statements are purely algebraic. They say nothing about the density of the Kolakoski sequence or about Dekking's conjecture that every smooth word occurs in it.

**Status.** Proved. One input is quoted: the easy half of a computation in our note on the group [GS, §2.3]; it is used only where the quotient of the level-one stabiliser is not cyclic, and in Corollary C. An independent blind referee rebuilt every step and found no gap. The referee's repairs are applied. A second independent referee read the complete note, including the passages that the first referee had added. `check.sh` tests the statements for k ≤ 5; no proof depends on it.

**Disclosure.** This result was discovered with AI research tools, directed by the author. The proof was checked by independent AI referees.

---

## 1. Setting and results

**The group** (notation of [GS, §0]; the group and its level quotients are MacAulay's [Mac]). Products compose right to left. Let s flip the first bit of a binary string, and let P = ⟨s, x | s² = 1⟩, y = sxs, A = sx, B = sx². The subgroup E = ⟨x, y⟩ ≤ P is free on x, y and has index 2. Let φ₀, φ₁: E → P be the substitutions

φ₀: (x, y) ↦ (A, B), φ₁: (x, y) ↦ (B, A).

A word w ∈ E fixes the first bit and acts on the rest of the string by its two *sections*: by φ₀(w) after the bit 0 and by φ₁(w) after the bit 1. This defines an action of P on the binary tree. Here A and B are the two letter maps: A flips the first bit b and then applies A or B to the rest, according to b = 0 or 1; B does the same with A² or B². Let S̃_n be the set of words of P that act trivially on strings of length n, and R = ∩S̃_n. Then

G = P/R, S_n = S̃_n/R, H = S₁ = ⟨x, y⟩ (index 2), S₀ = G.

The *depth* of a normal subgroup M of G of 2-power index is the least n with S_n ⊆ M. That such an n exists is part of the results. For w ∈ E let (i, j) be its exponent sums on x and y. For w ∈ P let χ(w) be its x-exponent sum. So χ = i + j on E, χ(s) = 0, χ(A) = 1 and χ(B) = 2.

**Theorem A.** Let T be a quotient of H of order 2^k, k ≥ 0, with kernel M_H.
- (a) If T is cyclic, then S_{2k+1} ⊆ M_H.
- (b) If T is not cyclic, then S_{2k−1} ⊆ M_H.

Both are sharp: (a) for every k ≥ 1, (b) for every k ≥ 2.

**Theorem B.** Let M be a normal subgroup of G of index 2^k, k ≥ 1.
- (a) *Cyclic quotient.* For k = 1 there are three M, of depths 1 (M = H), 2 and 2. For k ≥ 2 there are exactly two M with G/M cyclic, and both have depth exactly 2k.
- (b) *Noncyclic quotient* (so k ≥ 2). Then M ≤ H. If H/M is cyclic, the depth is exactly 2k − 2. If H/M is not cyclic, the depth is at most 2k − 3, and this is attained for every k ≥ 3.
- (c) *The extremal list.* The M in (b) with H/M cyclic are the kernels of the maps G → C_{2^{k−1}} ⋊ C₂ that send s to the generator of C₂ and x to a generator of C_{2^{k−1}}, on which s acts by u ↦ u^c with c² ≡ 1 mod 2^{k−1}. There is one M for each such c, that is, 1, 2 or 4 of them for k = 2, k = 3, k ≥ 4. The quotients are C₂ × C₂ for k = 2; C₂ × C₄ and the dihedral group for k = 3; and C₂ × C_{2^{k−1}}, the dihedral, the semidihedral and the modular group of order 2^k for k ≥ 4.

So the largest depth is 2k over all normal M of index 2^k, and 2k − 2 over those with noncyclic quotient. Theorem B(a), the case of cyclic H/M in (b), and (c) use no quoted input. Only the bound 2k − 3 and Corollary C do.

**Corollary C.** Let W = ∪W_d with W₀ = 1 and W_{d+1} = {w ∈ E : φ₀(w), φ₁(w) ∈ W_d}. These are the words whose triviality follows by finitely many formal expansions; W ⊆ R. Every normal subgroup of P/W of index 2^k contains the image of S̃_{2k}. So P/W and G have the same finite 2-quotients, and G is the largest residually-2 quotient of P/W.

**Which group.** G is the abstract group, and M is any normal subgroup of index 2^k. Other finite quotients need not factor through a level: χ mod 3 does not [GS, Remark 2.4]. The same statements hold for the closure Ḡ of G in the automorphism group of the tree (and Theorem A for the closure of H, by the same argument). Ḡ is a topologically finitely generated pro-2 group, so its finite-index subgroups are open (a theorem of Serre, see [DDMS, Theorem 1.17]) and have 2-power index, and M̄ ↦ M̄ ∩ G is a depth-preserving bijection from its open normal subgroups to the normal subgroups of G that contain some S_n. By Theorem B, Ḡ is the pro-2 completion of G.

## 2. Exponent sums and squares

**Lemma 1.** Let u ∈ E have χ(u) even. Then φ₀(u), φ₁(u) ∈ E, and their exponent vectors add up to (3χ(u)/2)·(1, 1).  (1)

*Proof.* A and B each contain one s, so φ₀(u) and φ₁(u) contain an even number of s's and lie in E. The words with χ even form a subgroup E₊ of index 2 in E, generated by x², xy, yx. Both sides of (1) are homomorphisms on E₊, and on the generators, with sxs = y:

| u | φ₀(u) | φ₁(u) | sum of the vectors |
|---|---|---|---|
| x² | AA = yx | BB = y²x² | (1,1) + (2,2) |
| xy | AB = yx² | BA = y²x | (2,1) + (1,2) |
| yx | BA = y²x | AB = yx² | (1,2) + (2,1) |

Each sum is (3, 3), and χ = 2. ∎

If w ∈ S̃_n with n ≥ 1, then w ∈ E and φ₀(w), φ₁(w) ∈ S̃_{n−1}. If n ≥ 2, the sections also fix a bit. Since A and B flip the first bit, χ(w) is even and w ∈ E₊.

**Lemma 2 (divisibility).** (a) If w ∈ S̃_n, n ≥ 0, then 2^{⌊n/2⌋} divides χ(w). (b) If w ∈ S̃_n, n ≥ 1, then 2^{⌊(n−1)/2⌋} divides i and j.

*Proof.* For n = 0, 1 part (a) is empty. We alternate.
- *(b) at n from (a) at n − 1.* χ(φ₀(w)) = i + 2j and χ(φ₁(w)) = 2i + j are divisible by 2^{⌊(n−1)/2⌋}. The determinant is −3, so 3i and 3j are integer combinations of the two numbers.
- *(a) at n ≥ 2 from (b) at n − 1.* By (1), 3χ(w)/2 is the sum of the x-exponents of the two sections. So it is divisible by 2^{⌊(n−2)/2⌋}, and χ(w) by 2^{⌊n/2⌋}. ∎

Part (a) is MacAulay's [Mac, Definition 10, Theorems 1–2]. By (b), a word in R has i = j = 0, that is,

R ⊆ E′.  (2)

So i, j are well defined on H, and χ on G.

**Lemma 3 (squares).** If g ∈ S̃_n then g² ∈ S̃_{n+2}. Hence x^{2^m} ∈ S̃_{2m+1} and (xy)^{2^m} ∈ S̃_{2m+2} for all m ≥ 0.

*Proof.* Let n = 0. The two sections of any g ∈ P flip the first bit equally: this holds for s (trivial sections) and for x (sections A, B), and it passes to products and inverses. So g² fixes the first bit, and each of its sections is a product of two elements with equal flips, so it fixes the next bit. For general n apply this to the sections of g at depth n; the sections of g² there are their squares. Finally x ∈ S̃₁, and xy ∈ S̃₂ because its sections yx², y²x lie in E. ∎

**Lemma 4 (cyclic images).** Let κ: E → C be a homomorphism onto a cyclic group of order 2^m. (a) κ(S̃_{2m+1}) = 1. (b) If m ≥ 1 and κ(x), κ(y) both generate C, then κ(S̃_{2m}) = 1.

*Proof.* (a) By Lemma 2(b), 2^m divides i and j. (b) Write κ(y) = κ(x)^c with c odd. Then κ(w) = κ(x)^{(i+j)+(c−1)j}. For w ∈ S̃_{2m}, 2^m divides i + j, 2^{m−1} divides j, and c − 1 is even. ∎

## 3. Theorem B, the parts with cyclic images

Let Q = G/M have order 2^k and let T be the image of H.

**If M is not contained in H, then Q is cyclic.** In that case MH = G, so T = Q is generated by the images of x and y. They are conjugate under s, so they agree in Q/Φ(Q), where Φ is the Frattini subgroup. So Q/Φ(Q) is cyclic, and so is Q.

**Cyclic Q.** Then x and y have the same image ξ, and s has an image σ with σ² = 1.
- *k = 1.* The three nontrivial choices of (σ, ξ) are H, of depth 1, and two maps with ξ ≠ 1. The latter are χ mod 2 on H, so they kill S₂ by Lemma 2(a), and x ∈ S₁ is not in the kernel. So the depth is 2.
- *k ≥ 2.* Here σ ∈ Φ(Q), so ξ generates Q, and σ is 1 or the unique involution. Both maps exist: (s, x) ↦ (σ, ξ) is defined on P, equals ξ^χ on E, and so kills R by (2). This gives two kernels M. By Lemma 2(a), ξ^χ kills S_{2k}. By Lemma 3, x^{2^{k−1}} ∈ S_{2k−1}, and it is not in M. So the depth is exactly 2k. This proves (a).

**Noncyclic Q, cyclic T.** Now M ≤ H, T = H/M has order 2^{k−1}, and k ≥ 2. The images of x and y are conjugate in Q, so they have equal order and each generates T. Lemma 4(b) with m = k − 1 gives S_{2k−2} ⊆ M. By Lemma 3, x^{2^{k−2}} ∈ S_{2k−3}, and it is not in M because x has order 2^{k−1} in T. So the depth is exactly 2k − 2.

**The list.** In the last case let ξ be the image of x and ξ^c that of y. Conjugation by s swaps x and y, so c² ≡ 1 mod 2^{k−1}, and M is determined by c. As s ∉ H and s² = 1, Q = T ⋊ ⟨s⟩ with s acting by u ↦ u^c. Conversely, for each such c the rule in (c) defines a homomorphism of P. On E it is ξ^{i+cj}, which kills R by (2). Its image is noncyclic of order 2^k, and its kernel lies in H. Different c give different M. The number of square roots of 1 modulo 2^{k−1} is 1, 2, 4 for k = 2, k = 3, k ≥ 4. For k ≥ 4 they are 1, −1, −1 + 2^{k−2}, 1 + 2^{k−2}, which give the direct product, the dihedral, the semidihedral and the modular group. This proves (c), and (b) for cyclic H/M.

**The value 2k − 3 is attained** (the upper bound is proved in §6). Let k ≥ 3 and map P onto the dihedral group Q = ⟨s, x | s² = x² = (sx)^{2^{k−1}} = 1⟩ of order 2^k. The images of x and y are reflections, and ρ, the image of xy, has order 2^{k−2}. On E₊ the map is u ↦ ρ^{δ(u)} with δ(x²) = 0, δ(xy) = 1, δ(yx) = −1. By the table in Lemma 1, δ(u) is i − j evaluated on φ₀(u). If u ∈ R then φ₀(u) ∈ R ⊆ E′, so δ(u) = 0. So the map factors through G. Its kernel M lies in H, and H/M is dihedral of order 2^{k−1} (C₂ × C₂ for k = 3), hence not cyclic. By Lemma 3, (xy)^{2^{k−3}} ∈ S_{2k−4}, and its image ρ^{2^{k−3}} is not 1. So the depth is at least 2k − 3.

## 4. The formal relations used

Put p = y³x³, C = the normal closure of p in E, r = (xy⁻¹x)², t = (yx⁻¹y)², d = x⁻¹y, e = yx⁻¹. Let μ be the automorphism of P with μ(s) = s, μ(x) = x⁻¹; on E it inverts x and y. Let θ: E → E be given by θ(x) = d, θ(y) = e.

**Lemma 5.** (a) r has sections (1, p) and t has sections (p, 1). (b) θ(w) has sections (w, μ(w)), and θ(μ(w)) has sections (μ(w), w). (c) φ_i(μ(w)) = s·μ(φ_i(w))·s for w ∈ E. Hence all S̃_n, R and all W_d are invariant under μ.

*Proof.* (a) AB⁻¹A = sx·x⁻²s·sx = s and BA⁻¹B = sx²·x⁻¹s·sx² = sx³. So xy⁻¹x has sections (s, sx³) and yx⁻¹y has (sx³, s). Now square: (sx³)² = y³x³. (b) A⁻¹B = x and B⁻¹A = x⁻¹, so d has sections (x, x⁻¹). BA⁻¹ = sxs = y and AB⁻¹ = y⁻¹, so e has sections (y, y⁻¹). The second claim follows from μ² = 1. (c) It is enough to check w = x, y: A⁻¹ = x⁻¹s = s(sx⁻¹)s and B⁻¹ = x⁻²s = s(sx⁻²)s. The rest is induction on n and d, since S̃_n and W_d are normal in P. ∎

From now on 𝓡 denotes either R or W. In both cases:
- (R1) 𝓡 is normal in P, μ-invariant, and 𝓡 ⊆ E′, by Lemma 5(c), (2) and W ⊆ R.
- (R2) If v ∈ E and φ₀(v), φ₁(v) ∈ 𝓡, then v ∈ 𝓡. So θ(𝓡) ⊆ 𝓡 by Lemma 5(b).
- (R3) Two words of E with sections (a, 1) and (1, b) commute modulo 𝓡, because their commutator has sections (1, 1).

**Lemma 6.** Put z = x³. The group E/(C𝓡⟨z⟩) is a finite 3-group.

*Proof.* Modulo C, z = y⁻³ is central. Let D be the derived subgroup of E/(C·W₂). Steps 1 and 2 of [GS, §2.3], and step 3 up to the line 3(1 − ω)D = 0, do not use [GS, Lemma 2.2]. They show that D is a cyclic module over ℤ[ω], ω² + ω + 1 = 0, killed by 3(1 − ω). So |D| divides 27. As p and z have exponent vectors (3, 3) and (3, 0), E/(CE′⟨z⟩) has order 9. The claim follows, since W₂ ⊆ 𝓡. ∎

(In fact C·W₂ = C·E′ [GS, (3)], but this needs [GS, Lemma 2.2], the most delicate step there, and is not used here. Lemma 6 also follows from a coset enumeration in `check.sh`.)

*Cube roots.* In a finite 2-group cubing is a bijection on every cyclic subgroup. So every g has a unique cube root, it lies in ⟨g⟩, and g³ = h³ implies g = h.

## 5. The decomposition

Let η: E → T be a homomorphism onto a finite 2-group with η(𝓡) = 1. Define ℓ: E → T on the free group E by

ℓ(x) = η(d)⁻¹, ℓ(y) = the cube root of η(r)η(d)³.  (3)

Then ℓ(p) = ℓ(y)³ℓ(x)³ = η(r).

**Lemma 7.** If c ∈ C and v ∈ E has sections (1, c), then η(v) = ℓ(c).

*Proof.*
1. For g ∈ E put r_g = θ(μ(g))·r·θ(μ(g))⁻¹. By Lemma 5 its sections are (1, gpg⁻¹). Let Λ ≤ T be generated by all η(r_g). It is normalised by ηθμ(E) and contains η(r).
2. *Conjugation by ℓ(g) and by ηθμ(g) agree on Λ for every g ∈ E.* It is enough to take g = x and g = y. For x, θμ(x) = d⁻¹, so ηθμ(x) = ℓ(x). For y, y³ = p·x⁻³ gives ηθμ(y)³ = ηθμ(p)·η(d)³. The word r⁻¹θμ(p) has sections (μ(p), 1), so by (R3) its image commutes with Λ. So ηθμ(y)³ acts on Λ as η(r)η(d)³ = ℓ(y)³. In particular ℓ(y)³ normalises Λ, and so does ℓ(y) ∈ ⟨ℓ(y)³⟩. The conjugations by ℓ(y) and by ηθμ(y) are automorphisms of Λ of 2-power order with the same cube. Each is a power of this cube, so they lie in one cyclic 2-group and are equal.
3. Hence ℓ(gpg⁻¹) = ℓ(g)η(r)ℓ(g)⁻¹ = η(r_g). Write c as a product of factors (gpg⁻¹)^{±1} and let ĉ be the same product of the r_g^{±1}. Then ĉ has sections (1, c) and η(ĉ) = ℓ(c). The word vĉ⁻¹ has sections (1, 1), so it lies in 𝓡, and η(v) = η(ĉ). ∎

**Lemma 8.** ℓ(𝓡) = 1. Also ηθ(𝓡) = 1 and ℓμ(𝓡) = 1.

*Proof.*
1. *ℓ kills 𝓡 ∩ C.* For w ∈ 𝓡 ∩ C the word ŵ of Lemma 7 has sections (1, w), both in 𝓡. So ŵ ∈ 𝓡 and ℓ(w) = η(ŵ) = 1.
2. *ℓ(𝓡) is central in ℓ(E).* Modulo C, x³ = y⁻³ is central in E. So for w ∈ 𝓡 the commutators [x³, w], [y³, w] lie in C ∩ 𝓡, and ℓ(w) commutes with ℓ(x)³ and ℓ(y)³. So it commutes with their cube roots ℓ(x), ℓ(y).
3. *ℓ(𝓡) = 1.* Let 𝓡₀ = 𝓡 ∩ ker ℓ and Ē = E/(C𝓡₀). By step 1, 𝓡 ∩ C𝓡₀ = 𝓡₀, so the image of 𝓡 in Ē is isomorphic to ℓ(𝓡), a 2-group. By step 2 it is central in Ē, and so is the image of z. By Lemma 6, Ē modulo its centre is a finite 3-group. By Schur's theorem Ē′ is then a finite 3-group. It contains the image of 𝓡, because 𝓡 ⊆ E′. So this image is trivial.
4. The other two claims follow from θ(𝓡) ⊆ 𝓡 and μ(𝓡) = 𝓡. ∎

**Proposition 9.** For u ∈ E₊ with sections a₀ = φ₀(u), a₁ = φ₁(u),

η(u) = ηθ(a₀) · ℓμ(a₀)⁻¹ · ℓ(a₁).  (4)

The three maps ηθ, ℓμ, ℓ on the right are homomorphisms E → T that kill 𝓡.

*Proof.* The word v = θ(a₀)⁻¹u has sections (1, w) with w = μ(a₀)⁻¹a₁. By (1), w has exponent vector in ℤ(3, 3), so w ∈ CE′. We show η(v) = ℓ(w); this is (4). By Lemma 6, w^{3^a} = c·ρ·z^n for some a ≥ 0, c ∈ C, ρ ∈ 𝓡, n ∈ ℤ. The exponent vectors of w^{3^a} and c lie in ℤ(3, 3), that of ρ is 0 and that of z^n is (3n, 0), so n = 0. Let ĉ have sections (1, c) as in Lemma 7. Then ĉ⁻¹v^{3^a} has sections (1, ρ), so it lies in 𝓡. Hence η(v)^{3^a} = η(ĉ) = ℓ(c) = ℓ(w)^{3^a}, using ℓ(ρ) = 1. Cube roots in T are unique, so η(v) = ℓ(w). ∎

## 6. Proof of Theorem A, and the rest of Theorem B

Let η: E → T be onto, |T| = 2^k and η(𝓡) = 1. We show η(S̃_{2k+1}) = 1, and η(S̃_{2k−1}) = 1 if T is not cyclic. The cyclic case is Lemma 4(a).

Let T be noncyclic, so k ≥ 2, and use induction on k. Let Φ be the Frattini subgroup of T. As T is noncyclic and generated by η(x), η(y), these are independent in T/Φ, and η(d) ∉ Φ. Also η(r) ∈ Φ, since r is a square. Let κ be one of ηθ, ℓμ, ℓ, with image T_κ of order 2^m.

- *T_κ is a proper subgroup that contains η(d), so 1 ≤ m ≤ k − 1.* For ηθ: e = xdx⁻¹, so η(e) ≡ η(d) mod Φ. For ℓ and ℓμ: ℓ(y) ∈ ⟨η(r)η(d)³⟩. In all cases T_κ ≤ ⟨η(d)⟩Φ, which has index 2 in T.
- *If T_κ is noncyclic, then κ(S̃_{2k−2}) = 1.* By Lemma 8, κ kills 𝓡. So by induction κ kills S̃_{2m−1} ⊇ S̃_{2k−3}.
- *If T_κ is cyclic, then κ(S̃_{2k−2}) = 1.* It is enough that κ(x) and κ(y) both generate T_κ, because then Lemma 4(b) gives κ(S̃_{2m}) = 1, and 2m ≤ 2k − 2. For ηθ, η(d) and η(e) are conjugate in T, so they have the same order; together they generate the cyclic 2-group T_κ, so each does. For ℓ (and for ℓμ, whose values on x and y are the inverses), T_κ = ⟨η(d), η(r)⟩. Nongenerators of a cyclic 2-group are squares. If η(d) were a nongenerator of T_κ, it would lie in Φ. If η(r) were a generator, then η(d) ∈ ⟨η(r)⟩ ≤ Φ. Both are impossible. So η(d) generates T_κ and η(r) is a square in it. Then ℓ(y)³ = η(r)η(d)³ generates T_κ, and so does ℓ(y).

Now let u ∈ S̃_{2k−1}. Since 2k − 1 ≥ 3, u ∈ E₊ and its sections lie in S̃_{2k−2}, which is μ-invariant. So (4) gives η(u) = 1. (For k = 2 all T_κ have order 2 and the induction hypothesis is not used.) With 𝓡 = R this proves (a) and (b).

*Sharpness.* (a) Take i mod 2^k. By Lemma 3, (xy)^{2^{k−1}} ∈ S_{2k} has i = 2^{k−1}. (b) Take (i mod 2^{k−1}, j mod 2). The element (xy)^{2^{k−2}} ∈ S_{2k−2} has i = 2^{k−2}, which is not 0 mod 2^{k−1}. ∎

**Theorem B(b), noncyclic H/M.** H/M has order 2^{k−1}, so Theorem A(b) gives S_{2(k−1)−1} = S_{2k−3} ⊆ M. With §3 this completes the proof of Theorem B. ∎

**Corollary C.** Let M̃ be the preimage in P of a normal subgroup of P/W of index 2^k. Repeat the arguments of §3 and of this section with 𝓡 = W and with P, E, S̃_n in place of G, H, S_n. The upper bounds use only Lemmas 2 and 4, conjugation by s, and what was just proved for 𝓡 = W. So M̃ ⊇ S̃_{2k} ⊇ R, and every finite 2-quotient of P/W factors through G. Conversely G is residually-2, since every G/S_n is a 2-group. ∎

## 7. Computation and a control

`check.sh` (GAP, about 10 seconds) takes the group P with ten explicit relators from W₂, lists all its normal subgroups of index 2^k, k ≤ 5, and compares them with the level groups up to level 9. In the table, "depth (number)":

| k | G/M cyclic | noncyclic, H/M cyclic | H/M noncyclic |
|---|---|---|---|
| 1 | 1 (1), 2 (2) | – | – |
| 2 | 4 (2) | 2 (1) | – |
| 3 | 6 (2) | 4 (2) | 3 (1) |
| 4 | 8 (2) | 6 (4) | 4 (1), 5 (2) |
| 5 | more than 9 (2) | 8 (4) | 4 (1), 5 (2), 6 (4), 7 (2) |

This agrees with Theorem B (the entry "more than 9" is 10 by (a)). It tests the depths and the counts, but not the role of the relations. For k ≤ 6 the relators exclude nothing: every normal subgroup of the free product P = C₂ ∗ ℤ of index 2^k contains them. At index 2⁷, 8 of the 71 normal subgroups of P do not contain them, and so contain no S̃_n. Formula (4) is the part of the proof that uses the relations; it is tested on 3000 random words in a quotient of H of order 2¹⁷.

**Control: the binary odometer.** It generates ℤ, with level-n kernel 2^nℤ, so the subgroup of index 2^k has depth k, not 2k. What fails is Lemma 3: the two sections of the odometer flip the first bit differently, and a square gains one level instead of two.

## 8. What is not proved

- Whether W = R, that is, whether P/W is residually 2. Corollary C does not decide this.
- The number of M with depth exactly 2k − 3. By computation it is 1 for k = 3 and 2 for k = 4, 5, and also for k = 6 (a longer run, not part of `check.sh`).
- Subgroups that are not normal are not treated. For quotients whose order is not a power of 2 there is no such bound, as χ mod 3 shows.
- Lemma 6 is known to us only for the alphabet {1,2}.

## 9. Prior art

- **MacAulay** [Mac]: the group, its level quotients and the divisibility of Lemma 2(a). That x has order 2^{⌊n/2⌋} on level n is in our note [MC]. So the cyclic half, Theorem B(a), is close to a corollary of published facts.
- **The qualitative statement.** Garrido and Uria-Albizuri [GU] define the congruence subgroup property relative to a class of finite groups. For finite 2-groups it says exactly that every normal subgroup of 2-power index contains some S_n. They give a criterion for weakly regular branch groups, sufficient in general and also necessary for finite p-groups when the auxiliary subgroup has p-power index [GU, Theorem 1, Corollary 8], and apply it to the Basilica group and to GGS-groups with constant defining vector. They give no bound on the level. We did not test their criterion on G.
- **Effective versions.** For the Grigorchuk group, Ceccherini-Silberstein, Scarabotti and Tolli proved that a nontrivial normal subgroup N contains the stabiliser of level m + 3, where m is maximal such that N lies in the stabiliser of level m (their Corollary 5.13, as quoted in [KT]; we did not open their paper). Klopsch and Thillaisundaram [KT, Theorem 1.1] prove statements of the same kind for multi-EGS groups. These bounds measure N by the deepest level stabiliser that contains it. No bound of that form can hold here: the subgroups with G/M cyclic of order 2^k, k ≥ 2, are not contained in S₁ and have depth 2k. Our bound is in terms of the index, for a group that has only the 2-group version of the property.
- We did not find Theorems A or B, or a bound of this form for another weakly branch group. The search was short.

## References

- [DDMS] J. D. Dixon, M. P. F. du Sautoy, A. Mann, D. Segal, *Analytic Pro-p Groups*, 2nd ed., Cambridge University Press, 1999 (Theorem 1.17, cited through later papers).
- [GS] J. Paglino, *The Kolakoski run-length decoding group*, kolakoski-results, `results/structure/group-structure`, version 3.1.
- [GU] A. Garrido, J. Uria-Albizuri, *Pro-C congruence properties for groups of rooted tree automorphisms*, Arch. Math. 112 (2019); arXiv:1709.03899.
- [KT] B. Klopsch, A. Thillaisundaram, *Normal subgroups of non-torsion multi-EGS groups*, arXiv:2509.08576 (preprint; introduction read).
- [Mac] N. MacAulay, *Group Theory of the Kolakoski Sequence*, arXiv:2605.14234 (preprint).
- [MC] J. Paglino, *MacAulay's conjecture on the groups of iterated run-length decoding*, kolakoski-results, `results/structure/macaulay-conjecture`.
