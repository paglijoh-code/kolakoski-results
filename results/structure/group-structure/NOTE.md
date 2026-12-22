# The Kolakoski run-length decoding group: a free abelian subgroup of rank two, a fibre product over D∞ × C₃, weak regular branching, the harmonic sign class, and amenability

**Author:** Johnny Paglino

**Abstract.** Let G = ⟨g₁, g₂⟩ be the group of tree automorphisms that drives iterated run-length decoding over {1, 2}. Its level quotients are MacAulay's groups K_n^{1,2} [Mac]. We prove the following.

1. G contains a free abelian subgroup of rank two, so G is not virtually free.
2. The first-level stabiliser H has H_ab ≅ Z² and is torsion-free.
3. The quotient of G by the normal closure of an explicit element p is D∞ × C₃. Through its two sections, H is the *full* fibre product of two copies of G over this quotient, glued by an explicit involution. The factor C₃ is invisible in every finite tree-level quotient G_n, since these are 2-groups; it is detected by the abstract finite quotient χ mod 3.
4. The derived subgroup K₀ = H′ contains a copy of K₀ × K₀ acting independently below the two children. In other words, G is weakly regular branch over K₀; MacAulay suggested this for the closure in Aut(T) (the tree-level profinite limit). Moreover, K₀ needs exactly five generators and (K₀)_ab ≅ Z³ ⊕ C₄².
5. From level three onwards, the last-bit-odd part of the level permutation module is two copies of one absolutely irreducible representation σ_n of dimension 2^{n−2}. We give an explicit real matrix recursion for σ_n.
6. *(New in version 2.)* On these last-bit-odd modules, the cocycle equations given by the lifted commutators θ^i[r, t], i < d, cut the space of symmetric harmonic cocycle values at level n down to dimension exactly 2^{n−2−d}; at full depth only the line of the class induced from the sign character remains. No bounded depth suffices: for every fixed depth and window there are finite-image irreducible representations of G whose harmonic classes satisfy all relations to that depth and behave like the trivial-character control. On the actual modules, a uniform spectral gap is equivalent to a uniform positive floor for one minimum angle, and any fixed-window bound over all competitors would already imply it; the explicit matrix inequality s_min(97I − 50(A + B)) ≥ 3 at every level is, up to constants, the same statement as a uniform gap.
7. *(New in version 3.)* Amenability of G remains open, but: every proper quotient of G is virtually abelian, so G, H and K₀ are amenable or not together, and a non-amenable G would be just non-amenable. The simple random walk satisfies log Fol(R) ≥ cR^{d_*} log R and returns with probability at most C exp(−c n^{a_*}(log n)^{1−a_*}), where d_* = 2 + 1/log₂(9/5) ≈ 3.179 and a_* = d_*/(d_* + 2) ≈ 0.614, and an explicit trial function gives the spectral gap bound κ_G < 0.1074. The closure of G in Aut(T) is tree-conjugate to the closure of an amenable bounded-automaton group, so no argument using only the closure can prove that G is non-amenable. The subgroup L = ⟨B⁴, AB³A⟩, whose freeness would make G non-amenable, is not elementary amenable; this rests on an exact finite certificate (128 sections onto the closure with pairwise incomparable kernels, character rank 15).

These are structural facts about one group and its random walk; none of them bounds the density of the Kolakoski sequence.

*Version 3.1 (22 December 2026): two estimates that earlier versions used without proof are now proved (Lemmas 5.0a and 5.0b).*

**Status:** Every result is proved here. One auxiliary numerical fact, [E3] in §5.0, is computer-assisted (`code/gap_certificate.py`); no theorem depends on it. Lemmas 5.0a and 5.0b were added in version 3.1; a separate independent reader checked both proofs and found them correct, and the reader's additions to the text are included. Finite computations check the statements level by level for n ≤ 10 (§8), in GAP and Python. Refereed: an independent blind referee checked every proof, rebuilt w* of Lemma 2.2, and tested (3) and Theorems 3.2 and 4.1 in GAP; its repairs are applied. Section 5 (new in version 2) was refereed separately by an independent referee, who rechecked its proofs and reran its computations with independent code; its repairs are applied. Section 6 (new in version 3) was refereed by independent referees, in two reports, who checked every proof, recomputed the constants exactly and checked the word identities by machine; their repairs are applied. The few sentences of §§5–6 that are not in the refereed version are marked as such. The ball computation of §6.3 (Computation 6.6) and the numerical value of ρ(C₂ ∗ Z) quoted there were not refereed; the former is rerun by the checks of §8.

**Disclosure:** This note was produced with AI research tools, directed by the author; proofs refereed by an independent blind referee; computations rerun.

**Prior art.**
- **MacAulay [Mac].** The group, its level quotients G_n, the profinite description and the suggestion that the limit group is weakly regular branch are MacAulay's. His conjecture on the finite quotients was proved in our earlier note [MC], which we use for the finite fibre products.
- **The integer character χ** (§1) is MacAulay's ψ ([Mac, Def. 10, Thms 1–2]). It also appears in the author's earlier unpublished work.
- **The commuting pair r, t** (§1) was found in the author's earlier unpublished work, which used it to show that G is not C₂ ∗ Z. That G contains Z² and is not virtually free is new.
- **Weak branching of the closure** of G (weakly branch, not regular) follows from a theorem of Fariña-Asategui [FA, Thm C], since the closure is self-similar, level-transitive and of positive Hausdorff dimension by the order recursion of [MC]. Weak branching of G itself is new.
- **G is not elementary amenable.** This follows from Juschenko's criterion [Ju, Cor. 3] applied to K₀ (Remark 3.3).
- **Multiplicity two** of every spectrum on the last-bit-odd spaces was found in the author's companion project on self-similar groups (unpublished). Irreducibility, absolute irreducibility and the matrix recursion are new.
- **Fixed-window dihedral behaviour** (§5.2). That dihedral representations without invariant vectors have fixed-window growth tending to the trivial-character control as the angle tends to 0 was observed in the author's earlier unpublished work. Theorem 5.3 adds finite image, absolute irreducibility, vanishing on the formal relations to a given depth, and the exact first failed relation.
- **Inputs to §5.** Inequality (D), the signed-cover bound and the certified gap values used in §5 come from the author's earlier unpublished work (§5.0).
- **Amenability (§6).** MacAulay [Mac] does not discuss amenability. Theorem 6.2 is the standard normal-subgroup argument for branch groups [Gr], run on the weak branching of §3. Amenability of G′ in §6.4 is the theorem of Bartholdi, Kaimanovich and Nekrashevych on bounded automata [BKN]. The passage from Følner sizes to return probabilities in Theorem 6.3 is the standard truncation argument, and Kesten's criterion [Ke] links κ_G to amenability. The hanging pair m₁, m₂ of §6.2 and the subgroup L = ⟨B⁴, AB³A⟩ of §6.5 come from the author's earlier unpublished work, which also asked whether L is free. In this action G is not contained in the group of bounded automatic automorphisms. Every section of A and of B, at every vertex, is a nonempty positive word in A and B, so χ ≥ 1 on it and it is nontrivial; and the automorphisms with boundedly many nontrivial sections per level form a group, because sections of a product are products of sections. So no generating set of G in this action consists of bounded automata, and [BKN] does not apply to it. This says nothing about other actions of G. The phenomenon of Corollary 6.8 has a profinite analogue: Kionke and Schesler [KS] construct amenable and non-amenable groups with isomorphic profinite completions.
- **New:** the quotient D∞ × C₃, the full discrete fibre product, the generator count and abelianisation of K₀; in §5, the exact dimension law for the lifted commutators (Theorem 5.2), the bounded-depth obstruction (Theorem 5.3), the equivalence of a uniform gap with the angle and window statements (Theorems 5.6 and 5.8), and the single-matrix form (T) of the angle floor; in §6, the virtually abelian quotients of G, the Følner and return-probability bounds of Theorem 6.3, the bound κ_G < 0.1074, the comparison group G′ with tree-conjugate closure, and Theorem 6.10 on L.

---

## 0. Setting and notation

**The action.** Binary strings are read from the first bit. For c ∈ {1, 2} put
  g_c(b t) = (1 − b) · g_{1+b}^c(t),
for a bit b and a string t. Write A = g₁ and B = g₂, and G = ⟨A, B⟩. Thus A flips the first bit and has sections A, B at the two children; B flips the first bit and has sections A², B².
- Compose right to left: (gh)(v) = g(h(v)).
- For g fixing the first bit write g = (g|₀, g|₁), so that g(b t) = b · g|_b(t). Then (g, g′)(h, h′) = (gh, g′h′).
- Let s be the first-bit flip, s(b t) = (1 − b) t. Then s = AB⁻¹A.

**Generators.** Put
  x = sA = A⁻¹B,  y = sxs.
Then A = sx, B = sx², G = ⟨s, x⟩, and
  x = (A, B),  y = (B, A).
Let H = St_G(1) be the first-level stabiliser; then H = ⟨x, y⟩ has index 2. Let K₀ = H′. Commutators are [g, h] = ghg⁻¹h⁻¹.

**Level groups.** G_n is the image of G acting on strings of length n. In [Mac]'s notation G_n = K_n^{1,2}.

**Formal words.** Let P = ⟨s, x | s² = 1⟩ and E = ⟨x, y⟩ ≤ P with y = sxs. Moving every s to the right shows that P = E ⋊ ⟨s⟩ and that E is free on x, y. The *formal sections* are the substitutions
  φ₀: (x, y) ↦ (A, B),  φ₁: (x, y) ↦ (B, A),  E → P,
where A = sx and B = sx² in P. The action of a word w ∈ E is (φ₀(w), φ₁(w)). Both φ_i are onto P.

**Lemma 0.1 (the character).** There is a homomorphism χ: G → Z with χ(s) = 0 and χ(x) = 1, so that χ(A) = 1 and χ(B) = 2.

*Proof.* MacAulay's ψ_n [Mac, Def. 10] is a homomorphism J_n → Z/2^{⌊n/2⌋} [Mac, Thm 1(b)], with ψ_n([1]_n) = 1 and ψ_n([2]_n) = 2 [Mac, Thm 2(a),(b)]; since K_n ⊆ J_n, ψ_n restricts to G_n. Here [1]_n and [2]_n are the images of A and B. So if a word w in A^{±1}, B^{±1} acts trivially on level n, its signed subscript sum is divisible by 2^{⌊n/2⌋}. A word trivial in G is trivial at every level, so its sum is 0. ∎

## 1. A free abelian subgroup of rank two

Put
  U = xy⁻¹x,  V = yx⁻¹y,  r = U²,  t = V²,  p = (sx³)² = y³x³.

**Lemma 1.1.** U = (s, sx³), V = (sx³, s), r = (1, p) and t = (p, 1).

*Proof.* We have A B⁻¹ A = sx · x⁻²s · sx = s and B A⁻¹ B = sx² · x⁻¹s · sx² = sx³. Hence U = (s, sx³) and V = (sx³, s). Squaring, using s² = 1, gives r and t. ∎

**Theorem 1.2.** r and t commute and generate a free abelian group of rank two. Hence G is not virtually free.

*Proof.*
- r and t commute because their supports lie below different children.
- χ(p) = 6 ≠ 0, so p has infinite order. Hence r^a t^b = (p^b, p^a) = 1 only for a = b = 0.
- In a free group, commuting elements lie in a common cyclic subgroup. So a free subgroup of finite index would meet ⟨r, t⟩ ≅ Z² in a subgroup of finite index that is cyclic, which is impossible. ∎

**Proposition 1.3.** For h ∈ H represented by a word of E with exponent sums i on x and j on y,
  (χ(h|₀), χ(h|₁)) = (i + 2j, 2i + j).  (1)
Consequently:
- (i, j) is well defined on H;
- H_ab ≅ Z² with coordinates (i, j);
- the root flip of either section of h is i + j mod 2;
- H is torsion-free.

*Proof.* Formula (1) follows from the formal sections and Lemma 0.1. Its determinant is −3 ≠ 0, so (i, j) is determined by the element h. H is 2-generated and maps onto Z², so H_ab ≅ Z². Each of A, B flips the root, so the root flip of h|₀ = φ₀(w) is (i + j) mod 2, and likewise for h|₁.

Let h ∈ H be torsion. Its sections are torsion elements of G and so have χ = 0. Then (1) gives i = j = 0. Hence both sections fix the root, so both lie in H and are torsion. By induction on the level, h acts trivially on every level. ∎

## 2. The quotient D∞ × C₃ and the fibre product

Let N = ⟨⟨p⟩⟩_G. Let D∞ = ⟨σ, ρ | σ² = 1, σρσ = ρ⁻¹⟩ and C₃ = ⟨ζ⟩.

**Theorem 2.1.**
(a) G/N ≅ Q := D∞ × C₃, via s ↦ σ and x ↦ ρζ. Also H/N ≅ ⟨ρ⟩ × C₃, through h ↦ (ρ^{i−j}, ζ^{i+j}).
(b) Let λ be the involution of Q with σ ↦ σρ³, ρ ↦ ρ⁻¹, ζ ↦ ζ⁻¹. Then the section map h ↦ (h|₀, h|₁) is an isomorphism
  H ≅ {(g, g′) ∈ G × G : ḡ′ = λ(ḡ)},  (2)
where the bar denotes the image in Q.

The proof occupies the rest of this section. The heart of it is the following statement about formal words. Define
  W₀ = 1,  W_{d+1} = {w ∈ E : φ₀(w), φ₁(w) ∈ W_d},  C = ⟨⟨p⟩⟩_E.
Each W_d is a normal subgroup of P that acts trivially, and W_d ⊆ W_{d+1}. Also C is normal in P, since sps = x³px⁻³. By (1), every element of W₁ has i = j = 0. Since two of W₂'s formal sections lie in W₁, W₂ ⊆ E′. We prove
  C · W₂ = C · E′.  (3)
It suffices to show that F := E/(C W₂) is abelian.

### 2.1 Two families of formal relations

Let θ be the endomorphism of E with
  θ(x) = d := x⁻¹y,  θ(y) = e := yx⁻¹.
Then φ₀(d) = A⁻¹B = x and φ₁(d) = B⁻¹A = x⁻¹, and similarly for e. So the formal sections of θ(w) are (w, μ(w)), where μ inverts each generator without reversing the word. Since μ(r) = r⁻¹, μ(t) = t⁻¹ and the formal sections of r, t are (1, p), (p, 1):

  [g r g⁻¹, h t h⁻¹] ∈ W₁ for all g, h ∈ E;  θ([r, t]) ∈ W₂.  (4)

### 2.2 A relation of signed area −80

In the free nilpotent quotient of class two of E, write b(w) for the exponent of [x, y] in w ∈ E′. A commutator of two elements has b equal to the determinant of their exponent vectors.

**Lemma 2.2.** There is w* ∈ W₂ with b(w*) = −80.

*Proof.*
1. **A product of conjugates of t that is trivial modulo the cubes.** Put z = x³ and a = xy. Work modulo x³ = y³ = 1. Then a, b := yx and c := x⁻¹yx² are conjugate, and abc = 1. In the free group,
     a⁻¹(a²b²(ab)⁻²)a · b⁻¹(b²a²(ba)⁻²)b = [a, b][b, a] = 1.
   Modulo the cubes, each of the six squares a², b², (ab)⁻² = c², and so on, is conjugate to a². Also yty⁻¹ ≡ a⁻². Invert the identity, and replace each conjugate of a⁻² by the same conjugate of yty⁻¹. This gives a word T ∈ E that is a product of six conjugates of t and is trivial modulo the cubes.

2. **T up to conjugates of p.** Modulo C, z = x³ = y⁻³ is central, and killing z kills both cubes. T has exponent vector 6·(−2, 4) = (−12, 24) = 8·(3, 3) − 12·(3, 0). Hence T = M z⁻¹² in E, where M is a product of conjugates u p^{±1} u⁻¹ with signed count 8.

3. **Bookkeeping.** For an expression as a product of factors K(u)^ε = (u p u⁻¹)^ε, call Σε its *count* and Σε χ(u) its *weight*. Conjugating by g adds χ(g) times the count to the weight. We have:
   - [r, M] has an expression of count 0 and weight χ(r)·8 = 2·8 = 16;
   - [x, z] = 1, and [y, z] = K(y⁻²)K(y⁻³)⁻¹ has count 0 and weight 1;
   - hence [r, z⁻¹²] has count 0 and weight (−12)·(−2) = 24.

   Expanding commutators of products, conjugation preserves weights of count-zero expressions. So
     n* := [r, T] = [r, M] · M [r, z⁻¹²] M⁻¹
   has an expression of count 0 and weight 40. Also n* ∈ W₁ by (4).

4. **Lifting.** Replace each factor K(u)^ε of that expression by θ(u) t^ε θ(u)⁻¹; its formal section pair is (K(u)^ε, 1). The product w* has sections (n*, 1), so w* ∈ W₂. In the class-two computation the powers of t cancel, since the count is 0. (The weight 40 refers to this fixed expression of n*; other expressions give other weights, and only b mod 12 is invariant.) Each factor contributes b equal to
     det((−χ(u), χ(u)), (−2, 4)) = −2χ(u),
   using that θ(u) has exponent vector (−χ(u), χ(u)) and t has (−2, 4). Summing gives b(w*) = −2·40 = −80. ∎

### 2.3 F is abelian

Work in F = E/(C W₂), keeping the same letters for images.

1. **L is abelian and normal.** Let L be the subgroup generated by z and all conjugates of a². We have x⁻¹rx = z²a⁻² and yty⁻¹ = z⁻²a⁻², and z is central modulo C. So by (4) all conjugates of a² commute with each other, and L is abelian and normal.

2. **F/L is cyclic of order dividing 3.** Modulo L, the conjugates a, b, c are involutions with product 1, so they commute. They generate a normal elementary abelian group; x permutes them cyclically, and y = x⁻¹a. The quotient by them is cyclic of order dividing 3. Still modulo L:
   - de⁻¹ lies in this elementary abelian group, so de⁻¹d = e and ed⁻¹e = d;
   - d³ = e³ = 1, since d = xa and e is conjugate to d;
   - the second relation of (4) gives [e², d²] = 1, hence [e, d] = 1.

   Conjugation by d on the elementary abelian group equals conjugation by x, so de⁻¹ is fixed by x. The only such element is 1: the three x-conjugates of any element multiply to 1, and a fixed involution equals its own cube. So d = e. Then x and y commute modulo L, and a has order dividing both 2 and 3. Hence a ∈ L, and F/L is cyclic of order dividing 3.

3. **The derived subgroup vanishes.** Write D = F′ additively; it lies in L, so it is a module over conjugation. Let ω be conjugation by x on D; then y acts by ω⁻¹.
   - D is generated as a module by k = de⁻¹ = [x⁻¹, y].
   - (1 + ω + ω²)D = 0, because x³ is central (expand [x⁻³, y]).
   - Conjugation by e is ω⁻² = ω. Writing d = k e multiplicatively, θ(r) and θ(t) take the forms (2(1 + ω)k) e² and (−(1 + ω)k) e².
   - Their commutation, by (4), forces 3(1 − ω²)(1 + ω)k = 0. Since 1 + ω = −ω² is a unit, 3(1 − ω)D = 0.
   - Since F acts on D through ⟨ω⟩, γ₃(F) = [F, D] = (1 − ω)D, so D/(1 − ω)D = γ₂(F)/γ₃(F). This is cyclic on [x, y]. It is killed by 3, because 1 + ω + ω² ≡ 3 mod (1 − ω), and by 80 (Lemma 2.2). Hence D = (1 − ω)D and 3D = 0.
   - On D, (1 − ω)² = −3ω, so D = (1 − ω)²D = 0.

   This proves (3).

### 2.4 Proof of Theorem 2.1

By (1) and (3), killing N adds exactly one relation to H_ab = Z², namely (i, j) = (3, 3), the exponents of p. So H/N ≅ Z² / Z(3, 3) ≅ Z × C₃, with coordinates (i − j, i + j mod 3). Conjugation by s swaps i and j. It therefore negates the first coordinate and fixes the second, which gives (a).

For (b), check on generators that the section pairs satisfy (2):
- x = (A, B) maps to (σρζ, σρ²ζ²), and λ(σρζ) = σρ³ρ⁻¹ζ⁻¹ = σρ²ζ²;
- similarly for y = (B, A).

λ is an involution exchanging Ā and B̄, so the set in (2) is a subgroup containing H. Conversely, H projects onto each factor, and H contains N × N: it contains (1, p) and (p, 1) by Lemma 1.1, and conjugating these by H gives all of 1 × N and N × 1, because the projections are onto. So H is the full set in (2). The section map is injective by definition. ∎

**Remark 2.3.** Theorem 2.1 refines the finite picture of [MC]:
- the finite fibre products over dihedral groups of order 2^{⌊n/2⌋+1} are the images of (2) at the tree levels G_n;
- C₃ disappears in every finite tree-level image G_n, because these are 2-groups. It is not invisible to all finite quotients: χ mod 3 maps G onto C₃, so the abstract profinite completion sees it.

**Remark 2.4.** Since χ mod 3 does not factor through any G_n, G does not have the congruence subgroup property.

## 3. Weak regular branching

Let L₀ = ker(χ|_H). Write ab for the map H → H_ab ≅ Z².

**Corollary 3.1.** In section coordinates,
  L₀ = {(g, h) ∈ H × H : ab(h) = −ab(g)},
  K₀ = {(g, h) ∈ L₀ × L₀ : ab(h) = −ab(g)}.
In particular K₀ ⊇ K₀ × K₀, and
  K₀ = (K₀ × K₀) ⋊ ⟨f⟩,  f = [x, y] = (w, w⁻¹),  w = [A, B] = yxy⁻².  (5)
So G is weakly regular branch over K₀ ≠ 1.

*Proof.* An element of L₀ has i + j = 0, so by Proposition 1.3 both sections fix the root and lie in H. Their characters sum to 3(i + j) = 0. Their differences i − j are opposite by (2), since λ inverts ρ. Hence the abelian images are opposite. Conversely, every such pair satisfies (2) and has total character 0.

For K₀ = H′, both section characters vanish by (1), which gives the second description. On K₀, the map k ↦ ab(k|₀) takes values in Z·(1, −1), its kernel is K₀ × K₀, and w maps to (1, −1). This gives (5). G is transitive on level 1, and St_G(0) = H has section image φ₀(H) = G, so G is level-transitive by induction. Finally f ≠ 1. ∎

**Theorem 3.2.** K₀ needs exactly five generators, and (K₀)_ab ≅ Z³ ⊕ C₄².

*Proof.*
1. **B₀ = K₀/[H, K₀] is cyclic of order 4.** It is cyclic, generated by the image of f. Its order divides gcd(12, 80) = 4, by (4) (since b([r, t]) = 12) and by Lemma 2.2.

   For the lower bound, define on g ∈ L₀:
   - l(g), by ab(g) = (l(g), −l(g));
   - m(g), the first coordinate of ab(g|₀).

   These are homomorphisms. By Corollary 3.1 the first coordinate of ab(g|₁) is −m(g), and by (1) the full vector is (−m(g), l(g) + m(g)). Conjugation by A or by B negates l. Under A, m becomes l + m, because A|₁ = B swaps the abelian coordinates. Under B, m becomes −m, because B|₁ = B² fixes them.

   For k = (g, h) ∈ K₀ put q(k) = l(g) + 2m(g) + 2m(h) mod 4. Conjugation by x = (A, B) or y = (B, A) preserves q, using l(h) = −l(g). Also q(f) = 1. Hence B₀ ≅ C₄.

2. **(L₀)_ab ≅ C₄ ⊕ Z².** By Corollary 3.1 and the substitution θ, L₀ = ι₀(K₀) ⋊ θ(H), where ι₀(k) = (k, 1) and ι₁(k) = (1, k).

   For this we need μ to descend to H. Let J be the complement of every bit. By induction on depth, JAJ = A⁻¹, JBJ = B⁻¹ and JsJ = s, so conjugation by sJ inverts x and y. Hence μ preserves the relations of H. Using (M ⋊ T)_ab = M/[M, M ⋊ T] ⊕ T_ab, we get (L₀)_ab ≅ B₀ ⊕ Z².

3. **(K₀)_ab ≅ Z³ ⊕ C₄².** Also L₀ = K₀ ⋊ ⟨w⟩, since l(w) = 1. Hence B₁ := K₀/[L₀, K₀] ≅ Z ⊕ C₄. Applying the same formula to (5) gives (K₀)_ab ≅ Z ⊕ B₁ ⊕ B₁ ≅ Z³ ⊕ C₄².

4. **Five generators suffice.** L₀ is generated by xy⁻¹, θ(x)θ(y)⁻¹ and ι₀(f), because f normally generates K₀ in H. (Here xy⁻¹ = (y⁻¹, y) = θ(y)⁻¹, so the first two generate θ(H).) Conjugate this set by y to obtain w, u, v with u, v ∈ K₀. Moving the powers of w to the right shows that K₀ is generated by the w^j-conjugates of u and v. By (5), K₀ is generated by f, ι₀(u), ι₁(u), ι₀(v), ι₁(v).

5. **Five are needed.** (K₀)_ab ⊗ F₂ has dimension 5, which gives the matching lower bound. ∎

**Remark 3.3 (not elementary amenable).** Apply [Ju, Cor. 3] with G = K = K₀ on the binary tree. K₀ is finitely generated (Theorem 3.2), infinite, and non-abelian: an abelian K₀ would be ≅ Z³ ⊕ C₄², contradicting the torsion-freeness of H. Also K₀ ⊇ K₀ × K₀, and K₀ fixes the vertex 0, where it projects onto L₀ ⊇ K₀. Hence K₀, and so G, is not elementary amenable. Whether G is amenable is open (see §6).

## 4. The last-bit-odd permutation modules

Let V_n be the real functions on strings of length n that change sign when the last bit is flipped, with the uniform probability norm. G acts by permutations. The full permutation module at level n is V₁ ⊕ … ⊕ V_n ⊕ (constants).

Let (S, X) be orthogonal matrices with S² = I. Define the induced pair I(S, X) by
  S′ = [[0, I], [I, 0]],  X′ = diag(SX, SX²).  (6)
Start from
  S₃ = [[0, 1], [1, 0]],  X₃ = diag(−1, 1),
and put (S_{n+1}, X_{n+1}) = I(S_n, X_n). Write σ_n for the representation s ↦ S_n, x ↦ X_n.

**Theorem 4.1.** For n ≥ 3, σ_n is a representation of G on R^{2^{n−2}}. It is absolutely irreducible, and V_n ≅ σ_n ⊕ σ_n. The σ_n are pairwise inequivalent.

*Proof.*
1. **Splitting at the first bit gives V_{n+1} = I V_n.** Indeed s swaps the two halves, and x acts by (A, B) = (SX, SX²) on them.

2. **The low levels.**
   - On V₁, S = −1 and X = 1.
   - On V₂, X = −I, and V₂ splits by the two signs of S. On these lines (A, B) acts by (−1, 1) and (1, −1).
   - The inductions of these two characters are equivalent, by swapping coordinates. Each is σ₃, so V₃ ≅ σ₃ ⊕ σ₃.

3. **N has no invariant vector in V_n for n ≥ 3.**
   - The image of N at level n has finite index. Its quotient is the dihedral group of [MC]: by Theorem 2.1, G/N ≅ D∞ × C₃, and its images in the 2-groups G_n are dihedral.
   - The stabiliser of 0ⁿ contains r = (1, p). r has exponents (i, j) = (4, −2), so by Theorem 2.1(a) it maps to the rotation ρ⁶. In a cyclic 2-group, ρ⁶ generates all even rotations.
   - So N·Stab(0ⁿ) has index at most 4. N has at most four orbits, namely the four cylinders of the first two bits, which N fixes.
   - Functions constant on these cylinders are orthogonal to V_n for n ≥ 3.

4. **σ_n is absolutely irreducible for all n ≥ 3.** Base: only scalars commute with diag(−1, 1) and the swap, so σ₃ is absolutely irreducible. Assume it for σ_n. Restrict I σ_n to H. Its two blocks are irreducible, because both section maps H → G are onto. They are inequivalent, since otherwise t = (p, 1) would force σ_n(p) = I, and then N would act trivially on σ_n, contradicting step 3. The swap s exchanges the two blocks, so every H-invariant projection commuting with s is scalar. Hence I σ_n is absolutely irreducible.

5. **Inequivalence.** The σ_n have different dimensions. ∎

**Remark 4.2.** Theorem 4.1 recovers and strengthens the multiplicity-two phenomenon for spectra found in the author's companion work. The spectral gap κ_n of the random walk by A^{±1}, B^{±1} on V_n is the bottom of ¼((I − A)ᵀ(I − A) + (I − B)ᵀ(I − B)) on one copy σ_n. Here A = S_nX_n and B = S_nX_n² by (6), which halves the dimension of every spectral computation.

## 5. Harmonic cocycles on the last-bit-odd modules

This section studies first cohomology classes of G with coefficients in the modules V_n of §4. It describes exactly which relations of G single out the class induced from the sign character (Theorem 5.2), shows that no bounded number of them suffices (Theorem 5.3), and turns the question of §7 on a uniform spectral gap into equivalent statements about one angle and one explicit matrix inequality (Theorems 5.6 and 5.8).

**Notation inside this section.** The letters C, D, L, P⁺, R, Ω, Π, T and Θ denote linear operators, not the groups of §§2–3. The group elements U, V, r, t, p are those of §1, and θ, μ, W_d are those of §2.1 and §2. The angle of a vector is written p(z), always with its argument; the matrix of the element p in a representation is written π(p).

### 5.0 Setting and three auxiliary facts

**The tower.** Let ℋ_n = V_{n+1}, a real space of dimension 2ⁿ with the probability norm, and write S and X for the matrices of s and x. By §4, ℋ₀ = R with S = −1, X = 1, and ℋ_{n+1} = ℋ_n ⊕ ℋ_n with
  S′ = swap,  X′ = diag(A, B),  A = SX,  B = SX²,  ‖(f₀, f₁)‖² = ½(‖f₀‖² + ‖f₁‖²).
Define an involution τ by τ = 1 on ℋ₀ and τ′ = diag(Sτ, Sτ). By induction on n, S and τ are commuting orthogonal involutions and τXτ = X⁻¹. Put
  Θ = Xτ,  P⁺ = (I + S)/2,  D = (I − X)P⁺,
  L z = (Sz, S(I + X)z),  C f = ((I − A)f, (I − B)f),  ι f = (f, f).
Θ is an involution, since τXτ = X⁻¹.

**Cocycles.** For z ∈ ℋ_n let β_z be the cocycle of the free product P = ⟨s, x | s² = 1⟩ (§0) with β_z(s) = 0 and β_z(x) = z; it obeys β(gh) = β(g) + π(g)β(h), where π is the representation. It is a cocycle of G exactly when it vanishes on every word of P that acts trivially. The gradients are the cocycles g ↦ F − π(g)F with SF = F; their values at x form ran D. Adding a gradient to z changes no value of β_z on a word that acts trivially. Call z *harmonic* if it is orthogonal to ran D, that is P⁺(I − X⁻¹)z = 0, and let Π be the orthogonal projection onto the harmonic vectors. The induced cocycle of β_z on ℋ_{n+1} takes the value Lz at x. One checks directly:
  D′ι = C,  L D f = D′ ι P⁺ f,  Π′L = Π′LΠ,  Θ′L = LΘ,  Θ(I − X) = −(I − X)τ.
The last identity shows that Θ preserves ran D, so Π commutes with Θ.

**The sign class.** Put T_n z = Π′Lz on harmonic z ∈ ℋ_n, h₀ = 1 ∈ ℋ₀ and h_{n+1} = T_n h_n. Then h_n is the harmonic representative of the cocycle induced n times from β₁ on ℋ₀; we call it the *harmonic sign class*. It is Θ-fixed, since Θ1 = 1, Θ′L = LΘ and Π commutes with Θ. Define
  𝒦_n = {z ∈ ℋ_n : z harmonic, Θz = z},
  p(z) = ‖(I − P⁺)z‖²/‖z‖²  (the angle),  ρ(z) = ‖T_n z‖²/‖z‖²,
  a_n = min p on 𝒦_n ∖ 0,  M_n = max ρ on 𝒦_n ∖ 0.
For n ≥ 1 let κ_n be the spectral gap of Remark 4.2: the bottom of ¼((I − A)ᵀ(I − A) + (I − B)ᵀ(I − B)) on ℋ_{n−1} = V_n. Then
  δ_m² := min{‖(I − X)F‖² : F ∈ ℋ_m, SF = F, ‖F‖ = 1} = 2κ_m  (m ≥ 1),  (7)
because F = ιf and ‖(I − X)ιf‖² = ½(‖(I − A)f‖² + ‖(I − B)f‖²). Every κ_n is positive, since V_n has no invariant vector (see the proof of Lemma 5.1).

**Descent operators.** For z = (Sa, Sb) ∈ ℋ_{n+1} put
  Rz = ½X⁻¹((I + X)b − (I + X²)a),  Ωz = ½X⁻¹((I + X)a − b).
Direct substitution gives RL = I, ΩL = 0, RCf = Df, ΩCf = −(I − P⁺)f, ‖R‖ ≤ 2, ‖Ω‖ ≤ √(5/2) and RΘ′ = ΘR. If P⁺Ωz = 0, the inversion formulas a = Rz + (I + X)Ωz and b = (I + X)Rz + (I + X²)Ωz give
  z = L Rz − C Ωz.  (8)
**T is injective on harmonic vectors, with ‖Tz‖ ≥ ‖z‖/2.** Indeed Tz = Lz − Cf for some f, because the gradients at level n + 1 are ran C; so ΠRTz = Πz − ΠDf = z, and ‖R‖ ≤ 2. In particular h_n ≠ 0 for every n.

**The control tower** is built by the same rules from ℋ₀^c = R with S = X = τ = 1 and h₀^c = 1; it is the trivial character in place of the sign. Splitting L1 = (1, 2) = (3/2)(1, 1) + ½(−1, 1) into its constant and odd parts shows that the control tower is the orthogonal sum of the constants and of rescaled copies of the sign tower, and
  ‖h^c_{j+1}‖² = (9/4)‖h^c_j‖² + ‖h_j‖²/4.
So the control growth ρ^c_j = ‖h^c_{j+1}‖²/‖h^c_j‖² is strictly above 9/4 at every j.

**Three auxiliary facts.** *(Lemmas 5.0a and 5.0b were stated without proof before version 3.1.)*

**Lemma 5.0a (inequality (D)).** In any tower built by the rules above from a bottom on which S and τ are commuting orthogonal involutions and τXτ = X⁻¹ (in particular the sign tower and the control tower), every nonzero harmonic Θ-fixed z satisfies
  ρ(z) ≤ 5/2 − (5/4) p(z).  (D)

*Proof.* Let ‖z‖ = 1. Since Θz = z, X⁻¹z = τz, and harmonicity says P⁺(I − τ)z = 0. So z = e + f + g, where (S, τ) acts by the signs (+, +) on e, (−, +) on f and (−, −) on g. Put a = ‖f‖, b = ‖g‖; then p(z) = a² + b². From X⁻¹z = z − 2g we get Xz = z + 2Xg and ‖(I + X)z‖ = ‖(I + X⁻¹)z‖ = 2‖z − g‖, so
  ‖Lz‖² = ½(1 + 4(1 − b²)) = 5/2 − 2b².
Cf = D′ιf is a gradient upstairs, and Tz = Π′Lz, so ρ(z) ≤ ‖Lz‖² − ⟨Lz, Cf⟩²/‖Cf‖² if Cf ≠ 0.

Put w = ⟨f, Xg⟩. We use Sf = −f, τf = f, X⁻¹z = z − 2g and X⁻¹g = τXτg = −τXg. They give ⟨Sz, f⟩ = −a², ⟨Sz, Af⟩ = ⟨X⁻¹z, f⟩ = a², ⟨S(I + X)z, f⟩ = −2a² − 2w, and ⟨S(I + X)z, Bf⟩ = ⟨X⁻²z + X⁻¹z, f⟩ = 2a² + 2w, because X⁻²z = z − 2g − 2X⁻¹g and ⟨X⁻¹g, f⟩ = −⟨Xg, f⟩ = −w. Hence
  ⟨Lz, Cf⟩ = ½(−2a² − 4a² − 4w) = −3a² − 2w,
  ‖Cf‖² = ½(‖f − SXf‖² + ‖f − SX²f‖²) = 2a² + ⟨f, Xf⟩ + ⟨f, X²f⟩.

If ab = 0, put u = 0; otherwise let w = u·ab. Since w = ⟨X⁻¹f, g⟩ = ⟨τXf, g⟩ = −⟨Xf, g⟩, the τ-odd part of Xf has norm at least |u|a. Hence ⟨f, Xf⟩ ≤ a²√(1 − u²) and ⟨f, X²f⟩ = ⟨τXf, Xf⟩ ≤ a²(1 − 2u²), so ‖Cf‖² ≤ d·a² with d = 4 − 5u²/2 > 0. If a > 0 and Cf ≠ 0, then
  ρ(z) ≤ 5/2 − 2b² − (3a + 2ub)²/d.
The quadratic form 2b² + (3a + 2ub)²/d − (5/4)(a² + b²) in (a, b) has a²-coefficient 9/d − 5/4 ≥ 1 and determinant (27/4 − 15d/16 − 5u²)/d = (3 − 85u²/32)/d > 0, so it is nonnegative, which is (D). If a = 0, then ρ(z) ≤ 5/2 − 2b². If a > 0 and Cf = 0, then ⟨Lz, Cf⟩ = 0 gives 3a = −2ub, and since the form is nonnegative, ρ(z) ≤ 5/2 − 2b² ≤ 5/2 − (5/4)(a² + b²) again. ∎

**Lemma 5.0b (signed-cover bound).** δ_m ≥ 2^{−m} for m ≥ 1.

*Proof.* Let F ∈ ℋ_m = V_{m+1} with SF = F and ‖F‖ = 1. View F as a function on the N = 2^{m+1} strings of length m + 1, odd in the last bit, with ‖F‖² the mean of F² over the uniform law on these strings. Choose v with |F(v)| ≥ 1 and let v* be v with its last bit changed, so F(v*) = −F(v). The graph with edges {w, s(w)} and {w, x(w)} is connected, because G is transitive on each level: s exchanges the two values of the first bit, and the section maps of H at both children are onto G, so transitivity on n bits gives transitivity on n + 1 bits. Take a simple path from v to v*. F does not change along the s-edges, and the x-edges used are distinct, so by Cauchy–Schwarz
  2 ≤ 2|F(v)| ≤ Σ_w |F(x(w)) − F(w)| ≤ N^{1/2}·(N‖(I − X)F‖²)^{1/2} = 2^{m+1}‖(I − X)F‖. ∎
(X acts as composition with x or with x⁻¹, according to the convention; the sum is the same.)

**[E3] Certified gaps (computer-assisted).** κ_m ≥ 0.094 for 1 ≤ m ≤ 17, by the exact integer certificate `code/gap_certificate.py` (§8). It enters only the parenthesis in Theorem 5.6 and a remark in §5.4; no theorem needs it.

### 5.1 The commutator [r, t] and the sign line

**Lemma 5.1.** Let m ≥ 2 and z ∈ ℋ_{m+1}. Then
  β_z([r, t]) = 0  if and only if  P⁺Ωz = 0.  (9)

*Proof.* Write z = (Sa, Sb). The first slot of β_z(U) is (I + AB⁻¹)Sa − AB⁻¹Sb = 2SΩz. Since U = (s, sx³) by Lemma 1.1, the first slot of β_z(r) = β_z(U²) is 2SΩz + 2Ωz = 4P⁺Ωz. Since r = (1, p) and t = (p, 1), the first slot of β_z([r, t]) is 4(I − π(p))P⁺Ωz. It therefore remains to show that
  Fix S ∩ Fix π(p) = {0}  on ℋ_m, m ≥ 2.  (10)
A common fixed vector is (f, f) with f fixed by both B³A³ and A³B³, since p = y³x³ = (B³A³, A³B³). These two words fix the next bit. On bit 0 their two sections, in some order, are (BAB)(A²B²A²) and (B²A²B²)(ABA); on bit 1 they are (ABA)(B²A²B²) and (A²B²A²)(BAB). On either bit the exponent vectors of the two sections modulo 2 are (1, 0) and (0, 1), in some order. So each pair generates the whole image of ⟨A, B⟩ = G on the remaining bits. Indeed that image is a finite 2-group, a proper subgroup lies in a maximal subgroup, a maximal subgroup of a finite 2-group is normal of index 2, and the resulting nonzero map to C₂ cannot kill both words. (For the index: a proper subgroup of a finite 2-group is properly contained in its normaliser, by counting the fixed cosets of its own action.)
The remaining odd space has no invariant vector, also when just one bit remains: on ℋ₀, S = −1, and an invariant vector of ℋ_{k+1} has the form (f, f) with f invariant under the image of H at a child, which is all of G. So both slices of f vanish, which proves (10) and the necessity in (9). Conversely, the induced cocycle of any downstairs cocycle vanishes on W₁ by the section rule, and [r, t] ∈ W₁. If P⁺Ωz = 0, then by (8) z differs from the induced vector L Rz by the gradient C Ωz, which changes no value on [r, t]. ∎

The hypothesis m ≥ 2 is sharp: on ℋ₁, X = −I, so π(p) = I and (10) fails. (This one-line justification is not in the refereed version, where the failure at m = 1 was found numerically.)

**Theorem 5.2.** Let n ≥ 2 and 0 ≤ d ≤ n − 2. Let 𝒦_{n,d} be the subspace of 𝒦_n cut out by the ordered list of equations
  β_z(θ^i [r, t]) = 0,  i = 0, 1, …, d − 1,
one lifted commutator for each depth. Then
  𝒦_{n,d} = T_{n−1} ⋯ T_{n−d} 𝒦_{n−d},  dim 𝒦_{n,d} = 2^{n−2−d}.  (11)
On 𝒦_n these d equations are equivalent to β_z(W_d) = 0. At full depth, 𝒦_{n,n−2} is the line spanned by the harmonic sign class h_n.

*Proof.* Note θ^i[r, t] ∈ W_{i+1}: [r, t] ∈ W₁ because the formal sections of r and t are (1, p) and (p, 1) (§2.1), so those of [r, t] are trivial; this is the case g = h = 1 of (4); and θ maps W_d into W_{d+1} because θ(g) has formal sections (g, μ(g)) and μ preserves every W_d (the formal section maps intertwine μ with μ followed by conjugation by s).

Let d ≥ 1 and z ∈ 𝒦_{n,d}; then n ≥ 3, so Lemma 5.1 applies with m = n − 1. By (9) and (8), z = T_{n−1}z′ with z′ = ΠRz harmonic; z′ is Θ-fixed because RΘ′ = ΘR and Π commutes with Θ. Since θg has sections (g, μ(g)), the first slot of the induced cocycle on θg is the downstairs cocycle on g; correcting either representative by a gradient changes nothing on these relators. Hence z′ ∈ 𝒦_{n−1,d−1}. Repeating proves that 𝒦_{n,d} lies in the right side of (11). Conversely, a d-fold induction kills W_d, and T preserves Θ-fixed harmonic vectors; this gives the reverse containment and the equivalence with β_z(W_d) = 0.

For the dimension: for n ≥ 1, S is a swap, so Fix S has dimension 2^{n−1}, and I − X is injective on Fix S because ℋ_n has no invariant vector. So D has rank 2^{n−1}, and the harmonic space has dimension 2^{n−1}. On ℋ₂, split the preceding S into its eigenvalues σ = ±1: the two blocks have S₂ = swap, X₂ = diag(−σ, σ), τ₂ = −σI. The map ε that exchanges the blocks and swaps their two coordinates commutes with S₂ and X₂ and anticommutes with τ₂. Replacing ε by diag(ε, ε) at each lift keeps these properties. So it anticommutes with Θ, preserves the harmonic space and exchanges its two Θ-eigenspaces. Hence dim 𝒦_n = 2^{n−2} for n ≥ 2, and the injectivity of T gives (11).

The sign class lies in 𝒦_{n,n−2}: h_n is Θ-fixed and harmonic, and its raw vector Lⁿ1 is an n-fold induction, so β_{h_n} kills W_n and hence every W_d with d ≤ n, because the W_d are nested. Since h_n ≠ 0 and dim 𝒦_{n,n−2} = 1, the last claim follows. This does not need a presentation of G by the union of the W_d. In fact β_{h_n} kills every W_d: on E the bottom cocycle β₁ is w ↦ i − j, which is well defined on H by Proposition 1.3, so β₁ is a cocycle of G, and so are its inductions. (This last sentence is not in the refereed version; the proof above needs only d ≤ n − 2.) ∎

*Remarks.* (i) Cutting the list at any fixed depth leaves a whole harmonic space of dimension 2^{n−2−d}. Keeping the equations to depth n − 2 forces the sign class. Theorem 5.2 does not claim that this list is optimal among other choices of relators. (ii) On the control tower, (10) fails on the constants, and the symmetry that halves the dimension is absent.

### 5.2 Bounded depth does not single out the sign class

**Theorem 5.3.** Let d ≥ 0 and k ≥ 1. There is a tower of absolutely irreducible orthogonal representations of G, without invariant vectors and each factoring through a finite level G_n, built by the rules of §5.0, such that on k consecutive steps every input is harmonic, Θ-fixed, kills W_d, and has
  p < 1/5,  ρ > 9/4.  (12)
These cocycles fail a deeper relation, which is located exactly in (13). So they are not counterexamples to any statement about the actual sign class; they show that relations of bounded depth cannot by themselves force sign-class behaviour.

*Proof.* **The plane.** Write the real plane as C, put η = π/2^m with m large, and take
  Sz = z̄,  Xz = e^{2iη} z̄,  τ = I,  h = e^{iη}.
The vector h is X-fixed, hence harmonic and Θ-fixed. The two reflection axes differ, so there is no invariant vector; this persists under induction, because an invariant pair must be (f, f) with Af = Bf = f.

**The dihedral representations D_ψ.** Let D_ψ be C with S = conjugation, X = rotation by ψ and τ = S. By Theorem 2.1(a), G maps onto D∞ by s ↦ σ, x ↦ ρ, so D_ψ is a representation of G for every real ψ. (This use of Theorem 2.1 is not in the refereed version, which obtains the same fact from the divisibility argument below.) On H the rotation exponent is i − j, where (i, j) are the exponent sums of Proposition 1.3. For ψ = 2π/2^a, D_ψ factors through a finite level. Let Γ_l be the kernel of G → G_l, and suppose χ(Γ_l) ⊆ 2^a Z. For g ∈ Γ_{l+1} ⊆ H, the two sections lie in Γ_l and have characters i + 2j and 2i + j by (1); so i ≡ j ≡ 0 mod 2^a. For g ∈ Γ_{l+2}, both sections lie in Γ_{l+1} ⊆ H. Their values of i − j are opposite, by (2), since λ inverts ρ. Their characters sum to 3χ(g), and each is congruent to its own i − j modulo 2^{a+1}, because i + j − (i − j) = 2j. Hence χ(Γ_{l+2}) ⊆ 2^{a+1}Z. Starting from χ(Γ₀) ⊆ Z, i − j vanishes modulo 2^a on Γ_{2a+1}, so D_ψ factors through G_{2a+1}. An induction of a representation that factors through a level factors through the next level.

**The plane is a G-representation.** With ψ = 4η, the isometry Ξz = (e^{−3iη}z, e^{−3iη}z̄) intertwines the plane with a summand of I D_ψ: the two X blocks of I D_ψ are reflections with axes −2η and −4η. So for η = π/2^m every level of the tower built on the plane is a representation of G with finite image.

**Absolute irreducibility.** In the plane, X preserves neither complex eigenline of S. At each lift, the restrictions to H of the two blocks are irreducible, because both section maps H → G are onto. They are inequivalent as long as p acts nontrivially downstairs, because r = (1, p); and s exchanges them. On the plane, π(p) is a nontrivial rotation. One lift up its blocks B³A³ and A³B³ are reflections, since A is a rotation and B a reflection. After two or more lifts, the proof of (10) applies verbatim: the image is still a finite 2-group generated by A and B with no invariant vector. So π(p) never acts trivially.

**The cocycle kills W₁.** Induce the free cocycle with value e^{2iη} at x on D_ψ; it kills W₁ upstairs. Pull it back by Ξ* and take the harmonic representative. The harmonic space of the plane is exactly the X-fixed line, and the component along h is (1 + 2cos 2η)/2 ≠ 0. So β_h kills all of W₁. No vanishing theorem for H¹(G, D_ψ) is used.

**The first failed relation.** Let ω = e^{4iη} and q = e^{3iη} − e^{iη}. The affine maps of β_h at θ(x) and θ(y) have linear parts ω, ω⁻¹ and translations q, ω⁻¹q. At θ(r) and θ(t) the linear parts are ω⁶, ω⁻⁶ and the translations are v, ω⁻⁶v, with v = (1 + ω³)(1 − ω + ω²)q. Thus
  β_h(θ[r, t]) = 2(1 − ω⁻⁶) v ≠ 0  (13)
for m ≥ 3. After j lifts and harmonic projection all of W_{j+1} vanish, while the slot of the all-zero string at θ^{j+1}[r, t] equals (13) on the unnormalised lift. So the first failed formal depth is j + 2.

**Convergence to the control.** As η → 0, the direction of h tends to the constant bottom of the control tower. For every fixed number of lifts, the harmonic projections of these translations converge to the corresponding control projections. This needs an argument, because a singular value tends to 0. For Θ-fixed translations it suffices to project out gradients of S-even, τ-odd primitives, by Θ(I − X) = −(I − X)τ. This domain does not depend on η. At η = 0 the only kernel on S-even primitives is the constant lift of the real axis, which is τ-even. So the restricted gradient stays injective, and its orthogonal range projection varies continuously. Hence p and ρ converge, including at the singular endpoint.

**Conclusion.** In the control, ρ^c_j > 9/4 at every j (§5.0), so (D) (Lemma 5.0a) gives p^c_j < 1/5. Choose η small enough, after fixing the window of k steps starting at level j = d; the inputs there kill W_{d} because j + 1 > d. This proves (12). ∎

**Remark 5.4 (credit).** That dihedral pairs without invariant vectors have fixed-window growth tending to the control value as the angle tends to 0 was already observed in the author's earlier unpublished work. Theorem 5.3 adds finite image, absolute irreducibility, vanishing on W_d, and the location of the first failed relator θ^{j+1}[r, t].

### 5.3 Two projection estimates on the odd modules

Fix a *record* m ≥ 1: δ := δ_m ≤ δ_i for 1 ≤ i ≤ m. A minimiser F₀ in (7) can be chosen τ-even for m ≥ 2: τ commutes with S and preserves ‖(I − X)F‖ because τXτ = X⁻¹, and the symmetry of the proof of Theorem 5.2 commutes with S and X and anticommutes with τ.

In this subsection j counts *down* from m. Recursively write F_j = ιf and put F_{j+1} = P⁺f; each F_j is S-even and τ-even at its own level m − j. Put e_j = 2^j δ, d_j = ‖(I − X)F_j‖ and
  γ_j = ‖(I − Π)F_j‖,  γ′_j = ‖(I − Π′)L F_j‖.
All estimates are used with m − j ≥ 1. From RCf = Df and ΩCf = −(I − P⁺)f,
  d_j ≤ e_j,  ‖(I − P⁺)f‖ ≤ √(5/2) d_j,  ‖F_j‖² ≥ 1 − (5/6)e_j².  (14)
For the last, sum the lost squares (5/2)4^i δ² over i < j.

**Lemma 5.5.** The gradient parts of the descended vectors and of their lifts satisfy
  γ_j ≤ (2/3)^j + c_j δ,  c₀ = 0,  c_{j+1} = (2/3)(√(5/2) c_j + √(17/8) 2^j),  (15)
  γ′_{j+1} ≤ (5/3)γ_j + 2d_j.  (16)

A small defect alone gives no useful bound on the gradient projection by direct inversion when the spectral gap is small. Descent reduces the effect of a low singular value by the factor 2/3 per step.

*Proof of (15).* For an S-even test vector Z downstairs, put u = (u₀, u₁) = Cf, a = Su₀, b = Su₁. Then
  ⟨F_j, D′ιZ⟩ − (3/2)⟨P⁺f, DZ⟩ = (1/4)⟨a + X⁻¹(3a − b), DZ⟩.  (17)
Indeed the vector paired with DZ on the left is (I + X⁻¹/2)Sf − (3/2)P⁺f, and four times it is Sf − 3f + 2X⁻¹Sf. The right side has absolute value at most √(17/8) d_j ‖DZ‖ in the pair norm. Also ‖D′ιZ‖ ≤ √(5/2)‖DZ‖. Induct on (17), starting from |⟨F₀, DZ⟩| = |⟨(I − X⁻¹)F₀, P⁺Z⟩| ≤ δ‖Z‖. This gives
  |⟨F_j, DZ⟩| ≤ (2/3)^j δ ‖Z‖ + c_j δ ‖DZ‖.
The record assumption gives δ‖Z‖ ≤ ‖DZ‖. Taking the dual norm over gradients proves (15).

*Proof of (16).* Write h = P⁺f, v = Cz with z arbitrary, and a, b as above. Then
  ⟨Lh − (5/3)ιf, v⟩ = −(1/12)(⟨Sr₀, v₀⟩ + ⟨Sr₁, v₁⟩),
  r₀ = (5 − X + 4X⁻¹)a + (1 − 4X⁻¹)b,
  r₁ = (5 − 2X + 3X⁻¹)a + (2 − 3X⁻¹)b.  (18)
For a short derivation put f₋ = (I − P⁺)f. Then ⟨h, v₁ − 2v₀⟩ = −⟨h, (I − X)²z⟩ = ⟨SDh, v₁ − v₀⟩, so the left side of (18) equals −⟨SDh, v₀ + 2v₁⟩/6 − 5⟨f₋, v₀ + v₁⟩/6. Insert Dh = Ru, f₋ = −Ωu and Sf₋ = −f₋ to obtain (18). At a spectral value e^{iφ} of X, the squared Frobenius norm of the 2 × 2 Laurent coefficient matrix of (r₀, r₁) in (a, b) is 130 + 20cos φ − 40cos²φ ≤ 132.5. After division by 6 for the pair norm, its operator norm is below 2. So the bilinear form in (18) is bounded by 2d_j‖v‖. Since v is an arbitrary upstairs gradient, (16) follows. ∎

### 5.4 An angle floor, and a single matrix test

**Theorem 5.6.** If δ_m ≤ 1/800 at a record m, then
  a_{m−5} < 0.03  and  M_{m−6} > 2.36.  (19)
Such an m satisfies m ≥ 10 by Lemma 5.0b (and m ≥ 18 by [E3], which gives δ_m > 0.43 for m ≤ 17), so the levels in (19) exist.

*Proof.* Put B_Θ = (I + Θ)/2 and Z_j = ΠB_ΘF_j, the orthogonal projection of F_j onto 𝒦_{m−j} (the two projections commute). Since τF_j = F_j, ‖(I − B_Θ)F_j‖ = d_j/2. Hence
  ‖F_j − Z_j‖² ≤ γ_j² + d_j²/4,  p(Z_j) ≤ (γ_j² + d_j²/4)/‖F_j‖².  (20)
The second inequality bounds p(Z_j) by the squared sine of the angle between Z_j and F_j, because F_j is S-even and Z_j is an orthogonal projection of F_j. The vectors used below are nonzero by (14)–(15).

For j = 5, e₅ ≤ 1/25. In (15), bounding the square roots by 1.582 and 1.458 gives c₅ < 31.57 and γ₅ < 343/2000. By (20), using the weaker denominator 1 − e₅², p(Z₅) ≤ 9173/307200 < 0.03.

For j = 6, e₆ ≤ 2/25, and (16) gives γ′₆ < 439/1200. For any j, ‖LF_j‖² = (5/2)‖F_j‖² − d_j²/2. The part of Π′LF_j coming from (I − B_Θ)F_j is orthogonal to TZ_j by the Θ-intertwining, and its square is at most (5/2)d_j²/4. Using Π′LΠ = Π′L,
  ‖TZ_j‖² ≥ (5/2)‖B_ΘF_j‖² − d_j²/2 − γ′_j².
Divide by ‖Z_j‖² ≤ ‖B_ΘF_j‖². Since the numerator is positive at j = 6,
  ρ(Z₆) ≥ 5/2 − ((439/1200)² + e₆²/2)/(1 − 5e₆²/4) = 3373871/1428480 > 2.36. ∎

**Corollary 5.7.** If a_n ≥ 0.03 for all n ≥ 1, or M_n ≤ 2.36 for all n ≥ 1, then κ_m > 1/1,280,000 for all m.

*Proof.* Otherwise take the first m with κ_m ≤ 1/1,280,000. It is a record, and δ_m = √(2κ_m) ≤ 1/800 by (7). Now apply Theorem 5.6. ∎

An eventual bound can be combined with checked earlier levels, keeping the offset of five or six levels in (19).

**The angle as a directed walk.** On ℋ_{n−1} put Ψ = (A + B)/2 and Ψ₋ = (A − B)/2. Writing a vector of ℋ_n as (u + v, u − v), harmonicity reads (I − Ψ*)u = Ψ₋*v, and p = ‖v‖²/(‖u‖² + ‖v‖²). I − Ψ is invertible: a fixed vector of Ψ is fixed by A and B, by equality in the norm bound, and there is no such vector. So the minimum of p over all harmonic vectors is 1/(1 + ‖Ψ₋(I − Ψ)⁻¹‖²).

The same minimum holds on 𝒦_n. On harmonic vectors P⁺Θz = τP⁺z, since P⁺X⁻¹z = P⁺z. So the two Θ-eigenspaces have orthogonal S-even projections, and the angle is a weighted mean of the angles of the two components. The symmetry from the proof of Theorem 5.2 exchanges the eigenspaces for n ≥ 2, and Θ = I at n = 1. Using Ψ₋*Ψ₋ = I − Ψ*Ψ, for 0 < a < 1:
  a_n ≥ a  ⟺  (I − Ψ)*(I − Ψ) ≥ a(2I − Ψ − Ψ*)
         ⟺  s_min((1 − a)I − Ψ) ≥ a,  (21)
the last because (I − Ψ)*(I − Ψ) − a(2I − Ψ − Ψ*) = ((1 − a)I − Ψ)*((1 − a)I − Ψ) − a²I. At a = 0.03 this gives the equivalence of a_n ≥ 0.03 with the test
  s_min(97I − 100Ψ) ≥ 3 on ℋ_{n−1} = V_n,  that is  ‖97v − 50(Av + Bv)‖² ≥ 9‖v‖² for every v ∈ V_n.  (T)
In terms of c = (I − A)f and e = (I − B)f, the first inequality in (21) reads ‖c + e‖² ≥ 2a(‖c‖² + ‖e‖²) for every f. Since A⁻¹B = X, this is also ‖(I − X)f‖² ≤ 2(1 − a)(‖c‖² + ‖e‖²). So (T) asks for a 3% improvement over the elementary squared triangle inequality for these two gradients. It involves only three signed permutations and no harmonic projection. The choice of representation is essential: on the control tower Ψ has a fixed vector, the inversion of I − Ψ fails, and the minimum angle is 0.

**Relation with the spectral gap.** From (21) and Cauchy–Schwarz, ‖(I − Ψ)v‖ ≥ Re⟨(I − Ψ)v, v⟩/‖v‖, so
  a_n ≥ κ_n/2.  (22)
Hence:
- κ_n ≥ 0.06 at every n implies (T) at every n, by (22);
- (T) at every n implies κ_n > 1/1,280,000 at every n, by Corollary 5.7.

So (T) is not a weaker target than a uniform spectral gap. Up to constants it is the same statement, in an explicit single-matrix form. With a fixed margin the conclusion is immediate: T*T − 9I ≤ 9700(2I − Ψ − Ψ*) for T = 97I − 100Ψ, by Ψ*Ψ ≤ I, so s_min ≥ s > 3 gives κ_n ≥ (s² − 9)/19400 directly. The point of Lemma 5.5 and Theorem 5.6 is that the threshold 3 itself suffices, with no margin.

[C] For n ≤ 12, a_n ≥ 0.1012 and s_min(97I − 100Ψ) ≥ 15.678 (§8, with the values of κ_n). By (22) and [E3], a_n ≥ 0.047 for n ≤ 17. None of this proves a bound for all n.

### 5.5 What a fixed-window bound would prove

**Theorem 5.8.** On the modules V_n,
  inf_n κ_n = 0  ⟺  inf_{n≥1} a_n = 0  ⟺  limsup_n M_n = 5/2.  (23)
If these hold, then for every fixed d ≥ 0 and k ≥ 1 there are arbitrarily high starting levels n and nonzero z ∈ 𝒦_{n,d} such that the k successive vectors z, Tz, …, T^{k−1}z all have angle strictly below 1/5 and all k ratios ρ are strictly above 9/4. All these vectors satisfy the relations defining 𝒦_{·,d}.

*Proof.* **inf κ = 0 implies the other two.** Take records δ = δ_m → 0. For fixed j, (14)–(15) give ‖F_j‖ → 1, d_j → 0 and limsup γ_j ≤ (2/3)^j. Choosing j → ∞ slowly gives unit vectors F at levels l → ∞ with
  SF = τF = F,  ‖(I − X)F‖ → 0,  ‖(I − Π)F‖ → 0.  (24)
For an explicit choice take j = ⌊log(1/δ)/log 3⌋ and l = m − j, and normalise F_j. Then c_j = O(2^j) by (15), and l → ∞ because δ ≥ 2^{−m} (Lemma 5.0b). Both errors are O(δ^ν) with ν = log(3/2)/log 3. Then (20) gives a_l → 0, and (16) at the next descent gives M_{l−1} → 5/2 by the computation in Theorem 5.6. The upper bound M_n ≤ 5/2 holds for all vectors, since ‖Lz‖² ≤ (5/2)‖z‖².

**Conversely,** if M_n → 5/2 along a subsequence, then a_n → 0 there by (D) (Lemma 5.0a). If a_n → 0 along a subsequence, take unit z ∈ 𝒦_n with p(z) → 0. Then ‖(I − X)z‖ ≤ 2√p(z), because τz = X⁻¹z and the τ-odd part of z is S-odd by harmonicity. So ‖(I − X)P⁺z‖ ≤ 4√p(z), whence 2κ_n(1 − p(z)) ≤ 16p(z), and κ_n → 0 along the subsequence. Since every κ_n is positive, this proves (23).

**The window.** We must control the harmonic projection after induction, since a new small singular value could otherwise remove a component of the limit. Take F from (24) and a fixed b ≥ 0. If h^c_b is the unnormalised control harmonic vector, then
  Π_{l+b} L^b F = h^c_b ⊗ F + o(1)  (25)
in the probability norm. Here the tensor notation lists the scalar slots of the control vector, each multiplied by F, and L^b denotes b consecutive induction maps.

First, acting on a ⊗ F with any fixed word at level l + b agrees up to o(1) with applying the control word to a and leaving F alone, because each section acts by a fixed word and (24) applies. Hence the raw lift approximates the control raw lift times F. Subtracting the gradient of a fixed minimising control primitive times F leaves h^c_b ⊗ F + o(1). It remains to show that h^c_b ⊗ F has vanishing gradient projection. For any S-even primitive Z at level l + b with ‖DZ‖ = 1, descend it b times as in §5.3, to a primitive z at level l, with
  ‖Dz‖ ≤ 2^b,  Z = ι^b z + Y,  ‖Y‖ ≤ √(5/2)(2^b − 1).
The estimate sums the norms of the omitted odd parts using Ω, even if ‖Z‖ is very large. Since D*(h^c_b ⊗ F) = o(1) by control harmonicity, the pairing with DY is o(1) uniformly. The other pairing is
  ⟨h^c_b ⊗ F, L^b Dz⟩ = ⟨(L^b)*(h^c_b ⊗ F), Dz⟩ = ‖h^c_b‖² ⟨F, Dz⟩ + o(1),
where the scalar is the pairing of the control raw lift with its harmonic projection. This tends to zero uniformly by (24) and ‖Dz‖ ≤ 2^b. This proves (25).

Now start from Z = Π(I + Θ)F/2, which differs from F by o(1). Its b-fold T-image has the same approximation, by Π′LΠ = Π′L. Take b = d, …, d + k. The norms and angles converge to those at the corresponding control levels, where every inequality is strict (ρ^c > 9/4 by §5.0 and p^c < 1/5 by (D), Lemma 5.0a). So the same strict inequalities hold for sufficiently late records. The b-th image kills W_b by induction, so it lies in 𝒦_{l+b, d} for b ≥ d. This proves the window claim with n = l + d. ∎

**Corollary 5.9 (every fixed-window bound is a gap bound).** Fix d and k. Suppose that at every sufficiently large level n, every nonzero z ∈ 𝒦_{n,d} satisfies either ∏_{i<k} ρ(T^i z) ≤ (9/4)^k or (1/k)Σ_{i<k} p(T^i z) ≥ 1/5. Then inf κ_n > 0.

*Proof.* Contrapositive of Theorem 5.8. ∎

Two points about the quantifiers. (i) The competitors of Theorem 5.8 are produced only along late records, so the bound is needed at every sufficiently large level (or at least at those levels). (ii) The bound must hold on all of 𝒦_{n,d}, not only on the orbit h_n. So a proof through a fixed window and fixed depth over all competitors is, up to constants, a proof of a uniform gap. What remains open by this route are estimates specific to the orbit h_n, or using relations to a depth that grows with n. Corollary 5.9 does not say that the failure of a uniform gap would force anything about the orbit itself.

**Remark 5.10 (three levels do not propagate (T)).** Take S = diag(1, −1) and X the rotation with cos = 55/73, sin = 48/73. This is a genuine representation of G by Theorem 2.1(a) (s ↦ σ, x ↦ ρ in D∞; see the proof of Theorem 5.3), with infinite image since cos⁻¹(55/73) is not a rational multiple of π. Build its tower by (6). At depths 0, 1, 2 the matrix (97I − 50(A + B))*(97I − 50(A + B)) − 9I is positive definite, and at depth 3 it is not (exact rational elimination, §8). Strictness persists under a small change of the angle to a dyadic one, which gives a finite-image example. [C] The minimum angles at the four depths, from the directed-walk formula of §5.4, are 0.0318354, 0.0308532, 0.0376440 and 0.0161643. So no implication "(T) at three consecutive levels ⟹ (T) at the next", valid for all representations of G, can prove (T).

## 6. Amenability: normal subgroups, return probabilities and the spectral radius

*(New in version 3.)* Whether G is amenable is open, and this section does not decide it. It proves that every proper quotient of G is virtually abelian (so a non-amenable G would be just non-amenable), a lower bound for the Følner function that gives return probabilities at most exp(−c n^{0.61}), an explicit upper bound κ_G < 0.1074 for the spectral gap of the simple random walk, and that the closure of G in Aut(T) is tree-conjugate to the closure of an amenable automaton group. So no argument that uses only the closure can prove that G is non-amenable. It also shows that the subgroup L = ⟨B⁴, AB³A⟩, whose freeness would make G non-amenable, is not elementary amenable, using an exact finite certificate.

**Notation inside this section.** Let μ be the uniform measure on {A^{±1}, B^{±1}} and M = ¼Σ_{a=A,B}(R_a + R_a⁻¹) the simple random walk operator on ℓ²(G), where (R_a f)(g) = f(ga). Write μ^{*2n}(1) for the return probability after 2n steps, ρ_G = ‖M‖ = limsup_n μ^{*2n}(1)^{1/2n} for the spectral radius, and
  κ_G = 1 − ρ_G = inf_{‖f‖=1} ¼ Σ_{a=A,B} ‖R_a f − f‖².
By Kesten's criterion [Ke], G is amenable if and only if κ_G = 0. For R ≥ 1 let Fol(R) be the least size of a nonempty finite F ⊂ G with ε_F := max_a |aF △ F|/(2|F|) ≤ 1/R, the maximum over the four generators (Fol(R) = ∞ if there is none). Length |g| is word length in A^{±1}, B^{±1}. St(j) is the pointwise stabiliser of level j. Bits are numbered from 0. For g ∈ St(j), ∂_j(g) is the F₂-valued function on the 2^j prefixes of length j whose value at v is 1 when g flips bit j below v. It is a homomorphism on St(j), and ∂_j(hgh⁻¹) = ∂_j(g)∘h⁻¹. Write ε(g) for the root flip and δ(g) = χ(g) mod 2. For a vertex v, ι_v inserts an automorphism into the subtree below v, as ι₀, ι₁ do in §3, and
  K₀^{(j)} = ∏_{|v|=j} ι_v(K₀).
By Corollary 3.1 and induction, K₀^{(j+1)} ≤ K₀^{(j)} ≤ K₀ ≤ G. The letters m₁, m₂, n₁, n₂, b_i, c_i, U_k, h_v, u, ψ_z and w_i are local to this section, and C denotes the closure of G in §§6.4–6.5 only.

**Two section facts.** Both immediate sections of g ∈ G have root flip δ(g), and their characters sum to 3χ(g). This holds for A = s·(A, B) and B = s·(A², B²) and is preserved by products. Hence every g acts on the first two bits by translation by (ε(g), δ(g)), and squaring gains two fixed levels: if g ∈ St(j), then g² ∈ St(j + 2).

### 6.1 Normal subgroups

**Lemma 6.1.** K₀^{(4)} ≤ K₀′.

*Proof.* By Theorem 3.2, K₀/[H, K₀] ≅ C₄ is detected by q. For g ∈ K₀^{(1)} = K₀ × K₀ both sections lie in K₀, so l(g) = m(g) = 0, and q vanishes on K₀^{(2)}. Hence K₀^{(2)} ≤ [H, K₀]. Since L₀ projects onto H at each child (Corollary 3.1), commuting a lift in L₀ with an element of ι₀(K₀) or ι₁(K₀) gives ι_b([H, K₀]) ≤ [L₀, K₀]; so K₀^{(3)} ≤ [L₀, K₀]. Since K₀ projects onto L₀ at each child, the same argument gives ι_b([L₀, K₀]) ≤ K₀′, so K₀^{(4)} ≤ K₀′. ∎

**Theorem 6.2.** Let 1 ≠ M ⊴ G.
(a) If an element of M moves a vertex of length j, then K₀^{(j+4)} ≤ M.
(b) G/M is virtually abelian, and M is finitely generated.
(c) G is amenable if and only if M is amenable. In particular G, H and K₀ are all amenable or all non-amenable. If G is not amenable, it is *just non-amenable*: every proper quotient of G is amenable.

*Proof.* (a) Let g ∈ M move v, |v| = j, and let h, k ∈ ι_v(K₀). Then [h, g] = h·(gh⁻¹g⁻¹) ∈ M, and gh⁻¹g⁻¹ is supported below g(v) ≠ v, so it commutes with h and k. Hence [[h, g], k] = [h, k], and ι_v(K₀′) ≤ M. By Lemma 6.1, ι_w(K₀) ≤ M for every w four levels below v. Conjugation by a ∈ G sends ι_w(K₀) to ι_{a(w)}(a|_w K₀ a|_w⁻¹) = ι_{a(w)}(K₀), since K₀ is normal in G. As G is level-transitive (Corollary 3.1), K₀^{(j+4)} ≤ M.

(b) An element of St_G(d) whose sections at level d all lie in K₀ is a product of insertions, so K₀^{(d)} is exactly the kernel of the map sending g to its level-d permutation and its sections modulo K₀. So G/K₀^{(d)} embeds in the wreath product (G/K₀) ≀ Sym(2^d). Since H/K₀ ≅ Z² has index 2 in G/K₀, this group is virtually abelian, and so is its quotient G/M by (a). M is finitely generated because K₀^{(j+4)} is (Theorem 3.2) and subgroups of finitely generated virtually abelian groups are finitely generated.

(c) Amenability passes to subgroups and quotients, and is preserved by extensions; G/M is amenable by (b). ∎

This is the standard argument for branch groups [Gr], here run on the weak branching of §3. No proper quotient of G can witness non-amenability.

### 6.2 Return probabilities

**Theorem 6.3.** Put λ = 9/5, d_* = 2 + 1/log₂ λ = 3.179… and a_* = d_*/(d_* + 2) = 0.6138…. There are constants c, C > 0 such that
  log Fol(R) ≥ c R^{d_*} log R  (R ≥ 2),  μ^{*2n}(1) ≤ C exp(−c n^{a_*} (log(2 + n))^{1−a_*}).  (26)

The second bound is still compatible with ρ_G = 1. The proof has two independent costs. A short word can have a very deep first flip in one chosen subtree, but it may act on many other subtrees. A second word, supported entirely in the chosen subtree, removes all this other action in one commutator. The two lengths add rather than multiply.

**Step 1: power flips.** For w ∈ G, ∂₂(w²) is the constant ε(w)δ(w). Indeed, if ε(w) = 1, each immediate section of w² is w|_{1−b}w|_b, of character 3χ(w); if ε(w) = 0, each immediate section of w² is a square, whose root flip at depth 1 is 0. Fix α, β ∈ G with (ε, δ)(α) = (1, 1) and (ε, δ)(β) = (0, 1), and put
  b_i = ∂_{2i}(α^{2^i})  (i ≥ 1),  c_i = ∂_{2i+1}(β^{2^i})  (i ≥ 0).
Then, over F₂, for some functions F_i, J_i of the indicated bits,
  b₁ = c₀ = 1,  b_{i+1}(z) = b_i(z)(z_{2i−1} + F_i(z₀, …, z_{2i−2})),  c_{i+1}(z) = c_i(z)(z_{2i} + J_i(z₀, …, z_{2i−1})).  (27)
To see this, let w ∈ St(j) be the current power and u its section at a prefix v = v′z_{j−1}. Then ∂_{j+2}(w²) at an extension of v is ε(u)δ(u). Here ε(u) = ∂_j(w)(v), the two children of v′ have root flip δ(w|_{v′}), and their δ values sum to δ(w|_{v′}) mod 2. So when ε(u) = 1, δ(u) is z_{j−1} plus a function of the earlier bits; when ε(u) = 0 the product vanishes.

The conditions in (27) fix successively one odd bit (for b) and one even bit (for c), each with coefficient one once the earlier conditions hold. So there is a ray ξ with b_i(ξ) = c_i(ξ) = 1 for all i. At ξ the power α^{2^i} switches the two children of the 2i-prefix of ξ, and β^{2^i} those of the (2i+1)-prefix; the costs are O(2^{j/2}) for bit j. Building a word bit by bit, right-multiplying by the switch whenever the next bit needs correcting, maps ξ's j-prefix to any prefix of length j at cost C 2^{j/2}.

For k ≥ 3,
  U_k := [α^{2^k}, β^{2^{k−2}}] ∈ St(2k),  ∂_{2k}(U_k) = b_{k−1} c_{k−2}.  (28)
Indeed U_k = α^{2^k}·(β^{2^{k−2}} α^{−2^k} β^{−2^{k−2}}), so ∂_{2k}(U_k) = b_k + b_k∘β^{−2^{k−2}}. The power β^{2^{k−2}} fixes the first 2k − 3 bits and flips bit 2k − 3, the last variable of b_k, exactly where c_{k−2} = 1. The support of (28) is a single cylinder of length 2k − 4 times all 16 patterns of the last four bits: the constraints fix the odd bits 1, 3, …, 2k − 5 and the even bits 0, 2, …, 2k − 6 one at a time. Equation (28) says nothing about the action of U_k below level 2k.

**Step 2: a hanging pair.** Put
  m₁ = y x⁻² y⁻² x⁻¹ y x,  m₂ = y x⁻¹ y⁻² x⁻² y x,  n₁ = y⁻¹ x⁻² y⁻¹ x⁻¹ y⁻¹ x²,  n₂ = y⁻¹ x⁻¹ y⁻¹ x⁻² y⁻¹ x².
Then
  m₁ = (m₂, n₁),  m₂ = (m₁, n₂).  (29)
For example, using BA⁻¹ = y, A⁻¹B⁻¹ = x⁻¹y⁻², B⁻¹A⁻¹ = x⁻²y⁻¹ and BA = y²x, the 0-section of m₁ is y(x⁻¹y⁻²)(x⁻²y⁻¹)(y²x) = m₂; the other three sections are similar. Both n₁ and n₂ have exponent sums (i, j) = (−1, −3), so by Proposition 1.3 they fix two levels, and their sections at depth 1 have characters −7 and −5. Hence every section at depth 2 flips the root. Moreover n₁n₂⁻¹ = P[x⁻¹, y⁻¹]P⁻¹ with P = y⁻¹x⁻¹. The element f = [x, y] = ([A, B], [B, A]) fixes three levels and flips bit 3 below every prefix: [A, B] = yxy⁻² has (i, j) = (1, −1), so it fixes two levels, and its depth-1 sections have odd characters. This property is invariant under conjugation, so it holds for n₁n₂⁻¹ as well. Hence at every vertex bc of length 2, the sections of n₁ and n₂ flip the root and have complementary δ. (This derivation of the section types from Proposition 1.3 is not in the refereed version, which checks these identities by direct multiplication.)

By (29), m₁ and m₂ fix every vertex v = 0^l 1 b c, and their sections there are n₁|_{bc} and n₂|_{bc} in an order set by the parity of l. Taking the one with odd character, and the product of the two, gives words α_v, β_v of length bounded independently of l, b, c that fix v and induce there elements of types (1, 1) and (0, 1).

**Step 3: short paths.** Let D_j be the diameter of the level-j Schreier graph. Then
  D_j ≤ 2^{O(√j)}.  (30)
Let T_i be the least length of a word sending the ray 0^∞ to a ray whose first 1 is at bit i. If w does this at bit i, then w(0^∞) begins 0^i 1 b c. By Step 1 applied to α_v, β_v at v = 0^i1bc, a word h in m₁, m₂ of length C 2^{L/2} fixes v and changes exactly the L-th following bit of w(0^∞) while keeping the first L − 1. Then w⁻¹hw makes the first change at bit i + 2 + L, so
  T_{i+2+L} ≤ 2T_i + C 2^{L/2}  (L ≥ 1).
With step L ≈ √j, at most √j + 1 steps reach any i ≤ j, so all T_i with i ≤ j are 2^{O(√j)}. Right-multiplying by these switches from the zero ray, as in Step 1, proves (30). The bound (30) is far from sharp, but it suffices: below, all transport costs are 2^{o(k)}.

**Step 4: an exact lift at cost O(λ^d).** Every fixed g ∈ G has, for each d, a word of length O(λ^d) that fixes 0^d and has section exactly g there. The constant depends on g. Write a₀ = A⁻¹ and b₀ = B⁻¹ in this step only. The substitution
  A ↦ a₀B = x,  B ↦ Ba₀ = y,  a₀ ↦ b₀A = x⁻¹,  b₀ ↦ Ab₀ = y⁻¹
turns a word into a word fixing the first bit with that word as its 0-section, since x|₀ = A and y|₀ = B. Compress it: for each occurrence of BA in the input, use AA in place of the lifted pair yx, and for a₀b₀ use a₀a₀ in place of x⁻¹y⁻¹. This is exact since yx = A². For a freely reduced input, let n be its length, t the number of sign changes between adjacent letters, and c the number of changes between the classes {B, a₀} and {A, b₀}. A sign change and a class change at the same place would be an inverse pair, so t + c ≤ n − 1. The compressed pairs are exactly the class changes from {B, a₀} to {A, b₀}, so their number e satisfies |2e − c| ≤ 1. Counting before free reduction gives
  n′ = 2n − c + O(1),  t′ = 2n − 2c − t + O(1),  c′ ≥ t − c − 1.
For V = n − t/10 − 7c/25 this gives
  V′ ≤ (9/5)n − (9/50)t − (13/25)c + O(1) ≤ (9/5)V + O(1),
since 13/25 ≥ (9/5)(7/25). Free reduction only lowers V: deleting an inverse pair saves two letters and destroys at most three changes of each kind, and −2 + 3/10 + 21/25 < 0. On reduced words V ≥ (18/25)n. Iterating d times proves the claim. (Computation shows that iterated reduced lifts grow at a rate of about 1.797 per step, so λ = 9/5 is close to optimal for this lift.)

**Step 5: exactly rigid words.** For every vertex v of length d there is h_v of length O(λ^d), supported below v, whose section at v fixes four levels and flips bit 4 below every prefix. First take v = 0^d. For d = 0, 1, 2, 3 use h_v = ι_{v0}(f). This fixes four levels below v and flips bit 4 at least below the prefix 0000. Suppose h_v has this weaker property, and put w = 0000. By Step 4 choose g fixing v with g|_v = ι_{w0}(f). Then [h_v, g] is supported below vw: outside v both factors act trivially, and inside v its section is ι_{w1}(f′)ι_{w0}(f⁻¹), where f′ is a conjugate of f. Both factors fix three levels and flip bit 3 everywhere below their vertices, so [h_v, g] has the strong property at vw. Its length obeys L_{d+4} ≤ 2L_d + Cλ^d, which is O(λ^d) since λ⁴ > 2. For other v of the same length, conjugate by a word of length D_d = 2^{O(√d)}.

**Step 6: the two costs add.** Fix a large k and put
  d = ⌊k/log₂ λ⌋,  m = d + 2k,  v = 0^{d−3}100.
Apply (28) at v with α_v, β_v of Step 2, and call the resulting word U. It fixes v, acts there by U_k, and has length O(2^k). Put u = [U, h_v]. Both factors of (Uh_vU⁻¹)h_v⁻¹ are supported below v, where the section is U_k times a conjugate of U_k⁻¹. So u ∈ St(m), and ∂_m(u) is the indicator of two disjoint cylinders of length m − 4 inside v: the cylinder of (28) and its image under h_v. Their first difference is at bit d + 4, because h_v changes bit 4 of the relative prefix, whose length 2k − 4 exceeds 4. The length of u is O(2^k + λ^d) = O(2^k). By (30) the first cylinder can be moved to any prefix of length m − 4 with bit d + 4 equal to 0, at extra cost 2^{o(k)}, and then the second cylinder has bit d + 4 equal to 1. Call the 2^{m−5} prefixes of length m − 4 with bit d + 4 equal to 0 the *sites*. The other half of the level absorbs the unwanted cylinders.

**Step 7: k + 1 independent binary digits per site.** For each site choose an extension z of length m, and let u_z be the transported u, so that ∂_m(u_z) is 1 on the site's cylinder C_z and on one cylinder in the other half. Transport a bounded word with section of type (0, 1) at 0^{m−3}100 (Step 2) to a word g fixing z, at cost 2^{o(k)}. Then g fixes both children of z, and
  b_z = χ(g|_{z0}) − χ(g|_{z1})
is odd, since the two characters sum to 3χ(g|_z), which is odd. For 0 ≤ i ≤ k put
  v_i = [g^{2^i}, u_z],  w_i = [v_i, u_z].
Then v_i ∈ St(m), w_i ∈ St(m + 1), and on St(m + 1) the additive coordinates ψ_{z′}(h) = χ(h|_{z′0}), one for each chosen z′, satisfy
  ψ_z(w_i) = 2^{i+1} b_z,  ψ_{z′}(w_i) = 0  (z′ ≠ z).  (31)
Indeed g fixes z, so it preserves C_z and keeps the other cylinder of u_z in the other half. On C_z the two flips in v_i cancel. Expanding the commutator, the sections of v_i at z0 and z1 have characters 2^i b_z and −2^i b_z, and commuting once more with u_z, which swaps z0 and z1, takes the difference. At every other chosen z′ both v_i and u_z fix both children, so the sections of w_i there are commutators, of character 0. Each w_i has length O(2^k).

**Step 8: entropy.** Give a finite nonempty F ⊂ G its uniform law. Write each g ∈ F as g = ht with h ∈ St(m + 1) and t a fixed representative of the right coset St(m + 1)g. Record t and the binary digits 1, …, k + 1 of every ψ_z(h). Order these digits site by site, least significant first. Left multiplication by w_i adds 2^{i+1}b_z to ψ_z, with b_z odd. So it toggles digit i + 1 at z and changes neither t, nor the lower digits at z, nor any digit at another site; higher digits at z may change. Let p be the conditional probability that the selected digit is 1, given t and all digits earlier in the order. Since w_i toggles that digit and fixes everything it is conditioned on, E|2p − 1| is at most the total variation distance between the uniform laws on F and on w_iF, which is at most |w_i| ε_F ≤ C 2^k ε_F. Binary entropy is at least 1 − |2p − 1| in bits. The chain rule over the ordered digits gives
  log₂|F| ≥ 2^{m−5}(k + 1)(1 − C 2^k ε_F).  (32)
No commutation between words at different sites is used. Take k largest with C 2^k ≤ R/2. Since m ≥ d_* k − 1, (32) proves the first bound of (26) for large R, and small R are absorbed in the constants.

**Step 9: return probabilities.** Inverting the first bound of (26), with ℒ(N) = log(e²N),
  ε_F ≥ c (log ℒ(|F|)/ℒ(|F|))^{1/d_*}  for every finite nonempty F.  (33)
Let Q = (I + M)/2, u_j = Q^j δ₁, A_j = ‖u_j‖² and v = (u_j − A_j/4)₊. Then |supp v| ≤ 4/A_j and ‖u_j − v‖² ≤ A_j/4, since ‖u_j‖₁ = 1. Put Y_j = log(4e³/A_j). Applying (33) to the level sets of v² and integrating gives
  Σ_a ‖v² − (av)²‖₁ ≥ c (log Y_j/Y_j)^{1/d_*} ‖v‖².
Each term is at most 2‖v‖‖v − av‖, and ‖v‖ ≥ √A_j/2. Truncation decreases the Dirichlet energy and 0 ≤ Q ≤ I, so
  A_j − A_{j+1} ≥ ⟨u_j, (I − Q)u_j⟩ ≥ c A_j (log Y_j/Y_j)^{2/d_*}.
So Y_{j+1} − Y_j ≥ c(log Y_j/Y_j)^{2/d_*}, and summing gives Y_n^{1+2/d_*} ≥ c n (log Y_n)^{2/d_*}. Discard the logarithm to get log Y_n ≥ c′ log n, then substitute back. Every generator flips the root, so the walk is bipartite and the spectral measure of M at 1 is symmetric about 0. On [0, 1], t ≤ (1 + t)/2, so μ^{*2n}(1) ≤ 2A_n. This proves (26). ∎

*Remarks.* (i) The commutator [A^{2^k}, x^{2^{k−2}}] of (28) alone, transported to all prefixes of length 2k − 4, already gives log Fol(R) ≥ cR² and μ^{*2n}(1) ≤ C exp(−c√n). (ii) An argument of this type cannot prove amenability or non-amenability by itself. There are at most 1 + 4 + ⋯ + 4^R words of length at most R, so the number of independent binary coordinates that such words can toggle is bounded for each R. For a fixed boundary ratio this gives lower bounds on |F| only up to a finite size.

### 6.3 The spectral radius

**Proposition 6.4.** ρ_G > 0.8926, that is, κ_G < 0.1074.

*Proof.* G is a quotient of P = ⟨s, x | s² = 1⟩ ≅ C₂ ∗ Z (§0), with A = sx and B = sx². We build finitely supported trial functions on P and push them to G.

1. **Pushing forward.** For real functions f₁, f₂ on P, let F(g) = (f₁(g)² + f₂(g)²)^{1/2}. By Cauchy–Schwarz in R², F(g)F(ga) ≥ f₁(g)f₁(ga) + f₂(g)f₂(ga), and ‖F‖² = ‖f₁‖² + ‖f₂‖². Then push F to G by taking the ℓ² norm over each fibre of P → G. Since g ↦ ga is a bijection between fibres, Cauchy–Schwarz again can only increase each ⟨F, R_aF⟩. So ρ_G is at least the combined Rayleigh quotient Σ_k⟨Mf_k, f_k⟩/Σ_k‖f_k‖².

2. **The Cayley graph of P.** P is a tree of lines g⟨x⟩ joined by s-edges. Each right multiplication by A = sx or B = sx² crosses exactly one s-edge and then moves 1 or 2 steps along the new line. On a line entered through an s-edge, label the arrival point 0 and the other points by their x-powers. For real f, ⟨Mf, f⟩ = ½(⟨f, R_Af⟩ + ⟨f, R_Bf⟩). This is a sum over s-edges. Across the edge at position i of a line with values f_•, to a child line with values f′_•, the four moves (A and B from i, and A and B from the child's 0 back to i + 1 and i + 2) contribute v_iᵀ J t′. Here v_i = (f_i, f_{i+1} + f_{i+2})ᵀ, t′ = (f′₀, f′₁ + f′₂)ᵀ and J exchanges the two coordinates.

3. **The profile.** On each occupied line, for a parameter t = (a, c)ᵀ, put the values
  a/25, 2a/25, a/5, 2a/5, a, c/2 + 2a/25, c/2 − 2a/25, 9c/50 − a/50, 2c/25, c/25
at positions −4, …, 5, and 0 elsewhere. Then v₀ = t. Take two functions with root parameters (1, 1)ᵀ and (0, 1/√2)ᵀ, so that their summed parameter moment is M₀ = [[1, 1], [1, 3/2]]. On the root line ignore the s-edge at its own point 0. Whenever the parameters of one generation have summed moment M₀, the sums over both functions and all lines of the generation are
  D = Σ f_i² = 2.0246,  R₁ = Σ f_i f_{i+1} = 1.5848,  R₂ = Σ f_i f_{i+2} = 1.0934,
  W = Σ_{i≠0} v_i v_iᵀ = [[D − 1, R₁ + R₂ − 1], [R₁ + R₂ − 1, 2D + 2R₁ − 3/2]].
These decimals are exact.

4. **Propagation.** Give the child at position i ≠ 0 the parameter t′ = Rv_i, with R = M₀^{1/2} O W^{−1/2} and O orthogonal maximising tr(JRW). Then RWRᵀ = M₀, so the next generation again has moment M₀. The edge sum per generation is tr(JRW) = T, the sum of the singular values of W^{1/2}JM₀^{1/2}, and
  T² = tr(WJM₀J) + 2√(det W · det M₀) = 10.6121 + 2√(det W/2) > 13.07,  det W = 76078181/25000000.
Keep N = 2000 generations, including the root, and give the last generation no children. The functions are finitely supported, and their combined Rayleigh quotient is (N − 1)T/(2ND) > 0.8926. (In exact arithmetic it is 0.89269…; see §8.) By step 1, ρ_G > 0.8926. ∎

The trial lives in P, so it also bounds ρ(C₂ ∗ Z) for these generators from below. Since G is a quotient of P, ρ_G ≥ ρ(P) [Ke]. [C] A numerical computation of ρ(P) by excursion generating functions gives ρ(P) ≈ 0.893852, which would give κ_G ≤ 0.1062. This value is not interval-certified and is not used anywhere in this note. (This paragraph is not in the refereed version.)

**Remark 6.5 (a conditional lower bound).** Let L = ⟨B⁴, AB³A⟩. If L is free of rank two, then
  κ_G ≥ 2(1 − √3/2)/(29 + 3√65) > 0.005.
Indeed, the restriction of the regular representation of G to L is a multiple of the regular representation of L, so Kesten's value √3/2 for the free group on two generators gives Σ_{u = B⁴, AB³A}‖R_u f − f‖² ≥ 4(1 − √3/2) for unit f. With a = ‖R_A f − f‖ and c = ‖R_B f − f‖, the two displacements are at most 4c and 2a + 3c. So the sum is at most 4a² + 12ac + 25c² ≤ ((29 + 3√65)/2)(a² + c²), and a² + c² = 4κ(f) in the normalisation above. Whether L is free is open; §6.5 shows that it is not elementary amenable.

**Computation 6.6 (balls).** [C] The ball of radius 16 in the Cayley graph of G with respect to A^{±1}, B^{±1} coincides with the ball of radius 16 of P = C₂ ∗ Z: no two distinct elements of P of length at most 16 are equal in G. So every relator of G of length at most 33 is a consequence of s² = 1, and μ^{*2n}(1) agrees with the return probability on P for 2n ≤ 32. The word
  AbABAbaBBAbaBAbABabaBaBabbABabaBAb  (a = A⁻¹, b = B⁻¹),
of length 34, is trivial in G but not in P. So the shortest relators of G not implied by s² = 1 have length 34. Agreement on balls says nothing about amenability: the amenable finite quotients G_n also agree with G on balls of any given radius once n is large. (This computation was not refereed; `check.sh` reruns it, see §8.)

### 6.4 An amenable group with the same closure

Change only the right section of x: put
  x′ = (A′, s),  A′ = sx′,  G′ = ⟨s, x′⟩.
(Here G′ is a new group, not a derived subgroup.)

**Theorem 6.7.**
(a) G′ is amenable.
(b) For k ≥ 3 and e = 2k − 4, [(A′)^{2^k}, (x′)^{2^{k−2}}] = ι_{0^e}([(A′)⁴, x′]), an element of infinite order. (34)
(c) There is an automorphism T₀ of the binary tree, fixing the first bit, with T₀ C T₀⁻¹ = C′ and T₀ s T₀⁻¹ = s, where C and C′ are the closures of G and G′ in Aut(T). (The same statement for every pair of positive integers p, q with p + q odd is Theorem 2 of our note [MacAulay's conjecture](../macaulay-conjecture/NOTE.md).)

*Proof.* (a) A′ = s·(A′, s), and s has trivial sections. So A′ has at most two nontrivial sections on each level and finitely many states, and s and A′ are bounded automata. The group of bounded automatic automorphisms is amenable [BKN, Thm 1.2].

(b) We have (A′)² = (x′, y′) with y′ = sx′s, and (x′)² = ((A′)², 1). So for i ≥ 1 the power (A′)^{2^{i+1}} has sections ((A′)^{2^i}, 1, 1, (A′)^{2^i}) at the four vertices of length 2. Hence, on level e, (A′)^{2^k} has section (A′)⁴ at the prefixes made of equal successive pairs, and the identity elsewhere. The power (x′)^{2^{k−2}} acts nontrivially only on prefixes with z₀ = 0 and equal shifted pairs (1, 2), …, (e − 3, e − 2), with section x′ or y′ there. The two sets of prefixes meet only at 0^e, where the second section is x′. The commutator [(A′)⁴, x′] has section (A′)² at 00, since x′ exchanges 00 and 01 and (A′)⁴ is trivial at 01, so it has infinite order. In particular, the power identities of Step 1 and genuine rigid commutators at cost O(2^k) do not by themselves force non-amenability.

(c) Treat both groups at once. For b ∈ {2, 0} let x_b = (sx_b, sx_b^b) and G_b = ⟨s, x_b⟩, so that G₂ = G and G₀ = G′, and put ℓ = 1 + b and e_b = 1 − b. For a word g in s, x_b let χ(g) be its exponent sum in x_b and δ = χ mod 2.

*A formal identity.* The immediate sections of g have character sum ℓχ(g), and the second bit is translated by δ. Moreover
  2Σ_{p=0,1} χ(g|_{p0}) = ℓ²χ(g) + ℓ e_b δ(g).  (35)
To see this, write g = s^ε h with h a word in x_b, y_b = sx_bs and their inverses. Each letter contributes one sx_b and one sx_b^b across the two children, or their inverses, and they alternate the next input bit j together. A positive letter contributes ℓc_j to the undoubled sum, and a negative letter −ℓc_{1−j}, where (c₀, c₁) = (1, b). So the doubled contribution is ±ℓ² + ℓe_b(−1)^j. The alternating part sums to ℓe_bδ, and the leading s has no sections.

*Divisibility and a dihedral quotient.* If g fixes n bits, then 2^{⌊n/2⌋} divides χ(g), by induction using (35), since δ = 0 for n ≥ 2 and ℓ is odd. So χ is well defined on G_b and extends continuously to the closure, with values in Z₂. On n bits, x_b has order exactly 2^{⌊n/2⌋}. There is a dihedral quotient with rotation R of this order and reflection S, given by
  Δ(g) = S^ε R^l,  l = (ℓχ(g) − 2χ(g|₁))/e_b.  (36)
It is the formal map s ↦ S, x_b ↦ R, and it descends by the divisibility just proved, applied also to the section at 1, which fixes n − 1 levels.

*Fibre product.* In the action on n + 1 bits, n ≥ 1, the first-level stabiliser consists, through its two sections, of exactly the full fibre product of two copies of the n-bit group over this dihedral quotient, glued by
  R ↦ R⁻¹,  S ↦ SR^ℓ.  (37)
Indeed the section pairs of the generators are (u, v) and (v, u) with u = sx_b and v = sx_b^b. Each projection is onto, since b − 1 = ±1. The two kernels of the projections are equal by symmetry, and modulo them the pairs form the graph of an automorphism exchanging u and v. That automorphism must invert x_b and send s to sx_b^ℓ. The involution relation forces s to invert x_b^ℓ, hence x_b, since the order of x_b is a power of 2. So the common quotient is at most the dihedral group above, and it equals it because (37) exchanges the images of u and v. By induction, G_n and G′_n have the same order for every n (§8 checks this for n ≤ 9).

*The conjugator.* Define 2-adic constants, for i ≥ 0,
  c_i = 3^{−i},  d_i = −3^{−i−1},  t_i = (1 − 3^{−i})/2,  r_i = 2t_i,
and tree automorphisms fixing the first bit by
  T_i = (T_{i+1}, (x′)^{t_i} T_{i+1}).
The 2-adic powers are taken in the procyclic closure of ⟨x′⟩, and each finite truncation is uniquely defined. Put F_i(g) = T_i g T_i⁻¹. We claim that F_i maps C onto C′ and satisfies
  χ′(F_i(g)) = c_i χ(g),  l′(F_i(g)) = d_i l(g) + r_i ε(g).  (38)
We prove membership and (38) at all indices i together, by induction on the depth n, reading both coordinates modulo 2^{⌊n/2⌋}. Depths 0 and 1 are immediate. The new section at p is
  (x′)^{(p⊕ε)t_i} F_{i+1}(g|_p) (x′)^{−p t_i}.
For the gluing (37) it suffices to check s and x. For s the two sections are opposite powers, as required. For x, the two section images in the dihedral quotient are reflections with indices r_{i+1} + d_{i+1} and r_{i+1} + 2d_{i+1} − 2t_i. Their sum is 1, which is exactly the gluing (37) for b = 0. Since the orders agree, F_i is onto at each depth.

For the extra digit of χ at even depth, apply (35) in the target. Each T_i fixes two bits, and the grandchild at input p0 has output bits (p ⊕ ε, δ) under g. The correcting grandchild sections of T_i contribute δ(−t_i + 2t_{i+1}) in total to the target character sum at p0. The rest is the original sum scaled by c_{i+2}, by induction. Since (35) reads 9χ − 3δ in the source and χ′ + δ in the target, the identities
  9c_{i+2} = c_i,  −3c_{i+2} − 2t_i + 4t_{i+1} = 1
give the first formula of (38). At child 1 the character transforms as c_{i+1}χ(g|₁) − εt_i modulo the child precision, and substituting in (36) gives the second formula. This completes the induction. ∎

**Corollary 6.8.** The closure C of G contains a dense, finitely generated, amenable subgroup, namely T₀⁻¹G′T₀. So no argument that uses only the closure C, as a closed subgroup of Aut(T) up to conjugacy, can prove that G is non-amenable. This covers level orders, Hausdorff dimension and the branch structure of the closure. Such an argument must use the marked discrete group.

The conjugation does not identify the marked groups, and transfers no spectral radius between their walks. The right section of x′ has order two, while that of x is B, of infinite order. Conjugation by T₀ preserves the order of this section, because T₀ and x both fix the first bit. At the finite levels, x ∉ G′_n for 5 ≤ n ≤ 9 (§8). Compare Kionke and Schesler [KS], who construct amenable and non-amenable finitely generated groups with isomorphic profinite completions. (The comparison with [KS] is not in the refereed version.)

### 6.5 The subgroup L = ⟨B⁴, AB³A⟩

By Remark 6.5, freeness of L would make G non-amenable. Write C for the closure of G in Aut(T), 𝔇 for the closure of K₀ and L̄ for the closure of L. Let S = St_{L̄}(7), and let π_i: S → C be the section at the vertex i, for the 128 vertices of level 7.

**Lemma 6.9 (the closure).**
(a) χ extends to a continuous character C → Z₂, and every continuous homomorphism C → Q₂ is a multiple of χ.
(b) On the closure H̄ of H, the pair of section characters (χ(h|₀), χ(h|₁)) has kernel exactly 𝔇.
(c) C is a pro-2 group with Frattini subgroup Φ(C) = St_C(2). So a closed subgroup that maps onto C/St_C(2) ≅ (Z/2)², by (ε, δ), is all of C.
(d) Every continuous homomorphism St_C(2) → Q₂ is a linear combination of the four characters g ↦ χ(g|_{ab}), a, b ∈ {0, 1}, and these span a space of dimension at most 3.
(e) Every nontrivial closed normal subgroup of C contains ∏_{|v|=j} ι_v(𝔇) for some j.

*Proof.* (a) Divisibility (Lemma 0.1, or (35)) makes χ continuous. A continuous homomorphism to the torsion-free group Q₂ kills s, so it is determined by its value at x.

(b) H̄/𝔇 is abelian and topologically generated by x and y, so it is a quotient of Z₂². The section characters send x ↦ (1, 2) and y ↦ (2, 1), and this matrix is invertible over Z₂.

(c) The level groups are 2-groups. C is topologically generated by two elements, so C/Φ(C) has dimension at most 2, and C/St_C(2) ≅ (Z/2)² by the translations (ε, δ). So Φ(C) = St_C(2).

(d) Let φ: St_C(2) → Q₂ be continuous. By the fibre theorem (2), both child projections of St_G(2) are onto H: given h ∈ H, choose h′ ∈ H with image λ(h̄) in Q, which is possible since λ preserves the image ⟨ρ⟩ × C₃ of H. So conjugation by St_C(2) induces all of H̄ on ι₀(𝔇). Then φ∘ι₀ is an H̄-invariant character of 𝔇, so it vanishes on the closure of [H, K₀]. By Theorem 3.2 this has finite index in 𝔇, so φ∘ι₀ = 0, and likewise φ∘ι₁ = 0. So φ vanishes on 𝔇 × 𝔇, which by (b) is the common kernel of the four characters on St_C(2). The image of St_C(2) under the four characters is a closed subgroup of Z₂⁴, so it is a Z₂-submodule, and φ is the restriction of a linear functional. Finally, for g = (g₀, g₁) ∈ St_C(2) both g_b lie in H̄, and by (2) their coordinates i − j are opposite, since λ inverts ρ. This is one linear relation among the four characters, which are determined by the abelian coordinates through (1). (This proof of (d) is not in the refereed version, which states (d) without the invariance argument.)

(e) The proof of Theorem 6.2(a) works in C, with closed derived subgroups, using Lemma 6.1 and continuity. ∎

**Theorem 6.10.**
(a) L acts on level 7 through a group of order 16. Each of the 128 sections π_i is onto C, and their kernels are pairwise distinct; none contains another.
(b) L̄ contains ∏_{|v|=d} ι_v(𝔇) for some d ≥ 7.
(c) The continuous homomorphisms S → Q₂ form a space of dimension 15, although S is topologically generated by 17 Schreier generators.
(d) L is not elementary amenable.

*Proof.* (a) The certificate `verify_L9.py` (§8) works with exact integers on level 9. It builds the 16-element Schreier transversal of L on level 7 and its 17 Schreier generators, which topologically generate S. It reads each χ(g|_i), |i| = 7, as one ninth of the sum of the four characters two levels further down, since the section characters sum to 3χ at each level. It certifies the following.
- For every i, the images of the Schreier generators in C/St_C(2) span (Z/2)². The root flip of π_i(g) is the parity of the sum of the characters at i and its sibling, and the second-bit translation is the parity of χ(g|_i). So π_i is onto, by Lemma 6.9(c).
- The 128 × 17 matrix of values χ(π_i(g)) has rank 15.
- Whenever the columns of two vertices i ≠ j are proportional, the eight characters at the four vertices two levels below i and j, evaluated on the squares and commutators of the Schreier generators, have rank greater than 3.

Suppose ker π_i = ker π_j. Then π_j = α∘π_i for a continuous automorphism α of C, so χ∘α is a multiple of χ by Lemma 6.9(a), and the two columns are proportional. The squares and commutators lie in Φ(S), so π_i maps them into Φ(C) = St_C(2), which α preserves. By Lemma 6.9(d), all eight characters are then functionals of π_i(g) in a space of dimension at most 3, contradicting the certificate. If ker π_i ⊆ ker π_j, then π_j factors through a continuous surjection C → C, which is injective because a finitely generated profinite group is Hopfian: pullback permutes its finitely many open normal subgroups of each index, and these intersect trivially.

(b) Fix i. For j ≠ i, π_i(ker π_j) is a closed normal subgroup of C, nontrivial by (a). By Lemma 6.9(e), each contains ∏_{|v|=d_j} ι_v(𝔇) for some d_j. The closed commutator of two such products contains a deeper one, by Lemma 6.1 and continuity. So the iterated closed commutator Y_i of the groups ker π_j, j ≠ i, maps under π_i onto a group containing a deep product of copies of 𝔇. Since [X, Y] ≤ X ∩ Y for normal X and Y, Y_i lies in every ker π_j, j ≠ i, so Y_i = ι_i(π_i(Y_i)). Take a common depth over the 128 vertices.

(c) Let φ: S → Q₂ be continuous. It vanishes on the product in (b): for |v| = d, the stabiliser of v in S maps onto C through the section at v (π_i is onto, and vertex stabilisers of C map onto C through their sections), so φ∘ι_v is a C-invariant character of 𝔇, which vanishes as in the proof of Lemma 6.9(d). On the open subgroup of S fixing level d + 1, the portrait g ↦ (χ(g|_v))_{|v|=d+1} has kernel exactly that product, by Lemma 6.9(b). So φ is a linear functional of the portrait there. Average it over the finite permutation image of S on level d + 1; conjugation permutes the portrait entries. Below each vertex of level 7 there is a single S-orbit, since π_i is onto C, which is level-transitive. The averaged functional is therefore a combination of the sums over these orbits, 3^{d−6}χπ_i. A character vanishing on an open subgroup vanishes, so the space is spanned by the 128 characters χπ_i, and its dimension is the rank 15 from (a).

(d) Let 𝒱 be the class of closed subgroups V ≤ C that are supported in a nonempty union Y of cylinders of some depth e and contain ι_w(𝔇) for each of these cylinders w.
1. Each V ∈ 𝒱 is topologically finitely generated. The product of the copies of 𝔇 is, by Theorem 3.2, and the quotient embeds in a finite permutation extension of copies of C/𝔇, which is virtually Z₂².
2. Every nontrivial closed normal subgroup N of V ∈ 𝒱 lies in 𝒱. The orbits of V on the rays through Y are clopen and finite in number. This is because 𝔇 fixes three levels and its sections at depth 3 map onto C, which is transitive on the rays of the binary tree. In each orbit on which N moves a point, take a deep moved vertex. Double commutators with the copy of 𝔇 there, as in Theorem 6.2(a), give a full copy of 𝔇 four levels further down. Conjugating by V and passing to a common depth covers the orbit. Outside these orbits N acts trivially.
3. No V ∈ 𝒱 has a dense elementary amenable subgroup. Use the hierarchy of elementary amenable groups that starts from finite and abelian groups and closes under extensions and directed unions; its classes are closed under subgroups. Suppose some V ∈ 𝒱 has a dense elementary amenable subgroup. We may take it finitely generated, by choosing elements that span V/Φ(V), which is finite by step 1. Among all such pairs, choose Λ ≤ V of least class. Λ is infinite and nonabelian, since V ⊇ ι_w(𝔇) and K₀ is nonabelian (Remark 3.3). A finitely generated directed union is attained at one stage, so Λ is an extension of a group of lower class by a normal subgroup N of lower class. If N = 1, Λ itself has lower class. Otherwise the closure of N is a nontrivial closed normal subgroup of V, so it lies in 𝒱 by step 2. It contains N as a dense subgroup, and hence a finitely generated dense subgroup of lower class. Either way, minimality is contradicted.
4. By (b), L̄ ∈ 𝒱 (with Y the whole tree), and L is dense in L̄. So L is not elementary amenable. ∎

*Remarks.* (i) This uses no passage of amenability to or from the closure. Whether L is amenable, or free, is open. A relation of L̄ in the pro-2 sense need not come from a word, so (c) does not show that L is not free. (ii) A free pro-2 group of rank r has open subgroups of index 16 that are free pro-2 of rank 1 + 16(r − 1). L̄ is topologically generated by two elements, so r ≤ 2 and the rank would be 17 or 1. So (c) shows that L̄ is not a free pro-2 group. (Remark (ii) is not in the refereed version.)

## 7. Questions

- Is G amenable? Equivalently (Theorem 6.2), is K₀ amenable? Is κ_G > 0?
- Is L = ⟨B⁴, AB³A⟩ free? Is the hanging pair J = ⟨m₁, m₂⟩ of §6.2 free? Either would make G non-amenable.
- Do the level Schreier graphs on V_n have a uniform spectral gap? Equivalently (Theorem 5.8), is inf a_n > 0? Does the matrix test (T) of §5.4 hold at every level?
- Is every action relation of G already formally trivial at some depth? Equivalently, is E/W ≅ H?

## 8. Computations

All eleven checks are deterministic and together run in about six minutes.
- `code/sections.py` (NumPy). On the actual action at depths 2–12 it checks:
  - s = AB⁻¹A, x = sA = A⁻¹B, A = sx, B = sx²;
  - the sections of x, y, U, V, r, t and p;
  - that rt = tr, and the orders of r, t, p and x.
- `code/levels.g` (GAP), for n ≤ 10:
  - log₂|G_n| against the recursion of [MC];
  - that G_n/N_n is dihedral, of order 2^{1+⌊n/2⌋};
  - that H′ ≤ N;
  - the abelian invariants and minimal number of generators of K₀'s image: from n = 6 on it needs 5 generators, with two stable C₄ factors and three growing cyclic factors, consistent with Theorem 3.2.
- `code/branch.g` (GAP), for n = 8, 9, 10: the rigid copies of K₀ at depths 1–4 lie in K₀; those at depth 4 lie in K₀′, and those at depths 1–3 do not. It also checks that N has four orbits.
- `code/isotypic.py` (NumPy, SciPy), for 3 ≤ n ≤ 9:
  - the spectrum of the walk on V_n is the doubled spectrum on σ_n;
  - tr V_n(w) = 2 tr σ_n(w) on random words;
  - the commutant of σ_n has dimension 1 (n ≤ 7);
  - the commutant of V_n has dimension 4 (n ≤ 6).
- `code/signclass.py` (NumPy only; added in version 2), for §5:
  - the dimension law (11) for 2 ≤ n ≤ 9 and every d ≤ n − 2, by exact rank modulo the prime 1000003 of the lifted-commutator equations, written directly as affine words; and that the raw sign vector satisfies them;
  - for the plane of Theorem 5.3 at η = π/2¹¹, eight steps with ρ > 9/4 and p < 1/5 (min ρ = 2.250052, max p = 0.111514; control 2.250077 and 0.111508); at η = π/2⁷ and 0 to 5 lifts, all earlier relators vanish to 10⁻¹⁰ and the first failed slot has modulus |(13)| = 0.1116635486;
  - the rational constants of Theorem 5.6, in exact arithmetic: c₅ < 31.57, p(Z₅) ≤ 9173/307200, ρ(Z₆) ≥ 3373871/1428480;
  - the identities (17) and (18) on random vectors at levels 1–7 (error below 10⁻¹²);
  - for 1 ≤ n ≤ 12: a_n from the directed-walk formula (cross-checked against a direct null-space computation for n ≤ 9), κ_n, s_min(97I − 100Ψ), the inequality (22), and the equivalence (21) at a = 0.03. The values a₅, …, a₁₂ are 0.2057, 0.2089, 0.1810, 0.1383, 0.1225, 0.1078, 0.1081, 0.1013, and s_min(97I − 100Ψ) ≥ 15.678 throughout;
  - Remark 5.10 in exact rational arithmetic (symmetric elimination with Fractions).
- `code/gap_certificate.py` (NumPy, SciPy; added in version 3.1), for [E3]: κ_n ≥ 0.094 for 3 ≤ n ≤ 14, in under a minute. In the splitting of V_n by the first bit, A + A⁻¹ + B + B⁻¹ has zero diagonal blocks and off-diagonal blocks T and Tᵀ, where T = A + A² + B⁻¹ + B⁻² on V_{n−1}; so 4(1 − κ_n) is the largest singular value of T. A floating Cholesky factor proposes an integer matrix Z, and the inequality for TᵀT follows from an identity 2⁶⁴(θI − TᵀT) = ZZᵀ + E in exact integers, with E bounded by its row sums. The smallest certified value is 0.094014, at n = 13. Levels 15, 16 and 17 give 0.095772, 0.095586 and 0.094877; they need about 7 GB of memory and a quarter of an hour, so they were run separately (`python3 -I gap_certificate.py 15 17`, output in `expected/gap_certificate_15_17.expected`) and are not part of `check.sh`. For n = 1, 2 the values are κ₁ = 2 and κ₂ = 1.
- `code/amenable.py` (NumPy and the standard library; added in version 3), for §6:
  - the trial function of Proposition 6.4 in exact rational arithmetic: D = 10123/5000, R₁ = 1981/1250, R₂ = 5467/5000, det W = 76078181/25000000, tr(WJM₀J) = 10.6121, and a proof that the Rayleigh quotient exceeds 0.8926 (its value is 0.89269);
  - the constant of Remark 6.5;
  - on the level actions for n ≤ 14: the sections (29) of the hanging pair, n₁n₂⁻¹ = P[x⁻¹, y⁻¹]P⁻¹, and that f = [x, y] fixes three levels and flips bit 3 below every prefix;
  - (28) with α = A, β = x for k = 3, …, 6, under both commutator conventions: U_k fixes 2k levels and its flip at bit 2k is one cylinder of length 2k − 4 with four free bits;
  - the identity (34) for G′, k = 3, …, 6.
- `code/comparison.g` (GAP; added in version 3): |G_n| = |G′_n| for 2 ≤ n ≤ 9 (2², 2³, 2⁵, 2⁸, 2¹⁴, 2²⁵, 2⁴⁷, 2⁹⁰), with the same s, while x ∉ G′_n for n ≥ 5.
- `code/verify_L9.py` (Python standard library only; added in version 3): the certificate of Theorem 6.10(a), in exact integer and rational arithmetic on level 9. Output: `OK: index 16, 128 surjections, rank 15, 128 distinct kernels`. SHA-256 `c8197fee37d0960c48ea37be1a3d81d85465550525f8cb0e02e51a60660f6d76`.
- `code/ball.cpp` (C++17; added in version 3), for Computation 6.6. It enumerates the ball of radius 16 of G by breadth-first search. Elements are compared through exact level-24 permutation tables. Two words are merged only after a proof of equality, either equal normal forms in C₂ ∗ Z or an exact section test, and they are kept apart only if some level-24 vertex has different images. Every merge through radius 16 is explained by C₂ ∗ Z normal forms, which gives the coincidence of balls. It also prints the exact return counts 4^{2n}μ^{*2n}(1) for 2n ≤ 32. About 15 seconds and 1.6 GB of memory.
- `code/relator34.py` (NumPy; added in version 3): the relator of Computation 6.6 and two others of length 34 are trivial in G, by an exact section test (their section closure has three words), and on the level actions for n ≤ 14; their normal forms in C₂ ∗ Z are nontrivial.

## References

- [BKN] L. Bartholdi, V. A. Kaimanovich and V. V. Nekrashevych, *On amenability of automata groups*, Duke Math. J. 154 (2010), 575–598, arXiv:0802.2837, Theorem 1.2.
- [FA] J. Fariña-Asategui, *On a question of Abért and Virág*, Proc. Amer. Math. Soc. (2026, online first), doi:10.1090/proc/17651, arXiv:2505.23142, Theorem C.
- [Gr] R. I. Grigorchuk, *Just infinite branch groups*, in: M. du Sautoy, D. Segal and A. Shalev (eds.), New Horizons in pro-p Groups, Progr. Math. 184, Birkhäuser (2000), 121–179.
- [Ju] K. Juschenko, *Non-elementary amenable subgroups of automata groups*, arXiv:1504.00610, Corollary 3.
- [Ke] H. Kesten, *Symmetric random walks on groups*, Trans. Amer. Math. Soc. 92 (1959), 336–354; *Full Banach mean values on countable groups*, Math. Scand. 7 (1959), 146–156.
- [KS] S. Kionke and E. Schesler, *Amenability and profinite completions of finitely generated groups*, Groups Geom. Dyn. 17 (2023), 1235–1258, arXiv:2106.08742, Theorem 1.1.
- [Mac] N. MacAulay, *Group Theory of the Kolakoski Sequence*, arXiv:2605.14234 (May 2026): §§3.2–3.5, Definitions 5–13, Theorems 1–2.
- [MC] J. Paglino, *MacAulay's conjecture on the groups of iterated run-length decoding*, kolakoski-results, results/structure/macaulay-conjecture (2026).
