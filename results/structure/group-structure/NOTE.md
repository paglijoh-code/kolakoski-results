# The Kolakoski run-length decoding group: a free abelian subgroup of rank two, a fibre product over D∞ × C₃, weak regular branching, and the harmonic sign class

**Author:** Johnny Paglino

**Abstract.** Let G = ⟨g₁, g₂⟩ be the group of tree automorphisms that drives iterated run-length decoding over {1, 2}. Its level quotients are MacAulay's groups K_n^{1,2} [Mac]. We prove the following.

1. G contains a free abelian subgroup of rank two, so G is not virtually free.
2. The first-level stabiliser H has H_ab ≅ Z² and is torsion-free.
3. The quotient of G by the normal closure of an explicit element p is D∞ × C₃. Through its two sections, H is the *full* fibre product of two copies of G over this quotient, glued by an explicit involution. The factor C₃ is invisible in every finite tree-level quotient G_n, since these are 2-groups; it is detected by the abstract finite quotient χ mod 3.
4. The derived subgroup K₀ = H′ contains a copy of K₀ × K₀ acting independently below the two children. In other words, G is weakly regular branch over K₀; MacAulay suggested this for the closure in Aut(T) (the tree-level profinite limit). Moreover, K₀ needs exactly five generators and (K₀)_ab ≅ Z³ ⊕ C₄².
5. From level three onwards, the last-bit-odd part of the level permutation module is two copies of one absolutely irreducible representation σ_n of dimension 2^{n−2}. We give an explicit real matrix recursion for σ_n.
6. *(New in version 2.)* On these last-bit-odd modules, the cocycle equations given by the lifted commutators θ^i[r, t], i < d, cut the space of symmetric harmonic cocycle values at level n down to dimension exactly 2^{n−2−d}; at full depth only the line of the class induced from the sign character remains. No bounded depth suffices: for every fixed depth and window there are finite-image irreducible representations of G whose harmonic classes satisfy all relations to that depth and behave like the trivial-character control. On the actual modules, a uniform spectral gap is equivalent to a uniform positive floor for one minimum angle, and any fixed-window bound over all competitors would already imply it; the explicit matrix inequality s_min(97I − 50(A + B)) ≥ 3 at every level is, up to constants, the same statement as a uniform gap.

These are structural facts about one group; none of them bounds the density of the Kolakoski sequence.

**Status:** Every result is proved here, except three earlier results that §5 uses without proof; they are listed in §5.0 and marked [earlier result, stated without proof] where used. Finite computations check the statements level by level for n ≤ 10 (§7), in GAP and Python. Refereed: an independent blind referee checked every proof, rebuilt w* of Lemma 2.2, and tested (3) and Theorems 3.2 and 4.1 in GAP; its repairs are applied. Section 5 (new in version 2) was refereed separately by an independent referee, who rechecked its proofs and reran its computations with independent code; its repairs are applied. The few sentences of §5 that are not in the refereed version are marked as such.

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
- **New:** the quotient D∞ × C₃, the full discrete fibre product, the generator count and abelianisation of K₀; in §5, the exact dimension law for the lifted commutators (Theorem 5.2), the bounded-depth obstruction (Theorem 5.3), the equivalence of a uniform gap with the angle and window statements (Theorems 5.6 and 5.8), and the single-matrix form (T) of the angle floor.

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

**Remark 3.3 (not elementary amenable).** Apply [Ju, Cor. 3] with G = K = K₀ on the binary tree. K₀ is finitely generated (Theorem 3.2), infinite, and non-abelian: an abelian K₀ would be ≅ Z³ ⊕ C₄², contradicting the torsion-freeness of H. Also K₀ ⊇ K₀ × K₀, and K₀ fixes the vertex 0, where it projects onto L₀ ⊇ K₀. Hence K₀, and so G, is not elementary amenable. Whether G is amenable is open.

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

This section studies first cohomology classes of G with coefficients in the modules V_n of §4. It describes exactly which relations of G single out the class induced from the sign character (Theorem 5.2), shows that no bounded number of them suffices (Theorem 5.3), and turns the question of §6 on a uniform spectral gap into equivalent statements about one angle and one explicit matrix inequality (Theorems 5.6 and 5.8).

**Notation inside this section.** The letters C, D, L, P⁺, R, Ω, Π, T and Θ denote linear operators, not the groups of §§2–3. The group elements U, V, r, t, p are those of §1, and θ, μ, W_d are those of §2.1 and §2. The angle of a vector is written p(z), always with its argument; the matrix of the element p in a representation is written π(p).

### 5.0 Setting and the results used without proof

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

**Results used without proof.** §5 uses three earlier results of the author, which are not proved in this note. Each is marked where it is used.
- **[E1] Inequality (D)** [earlier result, stated without proof]. In any tower built by the rules above from a bottom on which S and τ are commuting orthogonal involutions and τXτ = X⁻¹ (in particular the sign tower and the control tower), every nonzero harmonic Θ-fixed z satisfies
    ρ(z) ≤ 5/2 − (5/4) p(z).  (D)
  The proof uses one permitted gradient direction and only the identities of this subsection.
- **[E2] Signed-cover bound** [earlier result, stated without proof]. δ_m ≥ 2^{−m} for m ≥ 1. The idea: lift to the two sheets of the signed cover, join a vertex to the opposite sheet by a simple path of length less than 2·2^m in the connected graph of S and X, and apply Cauchy–Schwarz to the telescoping difference.
- **[E3] Certified gaps** [earlier result, stated without proof]. κ_m ≥ 0.094 for 1 ≤ m ≤ 17, by an exact-arithmetic certificate. (The floating values of §7 agree for m ≤ 12.)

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

**Conclusion.** In the control, ρ^c_j > 9/4 at every j (§5.0), so (D) [E1] gives p^c_j < 1/5. Choose η small enough, after fixing the window of k steps starting at level j = d; the inputs there kill W_{d} because j + 1 > d. This proves (12). ∎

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
Such an m satisfies m ≥ 10 by [E2] (and m ≥ 18 by [E3], which gives δ_m > 0.43 for m ≤ 17), so the levels in (19) exist.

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

[C] For n ≤ 12, a_n ≥ 0.1012 and s_min(97I − 100Ψ) ≥ 15.678 (§7, with the values of κ_n). By (22) and [E3], a_n ≥ 0.047 for n ≤ 17. None of this proves a bound for all n.

### 5.5 What a fixed-window bound would prove

**Theorem 5.8.** On the modules V_n,
  inf_n κ_n = 0  ⟺  inf_{n≥1} a_n = 0  ⟺  limsup_n M_n = 5/2.  (23)
If these hold, then for every fixed d ≥ 0 and k ≥ 1 there are arbitrarily high starting levels n and nonzero z ∈ 𝒦_{n,d} such that the k successive vectors z, Tz, …, T^{k−1}z all have angle strictly below 1/5 and all k ratios ρ are strictly above 9/4. All these vectors satisfy the relations defining 𝒦_{·,d}.

*Proof.* **inf κ = 0 implies the other two.** Take records δ = δ_m → 0. For fixed j, (14)–(15) give ‖F_j‖ → 1, d_j → 0 and limsup γ_j ≤ (2/3)^j. Choosing j → ∞ slowly gives unit vectors F at levels l → ∞ with
  SF = τF = F,  ‖(I − X)F‖ → 0,  ‖(I − Π)F‖ → 0.  (24)
For an explicit choice take j = ⌊log(1/δ)/log 3⌋ and l = m − j, and normalise F_j. Then c_j = O(2^j) by (15), and l → ∞ because δ ≥ 2^{−m} [E2]. Both errors are O(δ^ν) with ν = log(3/2)/log 3. Then (20) gives a_l → 0, and (16) at the next descent gives M_{l−1} → 5/2 by the computation in Theorem 5.6. The upper bound M_n ≤ 5/2 holds for all vectors, since ‖Lz‖² ≤ (5/2)‖z‖².

**Conversely,** if M_n → 5/2 along a subsequence, then a_n → 0 there by (D) [E1]. If a_n → 0 along a subsequence, take unit z ∈ 𝒦_n with p(z) → 0. Then ‖(I − X)z‖ ≤ 2√p(z), because τz = X⁻¹z and the τ-odd part of z is S-odd by harmonicity. So ‖(I − X)P⁺z‖ ≤ 4√p(z), whence 2κ_n(1 − p(z)) ≤ 16p(z), and κ_n → 0 along the subsequence. Since every κ_n is positive, this proves (23).

**The window.** We must control the harmonic projection after induction, since a new small singular value could otherwise remove a component of the limit. Take F from (24) and a fixed b ≥ 0. If h^c_b is the unnormalised control harmonic vector, then
  Π_{l+b} L^b F = h^c_b ⊗ F + o(1)  (25)
in the probability norm. Here the tensor notation lists the scalar slots of the control vector, each multiplied by F, and L^b denotes b consecutive induction maps.

First, acting on a ⊗ F with any fixed word at level l + b agrees up to o(1) with applying the control word to a and leaving F alone, because each section acts by a fixed word and (24) applies. Hence the raw lift approximates the control raw lift times F. Subtracting the gradient of a fixed minimising control primitive times F leaves h^c_b ⊗ F + o(1). It remains to show that h^c_b ⊗ F has vanishing gradient projection. For any S-even primitive Z at level l + b with ‖DZ‖ = 1, descend it b times as in §5.3, to a primitive z at level l, with
  ‖Dz‖ ≤ 2^b,  Z = ι^b z + Y,  ‖Y‖ ≤ √(5/2)(2^b − 1).
The estimate sums the norms of the omitted odd parts using Ω, even if ‖Z‖ is very large. Since D*(h^c_b ⊗ F) = o(1) by control harmonicity, the pairing with DY is o(1) uniformly. The other pairing is
  ⟨h^c_b ⊗ F, L^b Dz⟩ = ⟨(L^b)*(h^c_b ⊗ F), Dz⟩ = ‖h^c_b‖² ⟨F, Dz⟩ + o(1),
where the scalar is the pairing of the control raw lift with its harmonic projection. This tends to zero uniformly by (24) and ‖Dz‖ ≤ 2^b. This proves (25).

Now start from Z = Π(I + Θ)F/2, which differs from F by o(1). Its b-fold T-image has the same approximation, by Π′LΠ = Π′L. Take b = d, …, d + k. The norms and angles converge to those at the corresponding control levels, where every inequality is strict (ρ^c > 9/4 by §5.0 and p^c < 1/5 by (D) [E1]). So the same strict inequalities hold for sufficiently late records. The b-th image kills W_b by induction, so it lies in 𝒦_{l+b, d} for b ≥ d. This proves the window claim with n = l + d. ∎

**Corollary 5.9 (every fixed-window bound is a gap bound).** Fix d and k. Suppose that at every sufficiently large level n, every nonzero z ∈ 𝒦_{n,d} satisfies either ∏_{i<k} ρ(T^i z) ≤ (9/4)^k or (1/k)Σ_{i<k} p(T^i z) ≥ 1/5. Then inf κ_n > 0.

*Proof.* Contrapositive of Theorem 5.8. ∎

Two points about the quantifiers. (i) The competitors of Theorem 5.8 are produced only along late records, so the bound is needed at every sufficiently large level (or at least at those levels). (ii) The bound must hold on all of 𝒦_{n,d}, not only on the orbit h_n. So a proof through a fixed window and fixed depth over all competitors is, up to constants, a proof of a uniform gap. What remains open by this route are estimates specific to the orbit h_n, or using relations to a depth that grows with n. Corollary 5.9 does not say that the failure of a uniform gap would force anything about the orbit itself.

**Remark 5.10 (three levels do not propagate (T)).** Take S = diag(1, −1) and X the rotation with cos = 55/73, sin = 48/73. This is a genuine representation of G by Theorem 2.1(a) (s ↦ σ, x ↦ ρ in D∞; see the proof of Theorem 5.3), with infinite image since cos⁻¹(55/73) is not a rational multiple of π. Build its tower by (6). At depths 0, 1, 2 the matrix (97I − 50(A + B))*(97I − 50(A + B)) − 9I is positive definite, and at depth 3 it is not (exact rational elimination, §7). Strictness persists under a small change of the angle to a dyadic one, which gives a finite-image example. [C] The minimum angles at the four depths, from the directed-walk formula of §5.4, are 0.0318354, 0.0308532, 0.0376440 and 0.0161643. So no implication "(T) at three consecutive levels ⟹ (T) at the next", valid for all representations of G, can prove (T).

## 6. Questions

- Is G amenable?
- Do the level Schreier graphs on V_n have a uniform spectral gap? Equivalently (Theorem 5.8), is inf a_n > 0? Does the matrix test (T) of §5.4 hold at every level?
- Is every action relation of G already formally trivial at some depth? Equivalently, is E/W ≅ H?

## 7. Computations

All five checks are deterministic and run in a few minutes.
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

## References

- [FA] J. Fariña-Asategui, arXiv:2505.23142, Theorem C.
- [Ju] K. Juschenko, *Non-elementary amenable subgroups of automata groups*, arXiv:1504.00610, Corollary 3.
- [Mac] N. MacAulay, *Group Theory of the Kolakoski Sequence*, arXiv:2605.14234 (May 2026): §§3.2–3.5, Definitions 5–13, Theorems 1–2.
- [MC] J. Paglino, *MacAulay's conjecture on the groups of iterated run-length decoding*, kolakoski-results, results/structure/macaulay-conjecture (2026).
