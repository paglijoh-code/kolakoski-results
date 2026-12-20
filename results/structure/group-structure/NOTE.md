# The Kolakoski run-length decoding group: a free abelian subgroup of rank two, a fibre product over D∞ × C₃, and weak regular branching

**Author:** Johnny Paglino

**Abstract.** Let G = ⟨g₁, g₂⟩ be the group of tree automorphisms that drives iterated run-length decoding over {1, 2}. Its level quotients are MacAulay's groups K_n^{1,2} [Mac]. We prove the following.

1. G contains a free abelian subgroup of rank two, so G is not virtually free.
2. The first-level stabiliser H has H_ab ≅ Z² and is torsion-free.
3. The quotient of G by the normal closure of an explicit element p is D∞ × C₃. Through its two sections, H is the *full* fibre product of two copies of G over this quotient, glued by an explicit involution. The factor C₃ is invisible in every finite tree-level quotient G_n, since these are 2-groups; it is detected by the abstract finite quotient χ mod 3.
4. The derived subgroup K₀ = H′ contains a copy of K₀ × K₀ acting independently below the two children. In other words, G is weakly regular branch over K₀; MacAulay suggested this for the closure in Aut(T) (the tree-level profinite limit). Moreover, K₀ needs exactly five generators and (K₀)_ab ≅ Z³ ⊕ C₄².
5. From level three onwards, the last-bit-odd part of the level permutation module is two copies of one absolutely irreducible representation σ_n of dimension 2^{n−2}. We give an explicit real matrix recursion for σ_n.

These are structural facts about one group; none of them bounds the density of the Kolakoski sequence.

**Status:** Every result is proved here. Finite computations check the statements level by level for n ≤ 10 (§6), in GAP and Python. Refereed: an independent blind referee checked every proof, rebuilt w* of Lemma 2.2, and tested (3) and Theorems 3.2 and 4.1 in GAP; its repairs are applied.

**Disclosure:** This note was produced with AI research tools, directed by the author; proofs refereed by an independent blind referee; computations rerun.

**Prior art.**
- **MacAulay [Mac].** The group, its level quotients G_n, the profinite description and the suggestion that the limit group is weakly regular branch are MacAulay's. His conjecture on the finite quotients was proved in our earlier note [MC], which we use for the finite fibre products.
- **The integer character χ** (§1) is MacAulay's ψ ([Mac, Def. 10, Thms 1–2]). It also appears in the author's earlier unpublished work.
- **The commuting pair r, t** (§1) was found in the author's earlier unpublished work, which used it to show that G is not C₂ ∗ Z. That G contains Z² and is not virtually free is new.
- **Weak branching of the closure** of G (weakly branch, not regular) follows from a theorem of Fariña-Asategui [FA, Thm C], since the closure is self-similar, level-transitive and of positive Hausdorff dimension by the order recursion of [MC]. Weak branching of G itself is new.
- **G is not elementary amenable.** This follows from Juschenko's criterion [Ju, Cor. 3] applied to K₀ (Remark 3.3).
- **Multiplicity two** of every spectrum on the last-bit-odd spaces was found in the author's companion project on self-similar groups (unpublished). Irreducibility, absolute irreducibility and the matrix recursion are new.
- **New:** the quotient D∞ × C₃, the full discrete fibre product, the generator count and abelianisation of K₀.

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

## 5. Questions

- Is G amenable?
- Do the level Schreier graphs on V_n have a uniform spectral gap?
- Is every action relation of G already formally trivial at some depth? Equivalently, is E/W ≅ H?

## 6. Computations

All four checks are deterministic and run in a few minutes.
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

## References

- [FA] J. Fariña-Asategui, arXiv:2505.23142, Theorem C.
- [Ju] K. Juschenko, *Non-elementary amenable subgroups of automata groups*, arXiv:1504.00610, Corollary 3.
- [Mac] N. MacAulay, *Group Theory of the Kolakoski Sequence*, arXiv:2605.14234 (May 2026): §§3.2–3.5, Definitions 5–13, Theorems 1–2.
- [MC] J. Paglino, *MacAulay's conjecture on the groups of iterated run-length decoding*, kolakoski-results, results/structure/macaulay-conjecture (2026).
