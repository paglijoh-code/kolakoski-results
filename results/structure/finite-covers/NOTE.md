# Distal factors of finite covers of the smooth Kolakoski shift

**Author:** Johnny Paglino

**Abstract.** Let X be the two-sided smooth shift over {1,2} (the full Kolakoski shift), S its shift, and T(x,i) = (S^d x, φ(x)i) an extension of S^d by continuous permutations φ(x) of m sheets. We prove that every minimal distal factor of T is a finite cycle, of order dividing m. So no odometer and no infinite rotation or minimal nilsystem is a factor of such a cover: passing to finitely many sheets creates only finite periodic structure. The largest order can be read from one explicit finite graph, built from the words of the length that φ reads. For d = 1 it is the greatest common divisor of the periods of the components of this graph; for d > 1 it is this number for an auxiliary cover with md sheets, divided by d. For d = 1 the components of the graph also give the chain components of T, with their periods. The graph statement holds over run lengths {p, p+1} and fails over {p, q} when q ≥ p+2. The shift X contains every limit of shifts of the Kolakoski sequence K, and whether X is minimal (Dekking's conjecture) is open. Nothing follows for that question, for K, or for its density.

**Status.** Proved, using one classical theorem (Furstenberg) that is quoted. Independent referees checked the first versions of Theorem 1 and of Theorem 3 (for {1,2}), and a further referee checked every step of this text. The repairs they asked for are applied. `check.sh` tests the statements on finite graphs; no proof uses it.

**Disclosure.** This result was discovered with AI research tools, directed by the author. The proofs were checked by independent AI referees.

---

## 1. Definitions and results

**The shift X.** Let 1 ≤ p < q be integers. An *expansion* of y ∈ {p,q}^ℤ is a sequence over {p,q} whose successive runs have lengths …, y₀, y₁, …, with either colouring and any position of the origin. Let X₀ = {p,q}^ℤ, let X_{h+1} be the set of all expansions of points of X_h, and let X = X_{p,q} = ∩X_h. This is a nonempty subshift. The run lengths of a point of X form a point of X, and every expansion of a point of X is in X. Every point of X contains both letters, because its runs are finite. X_{1,2} is the full Kolakoski shift, and its factors are the smooth words [MWW, Lemma 2.3]. L is the set of factors of points of X, L_n the set of those of length n, and c̄ the letter other than c.

**Covers.** Put [m] = {1,…,m}. A map φ: L_n → Sym(m) gives the homeomorphism T_φ(x,i) = (Sx, φ(x[0,n))i) of X×[m]. Any continuous φ: X → Sym(m) has this form after conjugation by a power of S.

**The graph.** Γ_φ has the vertices (v,i), v ∈ L_{n−1}, i ∈ [m]. Each e ∈ L_n and i ∈ [m] give an edge from (e without its last letter, i) to (e without its first letter, φ(e)i). The *period* of a strongly connected graph is the gcd of the lengths of its closed directed walks.

**Chains.** For a homeomorphism T of a compact metric space, an ε-chain of length k ≥ 1 from y to y′ is y = y₀, …, y_k = y′ with d(Ty_j, y_{j+1}) < ε for j < k. If each point has ε-chains to itself for every ε, the *chain components* are the classes of the relation "ε-chains both ways, for every ε". The *period* of a chain component is the eventual value (if there is one), as ε → 0, of the gcd of the lengths of ε-chains from a point of it to itself. (The gcd does not depend on the point.)

**Theorem 1.** *Let X = X_{p,p+1}, p ≥ 1 (for example X_{1,2}), let n, m ≥ 1 and φ: L_n → Sym(m).*
- *(a) Every weak component of Γ_φ is strongly connected, and every point of X×[m] is chain recurrent.*
- *(b) The chain components of T_φ are the sets C_𝒦 = {(x,i) : (x[0,n−1), i) ∈ 𝒦}, 𝒦 a component of Γ_φ. They are clopen, invariant and distinct for distinct 𝒦.*
- *(c) The period of C_𝒦 is the period k of 𝒦. There is a continuous κ: C_𝒦 → ℤ/k with κ∘T_φ = κ+1, and for each ε, all large l and all y, y′ with κ(y) = κ(y′) there is an ε-chain from y to y′ of length lk.*

For n = m = 1 the graph has one vertex and two loops, so X_{p,p+1} is chain mixing. For {1,2} this is [MWW, Theorem A]; they expect analogous results for all coprime pairs of letters.

**Proposition 2 (consecutive run lengths are needed).** *Let q ≥ p+2, d = q−p, n = 1, [m] = ℤ/d, φ(p) = +1 and φ(q) = −1. Then Γ_φ has one component, and T_φ on X_{p,q}×ℤ/d has at least d chain components.*

A *factor* of a system (E,T) is a homeomorphism R of a compact metric space Z with a continuous surjection π: E → Z, πT = Rπ. It is *distal* if inf_{n∈ℤ} dist(Rⁿz, Rⁿz′) > 0 for z ≠ z′. A *cycle* of order r is (ℤ/r, +1).

**Theorem 3.** *Let S be a homeomorphism of a zero-dimensional compact metric space Y such that*
- *(i) for every k ≥ 1 the only clopen A ⊆ Y with S^kA = A are ∅ and Y;*
- *(ii) some S-invariant probability ν gives rational mass to every clopen set.*

*Let d, m ≥ 1, φ: Y → Sym(m) continuous and T(y,i) = (S^d y, φ(y)i) on E = Y×[m]. Then every minimal distal factor of (E,T) is a cycle of order dividing m. Every X_{p,p+1}, in particular X_{1,2}, satisfies (i) and (ii).*

**Theorem 4.** *Let X = X_{p,p+1}, φ: L_n → Sym(m) and T(x,i) = (S^d x, φ(x[0,n))i). The cycles that are factors of T are those of order dividing a number r(φ,d), which divides m. For d = 1, r(φ,1) is the gcd of the periods of all components of Γ_φ. In general r(φ,d) = r(ψ,1)/d, where ψ: L_n → Sym([m]×ℤ/d) is ψ(w)(i,0) = (φ(w)i, 1) and ψ(w)(i,j) = (i,j+1) for j ≠ 0.*

So the minimal distal factors of T are exactly the cycles of order dividing r(φ,d). For m = 1: no S^d has a minimal distal factor with more than one point. Every divisor k of m is r(φ,d) for some φ: take φ constant, a permutation with m/k cycles of length k.

## 2. Words of X

**Lemma 1 (a law on X).** *For all p < q, X_{p,q} carries an S-invariant probability ν with full support that gives rational mass to every clopen set.* ν is the law seen from a typical *site*, not from a typical run start. For {1,2} it is Dekking's measure [De]; the coding below is also used in our note [smooth-hull](../smooth-hull/NOTE.md), §§0 and 3.

*Proof.* For x ∈ X let x⁽⁰⁾ = x, and let x⁽ʰ⁺¹⁾ list the run lengths of x⁽ʰ⁾, the run containing site 0 having index 0. Let a_h be the letter of x⁽ʰ⁾ at 0, and j_h the offset of site 0 in its run in x⁽ʰ⁾, counted from 0. So (a_{h+1}, j_h) lies in D = {(a,j) : a ∈ {p,q}, 0 ≤ j < a}, a set of p+q elements. The *level-N address* of x is (a₀; (a₁,j₀), …, (a_N,j_{N−1})).
- *The level-N address determines x on [−N,N].* By induction x⁽ᴺ⁻ʰ⁾ is known on [−h,h]: the runs −h, …, h of x⁽ᴺ⁻ʰ⁻¹⁾ then have known lengths, and known places and letters by a and j at that level. They cover [−h,h], and the letters just outside them are forced.
- *Every address occurs*, because every expansion of a point of X is in X. By compactness x ↦ (a₀; (a₁,j₀), (a₂,j₁), …) is a homeomorphism of X onto {p,q}×D^ℕ.
- Let ν be the law under which a₀ is uniform on {p,q}, all pairs are uniform on D, and all are independent. A level-N address has mass 1/(2(p+q)^N), and each clopen set is a finite union of address cylinders of one level. This gives full support and rational masses.
- *Invariance.* Let i be least with j_i < a_{i+1}−1, if it exists. Passing from x to Sx replaces a_h by ā_h and j_h by 0 for h < i, replaces j_i by j_i+1, and changes nothing else. (Site 1 starts a new run at the levels below i and stays in its run at level i.) So S carries the cylinder with prescribed a₀, …, a_i, with j_h = a_{h+1}−1 for h < i and (a_{i+1},j_i) = (a,j), j < a−1, onto a cylinder of the same level, hence of the same mass, and keeps all later pairs. The first cylinders are disjoint and cover X up to {j_h = a_{h+1}−1 for all h}, the second up to {j_h = 0 for all h}. Both exceptions have mass lim (2/(p+q))^h = 0. ∎

For N ≥ 0 let G_N be the *Rauzy graph*: vertices L_N, edges L_{N+1}, the edge e going from its prefix o(e) to its suffix t(e) of length N. (G₀ is one vertex with two loops.) By Lemma 1 and Poincaré recurrence, each e ∈ L_{N+1} is x[0,N+1) = x[r,r+N+1) for some x ∈ X, r ≥ 1. So **every edge of G_N lies on a closed directed walk**, for all p < q. This and Lemma 2, which needs q = p+1, are the two inputs about words.

For v ∈ L let E(v) be the bipartite graph on the left letters {a : av ∈ L} and the right letters {b : vb ∈ L}, with an edge a–b when avb ∈ L. Every letter lies on an edge, since words of L extend in L.

**Lemma 2.** *If q = p+1, then E(v) is connected for every v ∈ L.*

*Proof.* Since both letters and both colourings occur, there are runs c^p and c^q in X for both letters c. Suppose v has two left and two right letters; otherwise there is nothing to prove.
- *v empty.* All four words cc, cc̄ are in L, as q ≥ 2.
- *v = c^k.* c–c is an edge iff k+2 ≤ q; c–c̄ and c̄–c are edges iff k+1 ≤ q; c̄–c̄ is an edge iff k ∈ {p,q}. If k ≤ q−2, the first three are present and connect all letters. If k = q−1 = p, the last three do. If k = q there is one edge.
- *v has at least two runs.* Let c^j be the first run. From c̄v ∈ L, j is a full run length; from cv ∈ L, j+1 ≤ q. So j = p, and in the same way the last run is d^p for a letter d. Let u list the lengths of the interior runs. Put λ(c) = q, λ(c̄) = p, ρ(d) = q, ρ(d̄) = p. Then avb ∈ L if and only if λ(a)uρ(b) ∈ L. Indeed in an occurrence of avb the run through c^p has length p if a = c̄ and more than p, hence q, if a = c; the same holds on the right. Conversely, expand a point containing λ(a)uρ(b), giving the run of length λ(a) the letter c. So E(v) ≅ E(u), and u is shorter than v. Use induction. ∎

## 3. Walks

A *walk* may use edges forwards or backwards; its *signed length* is the number of forward minus the number of backward steps. If edges carry permutations, a backward step carries the inverse, and the *holonomy* of a walk is the ordered product. Inserting a backtrack ee⁻¹ or e⁻¹e changes neither.

**Lemma 3 (lifting walks).** *Let all E(v), v ∈ L_N, be connected, and let g: G_{N+1} → G_N be the prefix map, or the suffix map, on vertices and edges. Then g is a morphism of directed graphs, onto on vertices and edges. For vertices u, u′ of G_{N+1} and a walk γ from g(u) to g(u′) there is a walk γ′ from u to u′ such that g(γ′) is γ with backtracks inserted.*

*Proof.* Take the prefix map; the other case is its mirror image. The edge e₀…e_{N+1} goes to e₀…e_N, whose ends are the prefixes of the ends. The map is onto since words extend. *Moving in a fibre:* let vb, vb′ lie over v. A path b–a₁–b₁–a₂–…–b′ in E(v) gives a walk from vb to vb′: go back along the edge a₁vb to a₁v, forward along a₁vb₁ to vb₁, and so on. Its image is a product of backtracks (a₁v)⁻¹(a₁v)…. *Lifting an edge:* e is the image of any edge eb ∈ L_{N+2}, which begins over o(e) and ends over t(e). Lift the steps of γ one by one, and insert fibre moves before, between and after them. ∎

**Lemma 4.** *Let G be a finite directed graph with every edge on a closed directed walk, with labels φ(e) ∈ Sym(m), and Γ its lift: vertices (v,i), edges (o(e),i) → (t(e),φ(e)i). Then every edge of Γ lies on a closed directed walk. Weak components of Γ are strongly connected, and the period of a component is the gcd of the signed lengths of all its closed walks.*

*Proof.* If ω is a closed directed walk starting with e, of holonomy of order s, the lift of ω^s starting over e closes up. Now let e be an edge of Γ, on a closed directed walk of length l. Replace a backward step e⁻¹ by the directed walk of length l−1 from t(e) to o(e). So weak implies strong, and the signed length changes by l, a multiple of the period. Hence the period divides all signed lengths. ∎

**Windows.** For a ≥ 0 and b ≥ n−1 let Γ_{a,b} be the lift of G_{a+b} with the label φ(e[a,a+n)) on e. We think of e as x[−a,b+1), so the label is φ(x[0,n)), and Γ_{0,n−1} = Γ_φ. Suffix maps (a times) and prefix maps (b−n+1 times) preserve labels and compose to a morphism Q: Γ_{a,b} → Γ_φ.

**Lemma 5.** *Let q = p+1. Then Q induces a bijection of components, and it preserves periods.*

*Proof.* It is enough to treat one prefix or suffix map g. It is onto on vertices, hence on components. If the images of (u,i) and (u′,i′) are joined by a walk, project it to a walk γ from g(u) to g(u′) whose holonomy takes i to i′. The walk γ′ of Lemma 3 has the same holonomy, so its lift joins (u,i) to (u′,i′). Take u = u′ and i = i′: closed walks lift to closed walks of the same signed length. Conversely g preserves signed lengths. By Lemma 4 the periods agree. ∎

## 4. Proof of Theorem 1 and Proposition 2

Call (x,i) and (y,j) *(a,b)-close* if x[−a,b) = y[−a,b) and i = j. By compactness we may replace ε-chains, ε → 0, by *(a,b)-chains*, in which T_φ(y_j) and y_{j+1} are (a,b)-close, with a, b → ∞ and b ≥ n−1.

(∗) *There is an (a,b)-chain of length k from (x,i) to (y,j) if and only if there is a directed walk of length k in Γ_{a,b} from (x[−a,b),i) to (y[−a,b),j) with first edge x[−a,b+1).*

Indeed a chain (x^s,i_s) gives the edges e_s = x^s[−a,b+1), 0 ≤ s < k, since t(e_s) = x^{s+1}[−a,b). Given a walk, choose x⁰ = x, x^k = y and for 0 < s < k any x^s ∈ X with x^s[−a,b+1) = e_s. The x^s are independent: nothing makes the walk a factor of one point of X.

*(a), (b).* The strong connection is Lemma 4. So the first edge of (x,i) can be continued to any vertex of its component in Γ_{a,b}. By (∗), (x,i) and (y,j) are joined both ways by (a,b)-chains if and only if their vertices lie in one component. By Lemma 5 this holds if and only if (x[0,n−1),i) and (y[0,n−1),j) lie in one component of Γ_φ, a condition independent of (a,b). The sets C_𝒦 are nonempty, clopen and invariant, because T_φ moves along an edge.

*(c).* Let 𝒦′ be the component of Γ_{a,b} over 𝒦; its period is k. The (a,b)-loops at y are the closed walks at the vertex of y with a prescribed first edge e. If τ is a directed walk from t(e) to o(e) and ω a closed one at o(e), then eτ and eτω are both allowed. So the gcd of the lengths of loops divides all |ω|, and it is k, for every (a,b). In a strongly connected graph of period k there is a map from the vertices to ℤ/k that increases by 1 along each edge; κ is this map for 𝒦 at (x[0,n−1),i), and Q pulls it back to such a map for 𝒦′. For large l there are walks of length lk−1 in 𝒦′ from t(e) to every vertex of the class of o(e). Put e in front and apply (∗). ∎

*Proof of Proposition 2.* Lemma 4 and (∗) do not use q = p+1, so every point is chain recurrent and chain components are defined. φ(p) is a d-cycle, so Γ_φ is connected. If site 0 has offset j in its run, put c(x) = j mod d when x₀ = p, and c(x) = p−j mod d when x₀ = q. All runs have length ≡ p mod d, so c(Sx)−c(x) is +1 when x₀ = p and −1 when x₀ = q. Hence i−c(x) is a continuous T_φ-invariant map onto ℤ/d, and ε-chains with small ε preserve it. ∎

## 5. Proof of Theorem 3

**The shifts X_{p,p+1}.** (ii) is Lemma 1. For (i), let S^kA = A with A clopen, and put F(x) = (1_A(x), 1_A(Sx), …, 1_A(S^{k−1}x)). Then F∘S = σ∘F, σ a cyclic shift of {0,1}^k. If ε is small, F(y) = σ^l F(x) whenever there is an ε-chain of length l from x to y. By Theorem 1 with n = m = 1 (one vertex, two loops, period 1), any x, y are joined by ε-chains of every large length; take a multiple of k. So F is constant, and A is ∅ or X.

**Eigenvalues are roots of unity.** Let π: (E,T) → (Z,R) be a minimal factor and f ≠ 0 continuous on Z with f∘R = λf. Comparing suprema, |λ| = 1. So |f| is invariant, hence constant; let |f| = 1. As E is compact and zero-dimensional, f∘π = exp(2πiθ) with θ: E → ℝ continuous (choose branches of the argument on a fine clopen partition). Write λ = exp(2πiα). Then N = θ∘T − θ − α is continuous with integer values. Let ν_E = ν × (uniform law on [m]). *Change of law:* from the law ν on Y to ν with an independent uniform sheet. It is T-invariant, because each φ(y) is a permutation and ν is S^d-invariant. So ∫N dν_E = −α. But N takes finitely many values, on clopen sets, disjoint unions of sets A_i×{i}, of rational mass (1/m)Σν(A_i). So α ∈ ℚ.

**Their order divides m.** Let λ have order k. Then f^k is invariant, hence constant, and we may take f^k = 1. This gives a continuous c: E → ℤ/k with c∘T = c+1. Let M(y)(j) = #{i : c(y,i) = j}. Since φ(y) permutes the sheets, M(S^d y)(j) = M(y)(j−1). So M∘S^{dk} = M, and by (i) M is constant. Then M(j) = M(j−1) for all j, and k·M(0) = m. This is a count in every fibre; no law is involved. Hence:

(1) if c: E → ℤ/k is continuous and c∘T = c+1, then k divides m.

**Distal factors.** Eigenvalues of (Z,R) form a group, so it is cyclic of some order r | m. Let F be an eigenfunction for a generator ζ, with F^r = 1, and Z₀ = {F = 1}. Then Z is the disjoint union of the clopen sets R^jZ₀, 0 ≤ j < r, and R^rZ₀ = Z₀. The system (Z₀,R^r) is minimal: if W is the closure of an R^r-orbit in Z₀, then the union of the R^jW, j < r, is closed and invariant, hence Z, and W = Z₀. *Its continuous eigenfunctions are constant.* Let g∘R^r = κg on Z₀, g ≠ 0. Choose μ with μ^r = κ and put F̃(R^jz) = μ^jg(z) for z ∈ Z₀, 0 ≤ j < r. Then F̃ is continuous and F̃∘R = μF̃. So μ^r = 1, κ = 1, and g is constant by minimality.

Now let Z be distal. Then so is (Z₀,R^r). By Furstenberg's theorem [F], a minimal distal system with more than one point has an equicontinuous factor with more than one point. This is a translation of a nontrivial compact abelian group, and any nonconstant character is an eigenfunction. So Z₀ is one point, and Z is a cycle of order r. ∎

## 6. Proof of Theorem 4

Let O be the set of k for which there is a continuous c: E → ℤ/k with c∘T = c+1; such a c is onto. By (1), which uses only (i), every k ∈ O divides m. O contains the divisors of its elements. It is closed under lcm: given c₁, c₂, map the translation by (1,1) of ℤ/k₁×ℤ/k₂, whose cycles all have length lcm(k₁,k₂), to one cycle. So O is the set of divisors of its maximum r(φ,d).

*d = 1.* If c: E → ℤ/k has c∘T_φ = c+1, then for small ε each ε-loop has length divisible by k. So k divides the period of every C_𝒦. Conversely, if k divides all periods, reduce each κ modulo k; the C_𝒦 are clopen.

*d > 1.* Let r = r(ψ,1). The level j is itself a map to ℤ/d with the property for ψ, so d | r. T_ψ^d on the level j = 0 is T. Given c: E → ℤ/k for T, put c′(T_ψ^j(x,i,0)) = d·c(x,i)+j mod dk for 0 ≤ j < d. This is well defined, continuous and increases by 1 under T_ψ, so dk | r. Conversely let c′ have values in ℤ/r and c′∘T_ψ = c′+1. The residue δ ∈ {0,…,d−1} of c′−j mod d is T_ψ-invariant. So c′−δ is again such a map, it is divisible by d on the level 0, and (c′−δ)/d is a map to ℤ/(r/d) for T. Hence r(φ,d) = r/d.

*Constant φ.* Let φ(x) = π for all x, all cycles of π having length k. Counting labels as in §5 on the sheets of one cycle, every order in O divides k. Labelling each cycle gives a factor of order k. ∎

## 7. What is not proved

- **Nothing about K.** The orbit closure of K may be a proper subsystem of X, and Lemma 2, (i) and (ii) are used for all of X. No bound on the density of K follows, and Dekking's conjecture stays open. For proper subsystems the question of eigenvalues is a real one: X is minimal if and only if no minimal subshift of X has the continuous eigenvalue −1 ([dekking-zero-one](../dekking-zero-one/NOTE.md), Theorem 8).
- **True orbits, other factors.** Theorem 1 gives no dense orbit in C_𝒦; even transitivity of X is open. Theorem 3 is about minimal factors. On a non-minimal factor the first step of §5 applies to an eigenfunction f without zeros (replace f by f/|f|) and shows that λ is a root of unity. If f has zeros, the argument does not apply. Even without zeros f^k need not be constant. Continuous invariant functions and measurable eigenvalues for ν are not addressed.
- **Hypotheses.** Sturmian shifts satisfy (i) but not (ii), and have irrational rotations as factors. X_{1,3} satisfies (ii) but not (i): all runs are odd, so it has a factor of order 2. For q ≥ p+2 we do not classify the failing labellings, or decide whether X_{1,4} is chain mixing.

## 8. Credits

The methods are known. We did not find the statements in the literature; the search was short, and cannot exclude that Theorem 3 is folklore.
- **Mitchell, Walton and Whittaker** [MWW, Theorem A, Theorem 5.4, Corollary 5.5] prove that X_{1,2} is chain mixing and has no nontrivial finite factor. So (i) for {1,2} is theirs [MWW, Theorem A, Lemma 2.2], as is the address coding [MWW, Proposition 3.1].
- **Connected extension graphs.** That Rauzy graphs of all orders then carry the same group is due to Berthé et al. [B1, Theorem 4.1, Proposition 4.2]; Goulet-Ouellet [G, Proposition 5.3] places the label anywhere in the window. Lemma 3 is this argument with signed lengths. Lemma 2 is known in substance, for all pairs p < q: E(v) is disconnected exactly when v is a weak bispecial word, and Cassaigne and Henry show that there are none if q = p+1, while p^{q−1} and q^{q−1} are weak if q ≥ p+2 [CH, Lemma 3.5, Corollary 3.7, Lemma 3.8]. Theorem 1 is a short consequence of these ideas; we did not find its statement on chain components and periods, or the labelling of Proposition 2.
- **Converses.** For letter labels, necessity of connected extension graphs is known in other settings: [G, Lemma 7.2] for the rank of the group of the order-1 Rauzy graph, [GGLS, Proposition 6, Theorem 8] for return sets in minimal shifts, and [B2, Theorem 5.15] for transitivity of all finite skew products over an irreducible 1-step shift of finite type. Over dendric shifts all such skew products are minimal [B2, Theorems 6.1, 8.8].
- Chains are read as graph walks in [Sh, Remark 2.11]; (∗) adds sheets and lengths. The phase argument in §5 is standard for minimal Cantor systems [DFM].

## References

- [B1] V. Berthé, C. De Felice, F. Dolce et al., *Acyclic, connected and tree sets*, arXiv:1308.4260.
- [B2] V. Berthé, H. Goulet-Ouellet, C.-F. Nyberg-Brodda, D. Perrin, K. Petersen, *Density of group languages in shift spaces*, arXiv:2403.17892v3.
- [CH] J. Cassaigne, R. Henry, *The complexity of smooth words over binary alphabets*, arXiv:2603.10733v6 (preprint).
- [De] F. M. Dekking, *What is the long range order in the Kolakoski sequence?*, TU Delft, 1995.
- [DFM] F. Durand, A. Frank, A. Maass, *Eigenvalues of minimal Cantor systems*, arXiv:1504.00067.
- [F] H. Furstenberg, *The structure of distal flows*, Amer. J. Math. 85 (1963); quoted from arXiv:1708.00996.
- [G] H. Goulet-Ouellet, *Suffix-connected languages*, arXiv:2106.00452.
- [GGLS] F. Gheeraert, H. Goulet-Ouellet, J. Leroy, P. Stas, *Algebraic characterization of dendricity*, arXiv:2406.15075.
- [MWW] A. C. Mitchell, J. J. Walton, M. F. Whittaker, *Self-similarity and chain mixing of the full Kolakoski shift*, arXiv:2611.06878v2 (preprint).
- [Sh] T. Shimomura, *Combinatorial embedding of chain transitive zero-dimensional systems into chaos*, arXiv:1509.00619.
