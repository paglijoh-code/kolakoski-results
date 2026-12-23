# An information gap for the symmetric Kolakoski-type measure, and the exact rate of reverse branch entropy

**Author:** Johnny Paglino

**Abstract.** Let K = 1,2,2,1,1,2,1,2,2,1,… be the Kolakoski sequence, the sequence that equals its own run-length
sequence. Its run-length structure suggests a natural shift-invariant measure ν_sym on the two-sided "smooth" subshift X
of {1,2}^ℤ: the measure whose adic digits are i.i.d. uniform ternary. Whether ν_sym is ergodic is open (unique ergodicity
of X would imply it; the converse is not known). We prove a dichotomy: *either ν_sym is ergodic, or its ergodic components carry an
information-theoretic signature.* If ν_sym is not ergodic then (A) its ergodic decomposition has no atoms, and the mutual
information between the first n levels of the digit address and the ergodic component Ξ satisfies
liminf I(A_n;Ξ)/n ≥ p·h₂(2/3) ≥ h₂(2/3)/2 = 0.4591479… bits per level, where p ≥ 1/2 is the mass of components that are
locked (defined below); and (B) the limit exists and equals an explicit integral,
lim I(A_n;Ξ)/n = h_back = ∫ h₂((1+μ[2])/3) dσ, which is at least p·h₂(4/9) ≥ 0.4955 bits per level; with p ≥ 40/67 and μ[2] ∈ [4/9, 5/9], both from our later note [FL], the limit is at least 0.5964. A finite-sample
upper estimate of I(T_n;Ξ) below these thresholds along a subsequence would therefore prove ν_sym ergodic. Nothing here
decides whether ν_sym is ergodic, and nothing is claimed about K itself.

**Status:** Version 1.4. Proved; independently refereed (blind; Part A twice, Part B once); the 'no atoms' step of Part A was repaired after refereeing and the repair was refereed separately; computations rerun. Two facts (F1, F2 in §1.4)
are imported and not reproved here: F1 is proved in [smooth-hull](../../structure/smooth-hull/NOTE.md), Proposition 3.1(1); F2 is from earlier unpublished work. Remark 5.3 (p > 1/2) was added in version 1.2 and checked by a separate reader. The constants quoted from [FL] and Remark 5.5, which is a restatement of [DL, Theorem 7.1], were added in version 1.4 and checked by a separate AI reader.

**Disclosure.** This result was discovered with AI research tools, directed by the author. The proof was checked by an
independent blind AI referee and all computations were rerun.

Logarithms are to base 2. h₂(t) = −t log t − (1−t) log(1−t); h₂(2/3) = log 3 − 2/3 = 0.918295834….

---

## 0. Statement of results

Throughout, ν = ν_sym is the measure of Definition 1.3, x is drawn from ν, and Ξ is the ergodic component of ν that contains x.

> **Theorem A.** Suppose ν is not ergodic. Then
> 1. the ergodic decomposition of ν has no atoms (so ν is not a finite or countable mixture of ergodic measures);
> 2. with p := ν(Ξ is locked) ∈ [1/2, 1],
>    liminf_n I(A_n ; Ξ)/n ≥ p·h₂(2/3) ≥ h₂(2/3)/2 = 0.459147917…;
> 3. I(A_n ; Ξ) = I(T_n ; Ξ) for every n.
>
> (A_n is the address of the origin to depth n, T_n the n-tile type; Definitions 1.4–1.5. "Locked" is §1.1.)

> **Theorem B.** Suppose ν is not ergodic. Then lim_n I(T_n ; Ξ)/n = lim_n I(A_n ; Ξ)/n exists and equals
>
>   h_back = ∫_{η locked} h₂((1+μ_η[2])/3) dσ(η),
>
> where σ is the law of the level-1 component Ξ₁ (Definition 3.1), μ_η is either graph lift of η, and μ[2] is the
> density of the letter 2 in μ. Moreover p·h₂(4/9) ≤ h_back ≤ p, so h_back ≥ 0.495538029….

Both are conditional statements about a measure whose ergodicity is unknown: an *information gap*. A bound
liminf I(T_n;Ξ)/n < h₂(4/9)/2 = 0.4955380… along a subsequence would contradict nonergodicity; by [FL, Corollary 1(b)] a bound below 0.5964 is enough. No such bound is proved here.
The inequality p ≥ 1/2 is in fact strict (Remark 5.3), and p ≥ 40/67 by [FL, Corollary 1(a)].

---

## 1. Setting and definitions

### 1.1 Runs, derivatives, locking

A *smooth* point is x ∈ {1,2}^ℤ with infinitely many run boundaries in both directions. Its *derivative* x^(1) lists the
lengths of the maximal runs of x, with the run containing the origin given index 0. If x^(1) ∈ {1,2}^ℤ one iterates. X is
the set of x for which x^(i) is defined and lies in {1,2}^ℤ for all i ≥ 0. S is the shift and C the letterwise complement
x ↦ 3−x.

Let B = {x : x_{−1} ≠ x_0} be the run starts. For a shift-invariant probability μ with μ(B) > 0 define the *Palm derivative*
D_*μ := Δ_*(μ|_B)/μ(B), the law of the run-length sequence read from a μ-typical run start. It is S-invariant, and ergodic if μ is
(Kakutani tower, roof ≤ 2).

An ergodic μ is **locked** if there is a measurable f = ±1 with f∘S = −f a.e. (−1 is an eigenvalue); otherwise **free**. μ is
**symmetric** if C_*μ = μ, otherwise **split**. A *chain* is μ₀, μ₁ = D_*μ₀, μ₂ = D_*μ₁, ….

### 1.2 Base map

If D_*μ = μ′, a run start x corresponds to (q,y) = (x₀, Δx), and the first return map to B is T(q,y) = (3−q, Sy) with return
time y₀. Let m be the T-invariant measure with marginal μ′; μ is the tower over (m,T) with roof y₀, and μ is ergodic iff (m,T) is.

### 1.3 The measure ν_sym

For x ∈ X let c_n be the letter of the level-n run at the origin (x^(n)₀) and k_n ∈ [0, c_{n+1}) the offset of the origin in
its level-n run (from 0). Put Z_n := (c_n, k_{n−1}) for n ≥ 1; Z_n ∈ {(1,0),(2,0),(2,1)}.

**Definition 1.3.** ν = ν_sym: c₀ uniform on {1,2}, and Z₁, Z₂, … i.i.d. uniform on {(1,0),(2,0),(2,1)}, independent of c₀. Every
depth-n cylinder (c₀,Z₁,…,Z_n) has mass ½·3^{−n}. Equivalently (c_{n+1},k_n) are i.i.d. with P(c=2)=2/3 and k uniform on [0,c).

### 1.4 Imported facts

> **F1 (adic coding).** Off a set null for every shift-invariant measure on X (points where a tile stops growing on one side),
> x ↔ (c₀,Z₁,Z₂,…) is a bijection, and the shift is the *carry map*: let n be the least level with k_n < c_{n+1}−1; put
> k_n ↦ k_n+1, and for i<n put k_i ↦ 0 and c_i ↦ 3−c_i. (This is "move the origin one site right inside the n-tile".)
>
> **F2 (genericity transfers upward).** If x is generic for an ergodic μ, then S^{−k₀}x is a run start generic for μ and its
> derivative is generic for D_*μ (run starts and run-length cylinders are clopen). The law of x^(1) under μ is (z₀/E z₀)·D_*μ,
> absolutely continuous with density ≤ 2, so x^(1) is generic for D_*μ.
>
> **F3 (ergodic decomposition; textbook).** ν = ∫ ξ dπ(ξ) uniquely; for ν-a.e. x the empirical measures converge to an ergodic
> measure e(x) (the *generic label*), and Ξ := e(x) has law π.

> Not in the refereed version: F1 and F2 are earlier results of the same research programme that the refereed sources cite
> and use; their proofs are not reproduced there or here. For F1 the only part visible from the digit law is that both ends of the
> n-tile grow almost surely (digit (2,1) grows the left side, (2,0) the right, each with probability 1/3 at each level, so both
> occur infinitely often by Borel–Cantelli). *Added in version 1.3:* a proof of F1 is in [smooth-hull](../../structure/smooth-hull/NOTE.md),
> Proposition 3.1(1); the coding itself is due to Mitchell, Walton and Whittaker, see there.

**Definition 1.4.** A_n := (c₀,Z₁,…,Z_n); H(A_n) = 1 + n log 3 exactly.

**Definition 1.5.** The *n-tile* is the level-n run containing the origin, expanded to level 0 (a word over {1,2}). Its *type* T_n
is the top letter c_n together with the n left-boundary letters at levels n−1,…,0. There are 2^{n+1} types; the length L_t
satisfies Σ_t L_t = 2·3^n.

**Lemma 1.6.** A_n ↔ (T_n, j), j the position of the origin in the tile word, is a bijection onto {(t,j): j<L_t}. Hence
P(T_n=t) = L_t/(2·3^n).

*Proof.* The digits give the position of the origin in the level-i run for every i ≤ n, hence the parity of run boundaries crossed and so
the left-boundary letters; conversely expand the tile. ∎ (Exact enumeration for n ≤ 8: `code/digits_check.py`.)

---

## 2. Locked and free chains

**Lemma 2.1 (lifts).** Let μ be ergodic with μ(B)>0, μ′ = D_*μ, m the base measure. Put
h(y) := P(x₀=1 | Δx=y) − P(x₀=2 | Δx=y) under μ(·|B).
1. h(Sy) = −h(y) μ′-a.e.; |h| is constant.
2. If μ′ is free then h = 0, m = uniform ⊗ μ′, and μ is the unique ergodic lift of μ′ (it is symmetric).
3. If μ′ is locked then |h| = 1 (the lift letter is a function of the derivative), and the ergodic lifts of μ′ are the two graphs
   {x₀ = a(y)}, {x₀ = 3−a(y)}, exchanged by C.

*Proof.* Alternation gives (Tx)₀ = 3−x₀ and ΔT = SΔ, so h∘S = −h; |h| is S-invariant, hence constant. If |h|>0 then h/|h| is a lock
of μ′. So μ′ free ⇒ h=0, i.e. m = uniform ⊗ μ′. If f is a lock for μ′, the set {x₀ = f-value} is T-invariant, and ergodicity of
(m,T) (that is, of μ) puts all mass on it or its complement, so |h|=1. ∎

**Lemma 2.2.** For ergodic μ: μ is symmetric ⟺ D_*μ is free; μ is split ⟺ D_*μ is locked.

*Proof.* If D_*μ is free, m = uniform ⊗ D_*μ is invariant under the flip (y,q) ↦ (y,3−q), which preserves the roof and is C on each column, so μ
is C-invariant. If D_*μ is locked, the two graphs of Lemma 2.1(3) are disjoint, so C_*μ ≠ μ. ∎

**Lemma 2.3 (no LFF).** In a chain of ergodic measures on {1,2}^ℤ, the pattern "μ_j locked, μ_{j+1} free, μ_{j+2} free" does not occur.

*Proof.* Suppose it does. Let F(y,q) be the restriction to B of a lock f of μ_j; since the return time is y₀,
F(Sy,3−q) = (−1)^{y₀}F(y,q). By Lemma 2.1(2) and μ_{j+1} free, the base measure of μ_j is m = uniform ⊗ μ_{j+1}, invariant under
σ(y,q)=(y,3−q). So F∘σ solves the same equation, and F/(F∘σ) is T-invariant, hence a constant ε=±1 (ergodicity of (m,T), which holds
because μ_j is ergodic). If ε=+1, F=g(y); if ε=−1, F=(−1)^q g(y). In both cases g∘S=(−1)^{y₀+s}g on μ_{j+1}, s∈{0,1}. By Lemma 2.2 and
μ_{j+2} free, μ_{j+1} is symmetric, so g∘C is defined; C commutes with S and (Cy)₀=3−y₀, so (g∘C)∘S = (−1)^{3−y₀+s}(g∘C). Then
h := g·(g∘C) satisfies h∘S = (−1)^{y₀+s+3−y₀+s}h = −h, a lock for μ_{j+1}, contradicting freeness. ∎
(Only that the run lengths are 1 and 2, with odd sum, is used.)

**Corollary 2.4.** If μ_ℓ is locked, then for every k>ℓ at most ⌈(k−ℓ)/2⌉ of μ_{ℓ+1},…,μ_k are free. Hence the lower density of locked
levels after ℓ is ≥ 1/2. (A pair FF after a locked level is excluded: take the last locked level below it.)

**Theorem 2.5.** (a) ν is shift invariant, complement invariant, D_*ν=ν, and has density 1/2.
(b) If μ₀,μ₁,… is an ergodic chain on X with μ_n free for all n ≥ 1, then μ₀=ν.
(c) If ν is ergodic it is free, and its chain is constant.
(d) Every ergodic μ₀ ≠ ν on X has infinitely many locked levels; with Corollary 2.4 the lower density of locked levels after the first
    is ≥ 1/2. No chain other than ν's is eventually free.
(e) X is uniquely ergodic ⟺ no ergodic invariant measure on X is locked ⟺ ν is ergodic and the only ergodic measure.

*Proof.* (a) By F1 the carry map sends the cylinder "first non-carry level n, given (c₀,…,c_n)" bijectively onto a cylinder of the same depth
and leaves the digits above n untouched (the image determines n as the least level with k′ ≥ 1, hence the preimage). All depth-N cylinders have equal mass
and the digits above are independent, so ν is S-invariant. Given k₀=0, c₁ is uniform and the digits above are unchanged: D_*ν=ν. Complement flips c₀ only.
(b) μ_{j+1} free gives (c_j,x^(j+1)) ~ uniform ⊗ μ_{j+1} under the run-start measure of μ_j (Lemma 2.1). So each μ_j has density 1/2 and mean run
length 3/2, and under μ_j the law of (c_j,k_j,x^(j+1)) is uniform(c_j)·(2/3)·1[k_j<z₀]μ_{j+1}(dz). Size-biasing μ_{j+1} by z₀=c_{j+1} changes only the law of
c_{j+1} (to (1/3,2/3)) and keeps it independent of (k_{j+1},x^(j+2)), whose law is as under μ_{j+1}. Induction gives the i.i.d. digit law at every depth; the digits
determine the point (F1), so μ₀=ν.
(c) ν is the tower over ν ⊗ uniform; if ν is ergodic this base is ergodic, so there is no eigenvalue −1.
(d) If μ_m=ν for some m, then ν is ergodic and free, its only ergodic lift is the symmetric one (Lemma 2.1(2)), which is ν, and downward induction gives μ₀=ν.
So μ₀≠ν implies μ_m≠ν for all m, and (b) applied to the chain from m gives a locked level above m.
(e) If no ergodic measure is locked, every ergodic chain is all free and (b) gives ν only. Conversely, if X is uniquely ergodic the measure is ν, ergodic, free by (c). ∎

---

## 3. Components along the chain

Let π be the law of Ξ. C_*π = π since ν is C-invariant.

**Definition 3.1.** Ξ_i := e(x^(i)) for i ≥ 0; σ := the law of Ξ₁.

**Lemma 3.2.** (1) Ξ_i = D_*^iΞ a.s.; in particular σ(Ξ_i) ⊂ σ(Ξ).
(2) For i ≥ 1 the law of x^(i) is ν′ := (x₀/(3/2))·ν, equivalent to ν and independent of i.
(3) For i ≥ 1, Ξ_i has law π′ := (E_ξx₀/(3/2))π(dξ), so σ = π′.

*Proof.* (1) F2 applied at each fixed depth. (2) The digits of x^(i) are (c_i,Z_{>i}); c_i is independent of Z_{>i} with P(c_i=2)=2/3, i.e. density x₀/(3/2)
with respect to ν. (Checked by enumeration: P(c₁=2)=2/3.) (3) Given Ξ_i=ξ the law of x^(i) is (x₀/E_ξx₀)·ξ, so Ξ_i has density E_ξx₀/(3/2) with respect to π. ∎

**Lemma 3.3.** Let E := {y : Ξ(y) is locked} (an invariant Borel set). For all i ≥ 0, P(Ξ_{i+1} locked) = ν′(E) = ν(E) = π{locked} =: p. Moreover p = π(A),
A := {ξ : C_*ξ ≠ ξ}. If ν is not ergodic then p ≥ 1/2.

*Proof.* x^(i+1) ~ ν′ gives the first equality. E is complement invariant and c₀∘C = 3−c₀, so ∫c₀1_E dν = (3/2)ν(E), i.e. ν′(E)=ν(E). By Lemma 2.2, Ξ_{i+1}=D_*Ξ_i is
locked iff Ξ_i ∈ A, and π′(A)=π(A) since π is C_*-invariant and E_ξx₀+E_{C_*ξ}x₀=3. If ν is not ergodic, components are ergodic and differ from ν, so no Ξ_i equals ν
and Theorem 2.5(d) with Corollary 2.4 gives locked lower density ≥ 1/2 along the chain Ξ₁,Ξ₂,… a.s. By Fatou,
½ ≤ E liminf (1/n)Σ_{i≤n}1[Ξ_i locked] ≤ liminf (1/n)Σ p = p. (A is Borel in the space of measures.) ∎

**Lemma 3.4.** For i ≥ 1, the event L = {Ξ_{i+1} locked} lies in σ(Z_{i+1},Z_{i+2},…), and on L, c_i is a Borel function of (Ξ_i, Z_{>i}).

*Proof.* (c_{i+1},Z_{i+2},…) determines x^(i+1) (F1), and Z_{i+1} adds k_i, so L ∈ σ(Z_{>i}). Write x^(i)=I(c_i) for the level-i point obtained from x^(i+1) and
k_i with letter c_i at the origin; flipping c_i gives the complement, I(3−c_i)=C·I(c_i). Since e(Cy)=C_*e(y), on L={Ξ_i ≠ C_*Ξ_i} (Lemma 2.2) c_i is the c∈{1,2} with
e(I(c))=Ξ_i. (The two lifts of the locked Ξ_{i+1} are C-twins and mutually singular, Lemma 2.1(3).) No eigenfunction is chosen and no disintegration over the
nonatomic π is needed. ∎

---

## 4. Proof of Theorem A

**Part 3.** For any invariant ξ the event {T_n=t, offset=j} is the j-th shift of the event "n-tile left boundary of type t", so its ξ-mass does not depend on j<L_t. So
P(offset=j | T_n=t, Ξ)=1/L_t, free of Ξ. By Lemma 1.6, I(A_n;Ξ)=I(T_n;Ξ)+I(offset;Ξ|T_n)=I(T_n;Ξ). ∎

**Part 2.** Assume ν non-ergodic; fix b and n>b.

(i) *One level, i ≥ 1.* Let π_i = P(c_i=2 | Ξ_i, Z_{>i}). On L, π_i∈{0,1} (Lemma 3.4). On L^c the component Ξ_i=e(I(1))=e(I(2)) is a function of Z_{>i}, and c_i is
independent of Z_{>i} with P(c_i=2)=2/3. By concavity of h₂ (Jensen),
 H(c_i | Ξ_i, Z_{>i}) = E[1_{L^c}h₂(π_i)] ≤ P(L^c) h₂(E[π_i|L^c]) = (1−p)h₂(2/3).
This bounds a conditional entropy given the component; no entropy of the unconditioned mixture is substituted for a component-wise bound.

(ii) Offsets: k_{i−1} given everything above is uniform on [0,c_i): cost E log c_i = 2/3 bit.

(iii) *Chain rule*, top-down c_n,k_{n−1},c_{n−1},…,k₀,c₀. For 1 ≤ i ≤ n−b,
 H(c_i | Ξ, Z_{i+1..n}) ≤ H(c_i | Ξ_i, Z_{i+1..i+b}) =: g(b),
as Ξ_i is a function of Ξ (Lemma 3.2.1). g(b) does not depend on i ≥ 1, since (Ξ_i,c_i,Z_{>i}) is a fixed function of x^(i) ~ ν′ and k_{i−1} is uniform on [0,c_i) given x^(i).
The remaining letters cost ≤ b+2 bits. So H(A_n|Ξ) ≤ (2/3)n+(n−b)g(b)+b+2.

(iv) Divide by n, let n→∞ with b fixed, then b→∞ (the order is essential). Martingale convergence for the finite-valued c₁ gives g(b)↓H(c₁|Ξ₁,Z_{>1}) ≤ (1−p)h₂(2/3). So
limsup H(A_n|Ξ)/n ≤ 2/3+(1−p)h₂(2/3).

(v) H(A_n)=1+n log 3 and log 3=2/3+h₂(2/3), so liminf I(A_n;Ξ)/n ≥ p h₂(2/3) ≥ ½h₂(2/3) = 0.459147917…. ∎

**Part 1 (no atoms).** Let ξ be an atom of π of mass w and η=D_*ξ. From D_*ν=ν and uniqueness of the ergodic decomposition,
π{η}=∫_{D_*ξ′=η}(ξ′(B)/ν(B))dπ(ξ′), with ν(B)=2/3 (the sum runs over the lifts ξ′ of η).
Let d=η[2] be the density of 2 in η. By Kac's formula every lift ξ′ of η has ξ′(B)=1/(1+d) (B is complement-invariant, so both
C-twins have the same value). Hence π{η} ≥ m·w·(3/2)/(1+d), with m=2 if η is locked (ξ and C_*ξ≠ξ are both atoms of mass w over η, as π is
C-invariant) and m=1 if η is free (ξ is the unique lift). Since d ≤ 1 the factor is at least 3/2 at locked levels and at least 3/4 at free levels.

> Repaired after refereeing. The refereed text used ξ[2] in place of η[2] in Kac's formula; this gave "ξ(B)=2/3 at free levels" and
> "π{η} ≥ 2w at locked levels", and neither is justified. The argument below, with the corrected factors, was checked by a separate blind
> referee.

Along the chain ξ, D_*ξ, D_*²ξ, … (all ≠ ν) the atom masses satisfy w_{j+1} ≥ (3/4)w_j at free levels and w_{j+1} ≥ (3/2)w_j at
locked levels. By Theorem 2.5(d) and Corollary 2.4 there is a first locked level ℓ, after which no two free levels are adjacent; so among
the first k levels after ℓ the number F of free levels is at most the number L of locked levels plus 1. Hence
w_{ℓ+k} ≥ w_ℓ(3/4)^F(3/2)^L ≥ (3/4)w_ℓ(9/8)^L → ∞ as L → ∞ (there are infinitely many locked levels), contradicting w ≤ 1. (Using d ≤ 2/3
on X sharpens the factors to 9/5 and 9/10, and the bound to (9/10)w_ℓ(81/50)^L.) ∎

---

## 5. Theorem B

**Lemma 5.1.** For i ≥ 0 let B_i := 0 if Ξ_i=C_*Ξ_i, and otherwise ± according to the first cylinder in a fixed enumeration on which Ξ_i and C_*Ξ_i differ. B_i is Borel with ≤ 3 values,
σ(Ξ_i)=σ(Ξ_{i+1},B_i) mod null sets, hence σ(Ξ₀)=σ(Ξ_{n+1},B_n,…,B₀).

*Proof.* Ξ_i is an ergodic lift of Ξ_{i+1}=D_*Ξ_i; by Lemma 2.1 the lift is unique (free) or one of two C-twins with opposite labels (locked). So ξ↦(D_*ξ,B(ξ)) is Borel and injective on
ergodic ξ; Lusin–Souslin makes the inverse Borel. ∎

**Proof of Theorem B.**
(1) x^(n+1) is a function of (c_{n+1},Z_{n+2},…), independent of A_n. So Ξ_{n+1} ⊥ A_n.
(2) By Lemma 5.1 and the Kolmogorov–Dobrushin chain rule (general conditioning),
 I(A_n;Ξ₀)=I(A_n;Ξ_{n+1})+Σ_{i=0}^n I(A_n;B_i|Ξ_{i+1}) = Σ_{i=0}^n[H(B_i|Ξ_{i+1})−H(B_i|Ξ_{i+1},A_n)],
since (Ξ_{n+1},B_n,…,B_{i+1}) encodes exactly Ξ_{i+1}.
(3) (Ξ_i,Ξ_{i+1}) is a fixed function of x^(i) ~ ν′ for i ≥ 1, so H(B_i|Ξ_{i+1}) =: h_back is constant for i≥1. By C_*π=π and D_*C_*=D_*, uniqueness of disintegration over D_* gives
C_*π_η=π_η, so the two twins over a locked η have π-weight 1/2 each. Under σ they are tilted by the run-length mean of the lift: weights (1+ξ₊[2])/3 and (2−ξ₊[2])/3 (ξ₋[2]=1−ξ₊[2]). Hence
H(B_i|Ξ_{i+1}=η)=h₂((1+ξ₊[2])/3) on locked η, 0 on free η, and h_back=∫_{η locked}h₂((1+μ_η[2])/3)dσ(η), σ(locked)=p. (Fair weights would give p, an overstatement.)
(4) For 1≤i≤n−b, A_n ⊇ (Z_i,…,Z_{i+b}), so H(B_i|Ξ_{i+1},A_n) ≤ G_b := H(B_i|Ξ_{i+1},Z_i,…,Z_{i+b}), independent of i≥1; G_b↓0 (Lévy upward: c_i,Z_{>i} determine x^(i), hence Ξ_i and B_i). Each term is ≤ 1, so
(1/n)Σ_i H(B_i|Ξ_{i+1},A_n) ≤ G_b+(b+1)/n; take n→∞ then b→∞. The i=0 term has law ν rather than σ and is O(1).
(5) So I(A_n;Ξ₀)=n h_back+o(n), and I(T_n;Ξ₀)=I(A_n;Ξ₀) by Theorem A.3.
(6) Every run in a point of X has length ≤ 2, so every three consecutive letters contain a 2 and a 1, giving μ[2]∈[1/3,2/3] for every invariant μ on X. Then (1+μ[2])/3∈[4/9,5/9],
h_back ≥ p h₂(4/9)=0.9910760598…·p ≥ 0.4955380299 for p ≥ 1/2. Also h₂≤1 gives h_back ≤ p. ∎

**Remark 5.2.** The upper bound I(A_n;Ξ) ≤ p n+1 also holds (a free level has one lift, a locked level two). Better constants than 0.4955 follow from a better bound for p, or from a uniform bound on the density
of 2 in invariant measures closer to 1/2. *Added in version 1.4:* by [FL, Corollary 1(a) and Lemma 4], p ≥ 40/67 and this density lies in [4/9, 5/9],
so h_back ≥ (40/67)·h₂(13/27) > 0.5964, by hand.

**Remark 5.3 (strict inequality).** *[Added in version 1.2; checked by a separate reader.]* *If ν is not ergodic then p > 1/2, so h_back > h₂(4/9)/2.*

*Proof.* Write Δx = x^(1). Draw x from ν′ = (x₀/(3/2))·ν, which is Δ-invariant and equivalent to ν, and let Ξ_i be the ergodic component of
Δ^i x. By Lemmas 3.2 and 3.3 the sequence (Ξ_i)_{i≥0} is stationary, Ξ_{i+1} = D_*Ξ_i, each Ξ_i has law σ, and P(Ξ_i locked) = p. Let L_i be
the event that Ξ_i is locked and F_i its complement. The components are ergodic and ν is not, so Ξ_i ≠ ν for all i. By Theorem 2.5(d) almost every chain has a locked level, and by Corollary 2.4 it
has no two consecutive free levels after it. So 1[F_i ∩ F_{i+1}] → 0 almost surely, and by stationarity and bounded convergence
P(F_i ∩ F_{i+1}) = 0 for every i. Hence 1 − p = P(F_i) = P(F_i ∩ L_{i+1}) ≤ p. Suppose p = 1/2. Then
P(L_i ∩ L_{i+1}) = p − P(F_i ∩ L_{i+1}) = 0, so locked and free levels alternate almost surely. So the set E of Lemma 3.3 satisfies
E = Δ⁻²E mod ν′, and ν′(E) = 1/2. Then E = Δ⁻²ⁿE mod ν′ for all n. Since x^(2n) is a function of (Z_{2n}, Z_{2n+1}, …), E is mod ν′ a
function of these variables, for every n ≥ 1. The Z_j are independent under ν′, so ν′(E) ∈ {0, 1} by Kolmogorov's zero–one law, a contradiction. ∎

The argument gives no positive lower bound for p − 1/2. Such a bound is [FL, Corollary 1] (added in version 1.4): p ≥ 40/67 by hand, and p ≥ 0.59999
with a computer-assisted letter bound; then h_back > 0.5999. With p > 1/2 only, if one imports the computer-assisted bound |μ[2] − 1/2| ≤ 0.00008 for all invariant
measures on X (`results/density/tile-theorem/NOTE.md`, §3), then (1+μ[2])/3 is within 0.00008/3 of 1/2, and
h_back ≥ p·h₂(1/2 − 0.00008/3) > h₂(1/2 − 0.00008/3)/2 > 0.49999999.

**Remark 5.4.** A proof of ergodicity along these lines would need an upper bound on I(T_n;Ξ)/n below the thresholds along a subsequence; this note does not provide one.

**Remark 5.5 (the rate at a single site).** *[Added in version 1.4.]* Theorem B is about means. The same rate holds pointwise. Let [A_n] be the set of the points with
the same address to depth n as x. Then ν[A_n] = 1/(2·3ⁿ), and I(A_n;Ξ) is the mean of i_n(x) = log(Ξ[A_n]/ν[A_n]). By [DL, Theorem 7.1], −(1/n) log Ξ[A_n] → log 3 − h_back
for ν-almost every x and in L^p for every p < ∞. (That note uses natural logarithms.) So i_n/n → h_back in the same sense. The number i_n is the same for the type T_n in place of the address: the set of the points with
the type of x consists of the address sets for the possible offsets in the tile; these are shifts of each other, so they have equal mass under ν, and equal mass under Ξ.

## 6. Computations

`code/digits_check.py` (exact enumeration, n ≤ 8: bijection A_n ↔ (T_n,offset), carry map = move right, run lengths read from the site, flip identity, P(c₁=2)=2/3);
`code/toy_back.py`, `code/toy_slope.py` (a nonergodic toy with run lengths {1,3}, all levels locked: Theorem B's analogue predicts 0.988304 bits per level, fair weights would predict 1.000;
exact computation gives 0.988304). Run `./check.sh`; expected outputs are in `expected/`. The toy tests the locked-level identity exactly; the mixed locked/free case is not tested.

## References

- [FL] J. Paglino, *If Dekking's law is not ergodic, its balanced components have mass at most 27/67*, this repository, [structure/free-levels](../../structure/free-levels/NOTE.md).
- [DL] J. Paglino, *The size of windows under Dekking's law on smooth words*, this repository, [measures/dekking-law](../../measures/dekking-law/NOTE.md).
- R. Oldenburger, *Exponent trajectories in symbolic dynamics*, Trans. Amer. Math. Soc. 46 (1939), 453–466.
- W. Kolakoski, Problem 5304: Self generating runs, Amer. Math. Monthly 72(6) (1965), 674.
- M. S. Keane, *Ergodic theory and subshifts of finite type*, in Ergodic Theory, Symbolic Dynamics and Hyperbolic Spaces, Oxford Univ. Press, 1991, 35–70 (the frequency conjecture that motivates ν_sym).
