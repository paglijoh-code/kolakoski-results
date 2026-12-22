# Regular biased fixed laws of the run-length derivative: a one-type criterion, and a three-edge lemma

**Author:** Johnny Paglino

**Abstract.** Let K = 1,2,2,1,1,2,1,2,2,1,… be the Kolakoski sequence (the sequence equal to its own run-length sequence). A shift-invariant probability μ on binary words with
runs of length at most 2 is a *fixed law* if its run-start derivative D_*μ equals μ; it is *biased* if its mean letter b differs from 3/2, and *regular* if the normalised window errors
∫|B_h/h − b|dμ (B_h the sum of the next h letters) are summable along h = 2^j. We give an exact criterion for the existence of a regular biased fixed law in terms of one
infinite tree of "types" (a letter together with an infinite ray of phase bits): such a law of mean b exists *if and only if* some double type e (one that has two children) satisfies three tests, (R) the first-return series
of e at weight b^{−j} sums to 1, (S) the weighted number of paths that have not yet returned is finite, and (V) a summable-length-change condition under an explicit weighting. Both
directions are proved here. We also prove a
*three-edge lemma*: in the tree of types, three consecutive edges whose labels are not all equal determine, after n expansions, all but the last edge of the expansion of a single edge at the same column. **This is a conditional framework: it does
not decide whether K, or any smooth word, has a regular biased law, and no type satisfying (R), (S), (V) at a b ≠ 3/2 is known.**

**Status:** Version 2. Proved; independently refereed (blind); computations rerun. Computer-assisted: only the finite check of the three-edge lemma (§5). The proof of Proposition 4.1, on which the "only if" direction of Theorem 1 rests, was added in this version and checked by a separate reader.

**Disclosure.** This result was discovered with AI research tools, directed by the author. The proof was checked by an independent blind AI referee and all computations were rerun.

---

## 1. Definitions

**Smooth words.** Let X be the set of two-sided words over {1,2} all of whose iterated run-length derivatives exist and lie in {1,2}^ℤ (the *full smooth hull*); such words contain neither 111 nor 222.
S is the shift. For an invariant probability μ with mean letter m(μ) = ∫x₀dμ ∈ [4/3, 5/3], A denotes restriction to run starts followed by reading run lengths with the marked run at the origin, and D = A/μ(run start) the normalised derivative; μ(run start) = 1/m(Dμ). A *fixed law* satisfies Dμ = μ, in which case its run-start probability is 1/b with b = m(μ).
A fixed law is *biased* if b ≠ 3/2. Put, for h ≥ 1, B_h = x₁+⋯+x_h and d_h(μ;b) = ∫|B_h/h − b|dμ. A law of mean b is *regular* if Σ_{j≥0} d_{2^j}(μ;b) < ∞.

**Types.** A *type* is t = (a,x) with a ∈ {1,2} the *letter* and x ∈ {0,1}^ℕ an infinite ray of phase bits. The maps g_i (i = 1,2) on rays are defined by
 g_i(c,y) = (1−c, g_{1+c}^i y)
(applied recursively: the first k output bits depend only on the first k input bits, so g_i is a well-defined homeomorphism of {0,1}^ℕ). Write x = (c,y) and v = 1+c. The ordered children of t = (a,x) are
 (v, y) and, only when a = 2, (v, g_v y).
Call t a *single* if a = 1 and a *double* if a = 2. A type is thus an exact infinite object; "equal" always means equality of the whole ray.
Let M be the matrix of child counts (M_{tu} = number of children of t equal to u). Define L_n(t) = (M^n 1)_t, the number of level-n descendants counted with multiplicity (the length of the *n-tile* of t); L₀ = 1, L₁(t) = a.

**Edges and walks.** The *edge* of t = (a,x) runs from the column x to the column g_a x. A *walk* is a finite sequence of edges, each starting at the column where the previous one ends. Write τ for expansion: τ(t) is the list of children of t in order; τ of a walk is the concatenation.

**Lemma 1.1 (expansion of a walk is a walk, with alternating run colours).** If t = (a,x), x = (c,y), v = 1+c, then τ(t) is a walk from y to g_v^a y = S(g_a x) (S the shift on rays). If t′ follows t in a walk, then the last child of t has letter 1+c and the first child of t′ has letter 2−c, so consecutive letters differ; hence τ(walk) is a walk whose letter word is the alternating run expansion of the letter word of the original walk.

*Proof.* The children of t run from y to g_v y and, if a=2, from g_v y to g_v² y; in either case the last target is g_v^a y. Since g_a x = (1−c, g_v^a y), this is S(g_a x), where the next edge's expansion starts. The first child of t′, whose source is g_a x with first bit 1−c, has letter 2−c; the last child of t has letter 1+c. ∎

Consequently the n-tile word of a type (the letters of the level-n descendants, in order) is obtained from the (n−1)-tile word by replacing each letter a by a run of a equal letters, with colours alternating: every tile word is a smooth word with no 111 and no 222, and the list of all its run lengths, the two end runs included, is the previous tile word.

**Paths.** Fix a *root* e. A *path* from e is a sequence of types, each a child of the previous one; paths are counted with multiplicity.
- f_j := number of paths from e of length j that return to e at time j and not before (j ≥ 1).
- s_{j,t} := number of paths of length j from e to t with no visit to e at times 1,…,j (time 0 is allowed); s_j := Σ_t s_{j,t}; s_{0,e} = 1. (Includes paths that never return.)

For a given b > 1 put z = 1/b and
 (R) Σ_{j≥1} f_j z^j = 1, (S) S := Σ_{j≥0} s_j z^j < ∞,
and define the probability row q_t := S^{−1} Σ_j s_{j,t} z^j and
 D_k := b^{−k} Σ_t q_t |L_{k+1}(t) − b L_k(t)|, (V) Σ_{k≥0} D_k < ∞.

## 2. Main results

> **Theorem 1.** Let b > 1, b ≠ 3/2.
> (a) If some double e satisfies (R) and (S) at b, then there is a shift-invariant probability μ on the full smooth hull with Dμ = μ and mean b. If moreover (V) holds, μ is regular, i.e. a regular biased fixed law of mean b exists.
> (b) Conversely, if a regular biased fixed law of mean b exists, then some double e satisfies (R), (S) and (V) at b.

> **Lemma 2 (three edges).** Let t = (a,x) be an edge, and let W be a walk of three edges starting at x whose three labels (letters) are not all equal. Then for every n, all but the last edge of τⁿ(t) occur identically (with all their marks, i.e. as typed edges), in order, at the beginning of τⁿ(W). The mirror statement holds for walks ending at a common target (the common *last* children, stripping from the right).

Theorem 1 does not decide whether a regular biased law exists, for K or any other smooth word: no type is known to satisfy (R), (S), (V) at b ≠ 3/2.

---

## 3. Proof of Theorem 1(a)

**Step 1: the eigenrow.** The row q satisfies qM = bq. For u ≠ e: extending a path counted by s_{j,t} by one child u ≠ e gives exactly the paths counted by s_{j+1,u}, so Σ_t s_{j,t} M_{tu} = s_{j+1,u}; hence (qM)_u = S^{−1}Σ_j s_{j+1,u} z^j = b q_u (note s_{0,u} = 0 for u ≠ e). At u = e: Σ_t s_{j,t} M_{te} = f_{j+1}, so S (qM)_e = Σ_{j≥0} f_{j+1}z^j = b Σ_{j≥1} f_j z^j = b by (R), while S q_e = s_{0,e} = 1 (s_{j,e} = 0 for j ≥ 1). So (qM)_e = b q_e. Also Σ_t q_t b^{−n}L_n(t) = q M^n 1/b^n = 1.

**Step 2: the cylinder measures.** For a finite word w of length h and a type t let C_n(t,w) be the number of occurrences of w inside the letter word of the n-tile of t, and put
 μ_n[w] := b^{−n} Σ_t q_t C_n(t,w).
For each w, μ_n[w] is nondecreasing in n: the n-tile of t is the concatenation of the (n−1)-tiles of its children (Lemma 1.1, the adjacent tiles join with no change), so occurrences inside child blocks already give μ_{n−1}[w] (by qM = bq), and crossings only add. The total one-letter mass is 1, and for each fixed h the mass missing at the block ends is at most (h−1)b^{−n}. So μ[w] := lim μ_n[w] exists, and the two cylinder-consistency identities (Σ over the next or previous letter) hold; this defines a stationary probability μ on {1,2}^ℤ. Its mean is Σ_t q_t L₁(t) = b.

**Step 3: Dμ = μ and smoothness.** There are no triples. Restrict to run starts and read h successive run lengths. In a tile of order n+1 these counts agree with the counts of the same word at order n up to O(h) end effects per tile (Lemma 1.1: the (n+1)-tile word is the alternating run expansion of the n-tile word). After normalisation and passage to the limit this gives Aμ = μ/b, hence Dμ = μ. The derivative of μ has no triples a.s., and the same repeats at each finite depth; the simultaneous full-depth statement follows by countability and stationarity. So μ lives on the full smooth hull. (No periodic padding is treated as smooth.)

**Step 4: regularity from (V).** Fix k and a test length h. Partition the n-tile (n ≥ k) into k-tiles. A complete k-tile occurs inside at most h windows of size h, and each of the two end pieces contributes at most 2^k to the absolute centred sum. Average over windows, divide by h, and use qM^{n−k} = b^{n−k}q to get, in the limit,
 d_h(μ;b) ≤ D_k + 2^{k+1}/h. (1)
Take h = 2^l, k = ⌊l/2⌋: Σ_l d_{2^l} ≤ Σ_l D_{⌊l/2⌋} + Σ_l 2^{⌊l/2⌋+1−l} < ∞ under (V). This proves (a). ∎

## 4. Proof of Theorem 1(b)

**Proposition 4.1.** Let μ be a regular biased fixed law of mean b ≠ 3/2 on the full smooth hull. Let Q be the distribution of the exact marked type at the origin in the coherent expansion tower of μ (defined in the proof). Then
 (N1) Q is purely atomic, QM = bQ, and Σ_k b^{−k}Σ_t Q_t|L_{k+1}(t) − bL_k(t)| < ∞;
 (N2) for each atom t of Q, b^{−n}L_n(t) → H_t, with Σ_tQ_tH_t = 1 and MH = bH.

*[The proof was added in version 2 and checked by a separate reader.]*

*Proof of Proposition 4.1.*

*Setting.* μ is an invariant law on the hull with Dμ = μ, mean b ≠ 3/2 and Σ_j d_{2^j}(μ;b) < ∞. Run starts have μ-probability 1/b.

**Tower.** Let B_k be the event that the origin is a run start through k derivations. By induction μ(B_k) = b^{−k}, and under μ(·|B_k) the k-th derivative has law μ. Dropping the bottom row of a word drawn from μ(·|B_k) gives a word drawn from μ(·|B_{k−1}). So by Kolmogorov's theorem there is one probability space with rows Y_0 (top), Y_1, Y_2, …, where ΔY_{j+1} = Y_j, Y_0 has law μ and Y_j has law μ(·|B_j). Put ε_j = (Y_{j+1})_0 − 1. The type of the origin of Y_0 is t = ((Y_0)_0; ε_0, ε_1, …), and Q is its law.

**Counting.** Let L_j be the length in Y_j of the j-fold expansion of the first r letters of Y_0. It is the time of the r-th return of Y_j to B_j. The law μ(·|B_j) is invariant under the first return map to B_j, so by Kac's formula (every orbit meets B_j, since the gaps are at most 2^j), for f ≥ 0,

  E Σ_{0≤i<L_j} f(S^iY_j) = r·b^j·∫f dμ.  (4)

**Window errors.** L_{j+1} − bL_j is the sum of y − b over the L_j letters y of this word. Replace each summand by the average of the next n summands of the row. This changes the sum by at most 2n, since |y − b| ≤ 2/3. By (4),

  e_j(r) := E|L_{j+1} − bL_j|/(r b^j) ≤ d_n(μ;b) + 2n/(r b^j)  for every n ≥ 1.  (5)

Take n = n_j = 2^{⌊(log₂r + j log₂b)/2⌋}. As b ≥ 4/3, each power of 2 is used for at most five j. So Σ_j d_{n_j} ≤ 5Σ_{2^i ≥ √r/2} d_{2^i}, and Σ_j 2n_j/(r b^j) = O(r^{−1/2}). Hence Σ_j e_j(r) < ∞ for every r, and it tends to 0 as r → ∞. For r = 1 we have L_j = L_j(t), and this is the third statement of (N1).

**Q is purely atomic.** Let η = |b − 3/2|/8, and let G_r be the event Σ_j |L_{j+1} − bL_j|/(r b^j) ≤ η. By Markov's inequality P(G_r^c) ≤ Σ_j e_j(r)/η → 0. On G_r, L_j ≥ (1 − η) r b^j for all j, so

  |L_{j+1}/L_j − b| ≤ η/(1 − η) < |b − 3/2|.

L_{j+1}/L_j is the mean letter of the expanded word in row j. Given this word in row j − 1, there are two candidates for it in row j; they are complementary, and their means add up to 3. So exactly one of them has its mean on the same side of 3/2 as b, and on G_r this decides ε_{j−1}. Inductively, on G_r the whole type t is a function of the first r letters of Y_0. So Q gives mass at least P(G_r) to a set of at most 2^r types. Let r → ∞.

**QM = bQ.** Let 𝒯 be a set of types that depends only on the letter and the first k phases, and let z have law μ(·|B_{k+1}). The letters of the k-th derivative of z are the visits of z to B_k, and the children of the origin of its (k+1)-st derivative are the visits before the first return to B_{k+1}. By Kac's formula the expected number of these visits with type in 𝒯 is μ(B_k, type in 𝒯)/μ(B_{k+1}) = b^{−k}Q(𝒯)/b^{−k−1} = b·Q(𝒯). So the expected number of children in 𝒯 of a type drawn from Q is b·Q(𝒯), for these 𝒯 and then for all Borel sets 𝒯. This is QM = bQ. In particular children of atoms are atoms.

**(N2).** By (N1), for each atom t the sequence b^{−k}L_k(t) is Cauchy, and b^{−k}L_k is Cauchy in ℓ¹(Q). Let H_t be its limit. Since Σ_t Q_tL_k(t) = QM^k1 = b^k, Σ_t Q_tH_t = 1. From L_{k+1}(t) = Σ_u M_{tu}L_k(u) we get MH = bH on the atoms. ∎

**Proof of (b) from Proposition 4.1.** Let H be as in (N2). If H_t = 0 then MH = bH forces H_u = 0 for every child u of t. Call a state *active* if Q_tH_t > 0. Active states exist, because Σ_t Q_tH_t = 1. If t is active, some child u has H_u > 0, and Q_u ≥ Q_t/b > 0, so u is active. If no active state were a double, the only child of each active state would again be a single, so L_n(t) = 1 for all n and H_t = lim b^{−n} = 0, a contradiction. So an active double e exists.

*(R) and (M).* Define the kernel P(t,u) = M_{tu}H_u/(bH_t) on active states. It is stochastic (MH = bH) with stationary probability Q_tH_t (QM = bQ), so every state of positive stationary mass is positive recurrent. The probability of a particular path e = t₀ → … → t_j = e in this kernel is Π H_{t_{i+1}}/(bH_{t_i}) = b^{−j} (telescoping). Every path from e that returns to e stays active (a zero-height state has only zero-height children). Positive recurrence of e gives Σ_j f_j b^{−j} = 1, which is (R), and Kac's formula gives the finite mean Σ_j j f_jb^{−j} < ∞.

*(S).* The reverse transition from t to u, Q_uM_{ut}/(bQ_t), is stochastic, since (QM)_t = bQ_t; no stationarity of Q is needed. Reverse a path counted by s_{j,t}: u₀ = e, …, u_j = t with u₁,…,u_j ≠ e. Its probability in the reverse chain started at t is b^{−j}Q_e/Q_t, and these reversed paths are exactly first hits of e (the chain visits e only at its end), so for distinct j they are disjoint events. Therefore Q_e Σ_j b^{−j}s_{j,t} ≤ Q_t for every t (note Q_t > 0 whenever s_{j,t} > 0). Summing over t, S ≤ 1/Q_e.

*(V).* Hence q_t ≤ Q_t/(S Q_e), so D_k ≤ (SQ_e)^{−1} b^{−k}Σ_tQ_t|L_{k+1}(t) − bL_k(t)|, which is summable by (N1). ∎

(Both directions combine into: a regular biased fixed law of mean b exists iff some double satisfies (R), (S), (V) at b.)

---

## 5. The three-edge lemma

**Proof of Lemma 2.** Remove a common prefix from the two inputs. State of the induction: the unresolved small side is one edge, and the long side has at least three edges, the first three not all equal, with no triple. Their expansions start with the same edge when the first letters agree, in which case the small side is exhausted. If the first letters differ and the small side is a double, one edge remains unresolved after stripping the common first child; the long side loses one letter out of at least four (its first three had total length at least four), so it still has at least three edges; after stripping, the two new first letters have **opposite colours** (Lemma 1.1: expansion of a walk alternates colours), so the same state recurs and never becomes "one against two". The expansion of the long side has no triples by alternation of its runs. The new comparison starts at the same exact column. Iterating n times proves the assertion; the number of unresolved sites on the small side is at most one at every stage. For the other end, use the common last child at a fixed target and strip from the right. ∎

The only property of the mixed alphabet {1,2} used is that an unresolved letter has at most two children. With letters {1,3} the lemma fails: take t = 3 and W = 1,3,1; after one expansion the words are v v v and v v̄v̄v̄ v, which agree in one letter only.

**Finite check.** `code/three_edge_check.py` verifies Lemma 2 with full marks (typed edges, on rays truncated to a finite depth) for all 2^11 columns, 9 expansions, all non-constant 3-edge walks on both sides (24,576 cases each): the unresolved remainder is at most 1 in every case. With the hypothesis dropped (walks 111 or 222) the remainder reaches 6 at 7 levels; two edges give 14. Five-edge walks give 1. So both "three letters" and "not all equal" are needed. Run `./check.sh`.

## 6. What this does not do

- It does not decide whether K, or any word in the smooth hull, has a regular biased law. In particular no double e is known with (R), (S), (V) at b ≠ 3/2.
- The tests (R), (S), (V) are tests of *exact* equality of infinite rays; high-precision approximations of e are not substitutes. A successful root is the fixed ray of some finite inverse history, so the search space of roots is countable.

## References and relation to the literature

A systematic prior-art check for this result has not been done. The references below are the closest known to the authors and were not verified against the originals.

- (R) is b-recurrence of the root in the sense of Vere-Jones; q is the taboo-probability left-eigenvector formula; (M) is b-positivity. D. Vere-Jones, *Geometric ergodicity in denumerable Markov chains*, Quart. J. Math. Oxford 13 (1962), 7–28, and *Ergodic properties of nonnegative matrices I*, Pacific J. Math. 22 (1967), 361–386; E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer, 1981, ch. 6 (cited from memory, not rechecked).
- For substitutions on countable alphabets: S. Ferenczi, *Substitution dynamical systems on infinite alphabets*, Ann. Inst. Fourier 56 (2006), 2315–2343 (not rechecked).
- The Kolakoski sequence: R. Oldenburger, Trans. Amer. Math. Soc. 46 (1939), 453–466; W. Kolakoski, Amer. Math. Monthly 72(6) (1965), 674; the frequency problem is due to M. S. Keane, in *Ergodic Theory, Symbolic Dynamics and Hyperbolic Spaces*, Oxford Univ. Press, 1991, 35–70.
- The lemma is a small variant of the folklore fact that expansions of the letters 1 and 2 differ only at the end.
