# Does the Kolakoski sequence contain every smooth word? A chain of reductions to opposite-seed counts

**Author:** Johnny Paglino

**Abstract.** Dekking conjectured that every smooth word is a factor of the Kolakoski sequence K = 1,2,2,1,1,2,1,2,2,1,…. We reduce this statement to counting problems on the rows of K; none of the counting hypotheses is known to hold. (1) If K misses a typed phase key, the fair mass of the keys occupied at the critical depth n decays exponentially in n, and the largest multiplicity C_max of a key at that depth grows exponentially (Theorem 1, Corollary 2). (2) C_max is within a factor linear in the depth of 1 + m_g, where the *opposite-seed count* m_g is the largest m such that some phase string is shared by at least m cuts followed by a 1 and at least m cuts followed by a 2 (Theorem 3). So a subexponential bound for m_g along some sequence of rows implies that every smooth word is a factor of K (Corollary 4). Theorem 3 and Corollary 2 together are exactly the statement called "Input R" in our note on the self-reader barrier, where it was stated without proof (Theorem 5). (3) Given Carpi's theorem that K is cube-free, m_g is subexponential if and only if a *flank-determinant score* is sublinear, and a sublinear score on a share 2^{−o(n)} of the sites already suffices (Theorems 6 and 7).

**Status.** Version 1.2. These are reductions; they do not prove that K contains every smooth word. Every statement was refereed blind by an independent referee, who found no wrong step; the proofs of Theorems 3, 6 and 7 had also been refereed blind in earlier write-ups. All repairs are applied. A finite part of the proof of Theorem 1 was also formally checked; those files are not part of this release. The tile-embedding lemma (TE) is proved in our published notes. Cube-freeness of K is cited from the literature and was not checked by us; only Theorems 6 and 7 use it. Text that no referee has seen is marked *[Not in the refereed version]*. No proof step depends on a computation.

**Disclosure.** This result was discovered with AI research tools, directed by the author. The proof was checked by an independent blind AI referee and all computations were rerun.

**Relation to published notes and prior art.**
- *Two statements that must be kept apart.* (Dek): every smooth word is a factor of K. (UE): the smooth hull X (all two-sided sequences whose finite factors are smooth) is uniquely ergodic. Dekking conjectured both [De]. (UE) implies (Dek): under (UE), K is generic for the unique invariant measure, which gives every smooth word positive mass. The converse is not known. **This note is about (Dek) only.**
- *Tile embedding.* [DZ, Lemma 0.3, Corollary 0.4(a)] and [OM, Corollary 0.3] turn "K contains every typed key" into (Dek). [DZ, Theorem 4] gives a different counting criterion for (Dek): fewer than 2^{(1/2−δ)n} visits to every n-bit phase by smooth words of length 2ⁿ, for infinitely many n.
- *The self-reader barrier.* [SRB] shows that a subexponential bound on opposite-seed counts cannot be proved from properties that K shares with nearby self-readers over {1, 2, 1+2^s}. It uses Input R without proof; this note supplies the proof.
- *Bispecial words and information.* That all bispecial smooth words are obtained by trimming, our (7), is known (Weakley [We]; Cassaigne–Henry [CH, Lemmas 3.5–3.8]). The identity (11) is a finite form of known identities (Cassaigne's bispecial formula; excess entropy). Cube-freeness of smooth words is Carpi's theorem [Ca].
- We did not find the bound (3) or the flank-determinant criterion (Theorems 6, 7) in the literature.

---

## 1. Setting

### 1.1 Cuts, rows, keys

**The sequence, cuts, rows.** K = K₁K₂… is the Kolakoski sequence. Cut i ≥ 0 sits just before K_{i+1}; c(i) := K_{i+1} is its *seed*. Put P(i) = K₁ + ⋯ + K_i. Run number i + 1 of K occupies the cuts [P(i), P(i+1)) and has letter 1 + (i mod 2); these cuts are the *children* of i. Put u_r = P^r(2), I_r = [u_r, u_{r+1}) (the *rows*) and N_r = |I_r|; N = 1, 2, 2, 3, 5, 8, 11, 16, 25, …. P maps I_{r−1} onto the run starts of I_r, and every descendant of a cut of K is a cut of K. Since K avoids 111, N_{j+1} ≥ (4/3)N_j − 2/3, and N_r ≥ (2/3)(4/3)^r for r ≥ 8; also N_r ≤ 2^r. Every three consecutive letters contain a 2, so a sum of d consecutive letters is at least d + ⌊d/3⌋.

**Keys and tiles** [FG, §0], [DZ, §0.2]. The *typed key of depth n* at cut i is Y = (c; b₁, …, b_n) with c = c(i) and b_j = P^{j−1}(i) mod 2; the b_j are its *phases*, listed from the source towards the terminal word. The *n-tile* of i is the cut interval [P^n(i), P^n(i+1)); its word W_n(Y) is obtained from the letter c by n alternating run expansions, the j-th starting with colour 1 + b_j; its length L_n(Y) does not depend on b_n, and Σ_Y L_n(Y) = 2·3^n over the 2^{n+1} keys. For a cut i ∈ I_{r−n} the n-tile lies in I_r, and these tiles partition I_r. We also write keys as strings: for a letter a and a key y = (c; b₁, …, b_n), ay is the key (a; c − 1, b₁, …, b_n) of depth n + 1. The first child of a cut with key ay has key y.

**Crossing maps.** g_c is the map on phase strings given by crossing one letter c: X(i+1) = g_{c(i)}X(i) for the phase strings X_m(i) = (P^j(i) mod 2)_{j<m}. It satisfies g_c(b, t) = (1 − b, g_{1+b}^c t), with the empty string fixed. Each g_c is a binary tree automorphism: bit j of the image is bit j of the argument XOR a function of the bits below j. On keys, T(c, t) = (c, g_c t) is the *next-cut map* (the key of cut i + 1 is T applied to the key of cut i, with the seed replaced by c(i + 1)). Put O(c, t) = (3 − c, g_c t).

**Input (TE)** (tile embedding; [DZ, Lemma 0.3, Corollary 0.4(a)], [OM, Corollary 0.3]). Every smooth word is a factor of a tile word W_h(c; b). Recall (Dek): every smooth word is a factor of K. So if K contains every typed key of every depth, (Dek) holds; equivalently, if (Dek) fails, K misses some typed key.

### 1.2 Critical depth, multiplicities, opposite seeds

For a terminal row r let the *critical depth* be n = n(r) = min{n ≥ 0 : 2·3^n ≥ N_r} (so 2·3^{n−1} < N_r ≤ 2·3^n when n ≥ 1, n(r) → ∞, and n(r) ≤ r) and the *source row* g = r − n; here g = Θ(n): (2/3)(4/3)^r ≤ N_r ≤ 2·3ⁿ gives n ≥ 0.26r − O(1), and N_r ≤ 2^r gives n ≤ 0.64r + O(1). For a key y of depth n let C(y) = C_{r,n}(y) be the number of cuts of I_g with key y. Put

  C_max(r) = max_y C(y),  m_g = max_t min_{c∈{1,2}} #{i ∈ I_g : c(i) = c, X_n(i) = t},

U_r = Σ_{C(y)>0} L_n(y)/(2·3^n), the fair mass of the keys occupied at the critical depth.

m_g is the *opposite-seed count* of [SRB]. Trivially m_g ≤ C_max(r). Since every cut of I_g with key y has L_n(y) terminal descendants, Σ_{C(y)>0} C(y)L_n(y) = N_r, hence

  U_r ≥ N_r/(2·3^n·C_max(r)) > 1/(3·C_max(r))  (n ≥ 1).  (1)

### 1.3 Sampling laws

*[Not in the refereed version: this summary, which follows the referee's list.]*

Four ways of counting occur, and each statement below uses the one named here.
- *Fair record law at depth n*: uniform on the 2·3ⁿ pairs (key Y of depth n, offset in W_n(Y)); a key has mass L_n(Y)/(2·3ⁿ). It is the law of the depth-n key and offset of the origin under Dekking's invariant measure on X [FG, §0]. U_r, q and (2) refer to it. Independence (of the roles in Appendix A.1) is used only under this law, never for K.
- *Site law of row r*: uniform on the N_r sites of I_r; a key has mass C(Y)L_n(Y)/N_r. Theorem 7 refers to it.
- *Counts of source cuts*: C_max, m_g and (3) are worst-case counts of cuts of I_g, not weighted by length, and T*_B is a maximum over sites. No probability is involved.
- *Occurrence law of one key*: P₀ is uniform on the occurrences of the padded word of one fixed key, and Q is uniform on a selection of them. (11)–(15) refer to these two laws; passing from P₀ to Q costs d₀ = log(M/m).

---

## 2. Results

### 2.1 Multiplicities and opposite seeds

**Theorem 1 (omitted keys force exponentially small support).** Suppose no cut i ≥ 2 of K has its depth-h key in a nonempty set Z of keys of depth h. Put H = h + 1 and

  q = 3^{−H} Σ_{z∈Z} Σ_{c∈W_h(z)} c  (letters counted with multiplicity).

Then q > 0, and for all r ≥ n ≥ 0,

  Σ_{C_{r,n}(y)>0} L_n(y) ≤ 2·3^n·(1 − q)^{⌊n/H⌋}.  (2)

More generally, with c_n = N_r/(2·3^n), R_n = C_{r,n}/c_n, H_n = L_n/(2·3^n) and E_{r,n}(b) = Σ_y H_n(y)(R_n(y) − b)_+, one has 1 − E_{r,n}(b) ≤ b(1 − q)^{⌊n/H⌋} for b ≥ 0.

**Corollary 2.** If K misses a typed key, then C_max(r) > (1 − q)^{−⌊n(r)/H⌋}/3 for every r with n(r) ≥ 1; so C_max grows exponentially in n(r). Consequently, **if C_max(r) = e^{o(n(r))} along some increasing sequence of rows, or U_r ≥ e^{−o(n(r))} along one, then (Dek) holds: every smooth word is a factor of K.**

*Proof.* Let Z consist of one missed key, of depth h; this fixes H and q before r is chosen. Then (2) at n = n(r) gives U_r ≤ (1 − q)^{⌊n/H⌋}; combine with (1). If (Dek) fails, K misses a typed key by (TE), and since n(r) → ∞, both hypotheses fail along every increasing sequence of rows. ∎

*[Not in the refereed version:* q < 1, so the bound makes sense. Some depth-h key occurs at a cut i ≥ 2, so Z is not the set of all keys; every key has positive fair mass; and q is the fair mass of the depth-H records whose key begins in Z (Appendix A.1).*]*

**Theorem 3 (the largest multiplicity and the opposite-seed count).** For every row r,

  m_g ≤ C_max(r) ≤ 1 + g(4 + 2m_g).  (3)

**Corollary 4.** If log(1 + m_g) = o(n(r)) along some increasing sequence of rows, (Dek) holds.

*Proof.* (3) gives C_max = e^{o(n)} there, since g = O(n); apply Corollary 2. ∎

**Theorem 5 (Input R of [SRB, §1.2]).** There, C_max(r) is the largest number of cuts i ∈ I_g, g = r − n(r), sharing the same typed key (c_i, X_{n(r)}(i)), and m_g is the opposite-seed count at row g and depth n(r); these are the definitions of §1.2. The statement reads: For K:
1. C_max(r) ≤ 1 + g(4 + 2m_g);
2. if C_max(r) = e^{o(n(r))} along some increasing sequence of rows r, then K contains every smooth word.

*Proof.* Part 1 is the upper bound of Theorem 3, for every r. Part 2 is the C_max half of Corollary 2. ∎

The consequence that [SRB] draws from Input R (after "Hence") is Corollary 4. Theorems 1, 3 and 5 and Corollaries 2 and 4 do not use cube-freeness.

The interest of m_g and why its subexponential bound cannot come from self-reading alone are discussed in [SRB]. Small values of m_g are observed in all rows computed (context, not used).

### 2.2 Flank determinants

Let V = K_{u_r+1} ⋯ K_{u_{r+1}} be the word of the terminal row; all factor counts are in this one finite word, overlaps allowed. For a word Z let M(Z) be its number of occurrences, F_Z(a, b) = M(aZb) for letters a, b, m°(Z) = Σ_{a,b} F_Z(a, b) (occurrences with both neighbours inside V), and

  d(Z) = |det F_Z| / (M(Z)·m°(Z))  (0 if m°(Z) = 0).

So d(Z) = (m°/M)·|det(F_Z/m°)| ∈ [0, 1/4]: four equal entries cost zero however large they are. The *height* h(Z) is the number of times one can delete the whole first and last runs and pass to the run lengths of what remains, each step requiring at least two runs. For a terminal site x and a cutoff B ≥ 1 put

  T_B(x) = Σ_{J ∋ x, h(V[J]) ≥ n, M(V[J]) > B} d(V[J]),

a sum over intervals J of the row (one term per interval). Let T*_B = max_x T_B(x), Θ = 13(g + 1), R_B = 13(ln B + 1/4) (R₁ = 0), and f(z) = h₂(min(1/2, 2z)) with h₂ the binary entropy (logarithms in bits).

**Theorem 6 (flank determinants bound the multiplicities).** *Uses the cube-freeness of K [Ca], an input we did not check, for (4) and the equivalences.*

  m_g ≤ C_max(r) ≤ 6 + 2^{8 + Θ·f((T*_B + R_B)/Θ)}.  (4)

Conversely T*₁ ≤ 13(ln(2C_max) + 1/4). Hence, along any increasing sequence of rows and for any cutoffs with log B = o(n), the following are equivalent: log(1 + m_g) = o(n); T*_B = o(n); for every η > 0 the longest chain, under strict containment, of intervals counted in T_B with d ≥ η has length o(n). If C_max ≥ 2^{γn} for a fixed γ > 0, some η = η(γ) > 0 works for all large such rows: there is a chain of at least ηn intervals with M(Z) > 2^{ηn}, d(Z) ≥ η and distinct heights.

**Theorem 7 (a sublinear score on a small share of sites suffices).** *Uses the cube-freeness of K [Ca], an input we did not check. "Sites" refers to the uniform site law of row r.*
- (a) Suppose that along an increasing sequence of rows there are cutoffs with log B = o(n) and sets of at least N_r·2^{−o(n)} terminal sites on which T_B(x) = o(n) uniformly. Then U_r ≥ 2^{−o(n)} along that sequence, and (Dek) holds.
- (b) If (Dek) fails, there is δ > 0 such that on every sufficiently late row, all terminal sites except a fraction at most 2^{−δn} lie in a nested chain of at least δn intervals with distinct heights h ≥ n, multiplicities M > 2^{δn} and d ≥ δ; each interval of the chain contains the whole source tile of the site; and in each such table both cells of one opposite pair (F(1,1), F(2,2) or F(1,2), F(2,1)) contain at least δM(Z) occurrences.

The point of (a) is the exceptional set: a lower bound for the average score alone would leave room for a large set of low-score sites. Neither the hypothesis of (a) nor a subexponential bound on m_g is known for K. The proofs of Theorems 1, 3, 6 and 7 are in Appendix A.

---

## Appendix A. Proofs

### A.1 Theorem 1

*Records.* A depth-n record is a pair (key Y of depth n, offset in W_n(Y)); there are Σ_Y L_n(Y) = 2·3ⁿ of them, and the fair law is uniform on them (§1.3). Splitting a tile at its first child gives W_{j+1}(1y) = W_j(y) and W_{j+1}(2y) = W_j(y)W_j(Ty) (T is the next-cut map). So the depth-(j+1) tile containing a given depth-j tile of key y plays one of three *roles*: 1y, 2y (first part) or 2T⁻¹y (second part, offset shifted by L_j(T⁻¹y)); the two parts of a double are separate roles even when the types coincide. Encoding a record by its terminal letter and its n successive upward roles is a bijection onto {1, 2} × {roles}ⁿ (the finer tile and the role determine the containing tile and the offset, and one can split down again). Under the fair law the letter is uniform and the roles are i.i.d. uniform.

*Block events.* Each upward step prepends one symbol, after applying T⁻¹ to the old string in the third role. T⁻¹ keeps the seed, and each new phase is the old phase XOR a function of the earlier symbols (triangularity). Hence the first H symbols of the depth-(l+1)H key of a record, which form the depth-h key of the source cut of that tile, are determined by the roles number lH + 1, …, (l+1)H alone. The fair probability that they lie in Z is q: the depth-H records whose key begins with z ∈ Z are counted by the two extensions of z, each of length Σ_{c∈W_h(z)} c, and there are 2·3^H depth-H records. So the ⌊n/H⌋ block events are independent, each of probability q, and q > 0 because Z ≠ ∅.

*On K.* Let the depth-n key Y of a record be occupied in row r, i.e. carried by a cut of I_{r−n}. Each intermediate tile of the record is the tile of a descendant of that cut, and descendants of cuts are cuts; so the depth-h key at the top of each block is the key of a cut of K and is not in Z. Thus all occupied records avoid all ⌊n/H⌋ block events, and their fair mass Σ_{C(Y)>0} L_n(Y)/(2·3ⁿ) is at most (1 − q)^{⌊n/H⌋}, which is (2). Since Σ_Y H_n(Y)R_n(Y) = 1, 1 − E_{r,n}(b) = Σ_Y H_n min(R_n, b) ≤ b·Σ_{C(Y)>0} H_n(Y) ≤ b(1 − q)^{⌊n/H⌋}. ∎

### A.2 Theorem 3

The root of the hierarchy is the single cut 2 = u₀, I₀ = {2}. For a cut v ∈ I_j and m ≤ r − j write X_m(v) for its phase string of length m. The identity

  X_{m−1}(ψ(v)) = g_{1+b}t,  c(ψ(v)) = 1 + b if c(v) = 2, 2 − b if c(v) = 1,  where ψ(v) = P(v) + 1, X_m(v) = (b, t),  (5)

holds because the cut P(v) starts a run of colour 1 + b and ψ(v) either stays in this run (c(v) = 2) or starts the next one; the phases cross the one letter 1 + b at P(v). So for cuts at a common phase, ψ transports the phase without reference to the seed, and transports the seed bijectively.

*The ascent.* Fix the critical split (r, n, g) and a key class: the cuts i ∈ I_g with key y. At height j ≤ g a current cut i ∈ I_j with known typed key (a, t), t = X_{r−j}(i), is replaced by a cut of I_{j−1}:
1. Query the seed b′ = c(i+1); its phase is g_a t.
2. If b′ = a, then K_{i+1}K_{i+2} is a double (no 111), so i = P(p) with c(p) = 2, and p has key (2; a − 1, t), since 1 + (p mod 2) = a.
3. If b′ ≠ a, a new run starts at i + 1 = P(p). Query c′ = c(i+2), of phase g_{b′}g_a t; then c(p) = 1 + 1{c′ = b′} and p has seed 1 + 1{c′ = b′}, and its first child i + 1 has key O(a, t) = (3 − a, g_a t).

In both cases p ∈ I_{j−1}, provided i is not among the last four cuts of I_j (these are removed first, see below), and i = P(p) or P(p) − 1 according to the branch.

*The tree.* Group the key class by the answers so far. All members of a node have the same current typed key, and distinct members have distinct current cuts (the answers say how to return from the current cut to the source). At each height remove from each node the current cuts in the last four places of I_j (at most four). Then a query at v = i + 1 or i + 2 is at distance at least 3 from the right end of I_j. If v is at distance d′ ≥ 3 from the right end, ψ(v) is at distance at least d′ + ⌊d′/3⌋ − 1 ≥ 3 (no 111), so ψ^{g−j}(v) ∈ I_g. All cuts v queried at a node have the same phase, so by (5) the cuts ψ^{g−j}(v) ∈ I_g have a common phase X_n, and the two answer groups go to opposite seeds; ψ is strictly increasing, so the map is injective. Hence the smaller answer group at each query has at most min_c #{i ∈ I_g : c(i) = c, X_n(i) = t′} ≤ m_g members, where t′ is this common phase.

*Counting.* Follow the larger group at each query from height g down to height 0. Each of the g heights loses at most four removed cuts and at most two discarded minorities of size ≤ m_g, and at height 0 at most one member survives (I₀ has one cut). So C(y) ≤ 1 + g(4 + 2m_g). The lower bound m_g ≤ C_max(r) is immediate. Nothing here needs n(r) ≥ 1. (The rows with n(r) = 0 are r = 0, 1, 2, with C_max = 1, 2, 1.) ∎

### A.3 Theorems 6 and 7

The unchecked input is the cube-freeness of K [Ca]: equal copies of a factor of length l are more than l/2 apart. It is used once, in the proof of (12). Any bound on the exponents of repetitions in K would do there, with a constant larger than 8.

**Step 1 (padded expansions).** Put A(p) = P(p) − 1 and B₊(p) = P(p) + 1 = ψ(p). The padded expansion of a cut interval [p, q) is [A(p), B₊(q)); its word is the alternating expansion of the old word with the last letter of the preceding run and the first letter of the following run attached. These outer runs are singletons, and the two flanks record independently whether the old exterior runs had length 1 or 2 (each flank is a permutation of the old neighbouring letter; the right flank is (5)). Including the padding, a gap at p with X_h(p) determines the word of [A^h(p), B₊^h(p)), and a letter at p with (c(p), X_h(p)) determines [A^h(p), B₊^h(p+1)). Conversely, deleting the outer singleton runs and reading the internal run lengths recovers the whole data, at any occurrence of the word (row boundaries are run boundaries).

Let W_y be the padded depth-n word of the key y. Every occurrence of W_y in V decodes to a cut of key y in I_g; conversely a cut with at least three letters on each side inside I_g gives a complete occurrence (a margin d ≥ 3 becomes ≥ d + ⌊d/3⌋ − 1 ≥ 3). With M_y = M(W_y),

  0 ≤ C(y) − M_y,  Σ_y (C(y) − M_y) ≤ 6.  (6)

Call Z *bispecial* if both left and both right extensions occur among interior occurrences (every Z with d(Z) > 0 is bispecial). Every bispecial interval J has the form

  J = [A^h(p), B₊^h(p+s)),  s ∈ {0, 1},  h = h(V[J]).  (7)

(A double at an end would force the exterior letter, so the extreme runs are singletons; deleting them recovers the complete interior runs, and the two exterior symbols on each side give both lengths of the parent neighbour, so bispeciality survives trimming; the process stops at a single letter or the empty word, by row 0.) Trimming a bispecial Z of height ≥ n exactly n times gives a common interior with a fixed phase X_n (or a gap strictly inside the row), so

  M(Z) ≤ 2C_max(r).  (8)

Height is monotone under containment.

**Step 2 (overlap bounds).** Both grids A^h(·), B₊^h(·) are nested in h, strictly increasing, and

  A^h(p + 6) ≥ B₊^h(p) + 6  (9)

(a gap of six grows to at least eight under P and loses two under the shifts). So at a site x and height h at most six intervals (7) with s = 0 and seven with s = 1 contain x: at most 13 per height and Θ = 13(g + 1) over heights n, …, r (13g suffices, since h ≤ r − 1). An antichain of such intervals containing x has at most 13 members (take one of least height; every other member has an endpoint strictly inside it on the corresponding grid, at most s + 5 per side by (9), and no two share an endpoint); so they split into at most 13 chains. On a chain, a strict enlargement Z ⊂ Z′ fixes an exterior letter, and each marginal minority of the normalised table is at least its absolute determinant, so

  M(Z′) ≤ (1 − d(Z))·M(Z).  (10)

Since d ≤ 1/4, the sum of d along a chain starting at multiplicity m is at most ln m + 1/4. With (8) this proves the converse T*₁ ≤ 13(ln(2C_max) + 1/4), and the intervals with M ≤ B contribute at most R_B at any site.

**Step 3 (information in the flanks).** Fix W = W_y with M occurrences, let P₀ be uniform on them and Q uniform on a nonempty selection of m of them, d₀ = log(M/m) (logarithms in bits). Read the letters to the left of an occurrence outwards as L₁, L₂, … and to the right as R₁, R₂, …, padding with # after the row ends. Either list determines the occurrence, so

  log m = Σ_{u,v≥0} I_Q(L_{u+1}; R_{v+1} | L_{1:u}, R_{1:v}).  (11)

A context E = (L_{1:u}, R_{1:v}) without pads specifies a word Z ⊇ W with an offset; under P₀ it is the uniform law on the M(Z) occurrences of Z. For a law p of two flanks let α, β be the indicators that L, R are real, and J(p) = p(α = β = 1)·I_p(L; R | α = β = 1). With p_E, q_E the conditional flank laws,

  0 ≤ log m − Σ_E Q(E)J(q_E) ≤ 8 + 2d₀.  (12)

*Proof.* For each context, I(L; R) − J = I(L; β) + I(α; R | β) ≤ I(L; β) + I(α; R), since β is a function of R. For the term with α, fix u and sum over v: by the chain rule the total is at most the entropy of α given L_{1:u}, which is nonconstant only when a selected copy is at distance exactly u from the row start. If its context has a selected members, the cost is (a/m)h₂(1/a) ≤ (log a + log e)/m. If this copy is number s from the left among the selected ones, each of the a occurrences of the prefix V[row start, end of the copy) contains s copies of W, and by cube-freeness no start lies in more than two of these occurrences; hence as ≤ 2M. Summing over s, with m⁻¹Σ_{s≤m} log(m/s) ≤ log e, the cost is at most 1 + 2log e + d₀ on each side, and 2(1 + 2 log e) < 8. ∎

For a 2×2 table p without pads, I_p(L; R) ≤ h₂(2|det p|): the mean total variation of the conditional right law from the marginal is 2|det p|, |h₂(a) − h₂(b)| ≤ h₂(|a − b|) for all a, b (subadditivity of h₂), and h₂ is concave. With ρ = p(α = β = 1) = m°/M and the concavity bound ρh₂(y/ρ) ≤ h₂(y), this gives

  J(p_E) ≤ f(d(Z)).  (13)

*Proof of Theorem 6.* Take Q = P₀ (m = M_y, d₀ = 0). Only bispecial Z of height ≥ n containing the copy contribute to (12), at most Θ of them per copy, and by (13) and concavity of f their contribution at a copy is at most Θ·f((T*_B + R_B)/Θ). So log M_y ≤ 8 + Θf((T*_B + R_B)/Θ), and (6) gives (4). For the equivalences: log(1 + m_g) = o(n) ⟺ log C_max = o(n) by (3) and g = O(n); then T*_B ≤ T*₁ ≤ 13(ln 2C_max + 1/4) = o(n); conversely T*_B = o(n) and log B = o(n) give log C_max = o(n) by (4), since Θ = O(n) and f(0) = 0. If T*_B = o(n), a chain with d ≥ η has at most T*_B/η terms; conversely, if every such chain is o(n) for each η > 0, then T_B(x) ≤ 13·o(n)/4 + Θη over the at most 13 chains, for every η. For C_max ≥ 2^{γn}, take B = 2^{ηn} with η small: (4) forces T*_B ≥ c(γ)n, so a linear number of terms at one site exceed a fixed threshold; keeping a longest chain and one interval per height costs factors 13 and 2. ∎

**Step 4 (the selection inequality).** Let T_B[W, i] be the sum in the definition of T_B over intervals containing the whole copy of W at i (so T_B[W, i] ≤ T_B(x) for each site x of that copy). For k ≥ 1 and 0 < ε < 1 choose c_ε > 0 such that |J(q) − J(p)| ≥ ε implies D_KL(q‖p) ≥ c_ε on the nine-cell simplex (continuity of J, compactness, lower semicontinuity of relative entropy). Then

  log M ≤ 8 + (3 + 13k/c_ε)d₀ + 24 log 3·⌈(g+1)/k⌉ + Θε + Θ·f((E_Q T_B[W, i] + R_B)/Θ).  (14)

*Proof.* Divide the heights n, …, r into blocks of k consecutive heights. For a candidate Z (a bispecial interval containing the copy) in the block starting at height a, trim it a times to an interval [p, q), let x be the first site of the copy, and call Z *good* if both lists {A^a(t) : p ≤ t ≤ q, A^a(t) ≤ x} and {B₊^a(t) : p ≤ t ≤ q, B₊^a(t) > x} have at least eight members. Both lists are determined by the word and the offset (undo the padded expansions, mark the cuts, expand back), so goodness is measurable on the context.
- *Separation.* A good interval contains, with both flanks, every candidate of an earlier block at the same occurrence: otherwise that interval would contain eight grid points of its own height on one side, which (7)–(9) forbid.
- *Bad intervals.* In a block, the candidates failing the left test have at most 12 distinct left endpoints at a given occurrence (the endpoint A^a(p) is among the last 12 grid points ≤ x: at most seven from [p, q) and five beyond q, since x < B₊^a(q) < A^a(q+6)); likewise on the right. This bound is pointwise in the copy. For a fixed left offset u, reveal L_{1:u} and increase v; the first candidate failing the left test is a stopping time τ_u for the filtration σ(L_{1:u}, R_{1:v}), v = 0, 1, …. From τ_u on, the remaining terms of (11) at that u sum to at most log 3 (chain rule for one left symbol over {1, 2, #}). With at most 12 such offsets per side, bad intervals cost at most 24 log 3 per block under Q.
- *Good intervals.* After each block disclose all its good intervals with their offsets, words and flank symbols; let 𝓕_b be the cumulative partition and D_b the relative entropy of Q and P₀ on 𝓕_b. By separation, each good context of block b lies in one atom of 𝓕_{b−1}, and its event and flank symbols are 𝓕_b-measurable. Then

  Σ_{E good in b} Q(E)·D_KL(q_E‖p_E) ≤ 13k(D_b − D_{b−1}):  (15)

  inside an old atom, normalise both laws and sum the nonnegative terms s log(s/t) − (s − t)log e over the new atoms; grouping first by the two flank symbols and using S ln(S/T) ≥ S − T dominates Q(E)·D_KL(q_E‖p_E), and each new atom is counted at most 13k times by Step 2. Summing (15) over blocks gives at most 13k·d₀ (as D ≤ d₀ on the full field), so replacing J(q_E) by J(p_E) in the Q-weighted sum costs at most Θε + 13kd₀/c_ε (0 ≤ J ≤ 1).

Combine with (12), (13), concavity, and log M = log m + d₀. ∎

**Step 5 (proof of Theorem 7).** The law changes three times: from sites of row r to source cuts, by the weight L_n(y)/N_r; from all copies of a kept key to its marked copies, at cost d₀ ≤ log(4/p); and from site mass to fair mass, by (16).

*Part (a).* Give each source cut its weight L_n(y)/N_r; the at most six missing padded occurrences of (6) carry at most 6·2ⁿ/N_r < 9(2/3)ⁿ. Let the sites of (a) have share p = 2^{−o(n)}. Mark each surviving copy whose ordinary tile contains one of them; the marked copies carry terminal mass ≥ p/2 eventually. Keep the keys with marked fraction ≥ p/4 among their source copies; they carry mass ≥ p/4. For each kept key take Q uniform on its marked copies: d₀ ≤ log(4/p) = o(n) and T_B[W, i] = o(n) uniformly, so (14) and (6) give C(y) ≤ 2^{o(n)} uniformly on the kept keys. Since

  U_r = (N_r/(2·3ⁿ))·E_site[1/C(Y)] > (1/3)·E_site[1/C(Y)],  (16)

U_r ≥ 2^{−o(n)}, and Corollary 2 gives (Dek).

*Part (b).* Suppose (Dek) fails and no δ > 0 works. Take δ ↓ 0 along arbitrarily late violating rows with δn → ∞, so that on a share exceeding 2^{−δn} of sites there is no chain as described, even around the ordinary source tile. Discard missing pads and take B = 2^{δn}. Among the intervals containing the padded copy, fewer than 26δn + 26 terms can have d ≥ δ (at most 13 chains and at most two intervals of one height in a chain, by Step 2), and the others contribute at most Θδ. So T_B[W, i] = o(n) for the copies whose ordinary tile contains such a site, and the proof of part (a), which uses only T_B[W, i], gives U_r ≥ 2^{−o(n)} on these rows, contradicting Theorem 1 (U_r ≤ (1 − q)^{⌊n/H⌋}, with q > 0 fixed by a missed key). In each table of the chain, |ad − bc| ≥ δM(Z)m°(Z) and every cell is at most m°, so both cells of one opposite pair are at least δM(Z). ∎

---

## References

Published notes (Johnny Paglino, kolakoski-results):
- [DZ] "A zero-one law for opposite-parity repeats, and Dekking's conjecture", results/structure/dekking-zero-one/NOTE.md. Lemma 0.3, Corollary 0.4, Theorem 4.
- [FG] "Four guesses for three phase bits: a zero-or-one-half dichotomy for the Kolakoski sequence", results/density/four-guess-dichotomy/NOTE.md. §0.
- [OM] "If the Kolakoski sequence misses a phase type, every ergodic law or its derivative has a parity marker", results/structure/omission-markers/NOTE.md. Corollary 0.3.
- [SRB] "A self-reader with linearly many opposite seeds: a barrier for the opposite-seed route to Dekking's conjecture", results/structure/self-reader-barrier/NOTE.md. §1.

Literature:
- [Ca] A. Carpi, On repeated factors in C^∞-words, Information Processing Letters 52 (1994), 289–294. (Cube-freeness of smooth words; cited, not checked.)
- [CH] J. Cassaigne, R. Henry, The complexity of smooth words over binary alphabets, arXiv:2603.10733 (preprint).
- [De] F. M. Dekking, What is the long range order in the Kolakoski sequence?, Report 95-100, TU Delft, 1995; in: The Mathematics of Long-Range Aperiodic Order, NATO ASI Ser. C 489, Kluwer, 1997, 115–125.
- [We] W. D. Weakley, On the number of C^∞-words of each length, Journal of Combinatorial Theory, Series A 51 (1989), 55–62.
