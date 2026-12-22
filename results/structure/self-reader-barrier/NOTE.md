# A self-reader with linearly many opposite seeds: a barrier for the opposite-seed route to Dekking's conjecture

**Author:** Johnny Paglino

**Version 3.1 (22 December 2026).** Wording corrected: what a proof must use, the order of the choices in Theorem 1, and the source of Input R in the abstract and status. No proof has changed.

**Version 3.** Input R (§1.2) is now proved in a separate note, [a chain of reductions to opposite-seed counts](../dekking-chain/NOTE.md), Theorem 5; §1.2 points to it. Nothing else has changed since version 2.

**Version 2.** Version 2 adds §6, *A self-reader with a permanent bias* (Theorem 6.1 and Corollary 6.4), refereed separately. The text of version 1 is unchanged apart from this line, the last sentence of the abstract, a status paragraph for version 2, one prior-art item, a pointer at the end of §1.3, the renumbering of the old §6 (Computations) as §7 with one added paragraph, and new references.

**Abstract.** For a cut i of the Kolakoski sequence K = 1,2,2,1,1,2,1,2,2,1,… let X_n(i) be the parities of i, P(i), …, P^{n−1}(i), where P(i) is the sum of the first i letters, and call the next letter c_i the *seed* of i. The *opposite-seed count* m(g,n) of row g is the largest number m such that, for some history t, at least m cuts of the row with X_n = t have seed 1 and at least m have seed 2. A reduction proved in our note on reductions to opposite-seed counts ([dekking-chain](../dekking-chain/NOTE.md), Theorem 5; an input here) says that Dekking's conjecture — every smooth word is a factor of K — follows if m(g,n) is subexponential in n at the critical depth n on some sequence of rows. We show that this bound cannot be proved from the structural properties that K shares with nearby self-reading words alone. We construct words W over {1, 2, 1+2^s} that read themselves literally (the lengths of the runs of W are the letters of W), alternate the parity of their run values as K does, agree with K on any prescribed prefix, have K's binary crossing rule through any prescribed finite depth at every cut, use the third value on a set of arbitrarily small upper Banach density, have aperiodic rays, and can in addition be taken to have polynomial factor complexity, to omit a block of phases, or both. In all of them m(g,n) ≥ c·N_g at every depth n simultaneously, where N_g is the row length, and at the critical depth the histories carrying both seeds span the whole affine space. The construction uses exactly one freedom that K lacks: an odd run value may be 1+2^s instead of 1. So a proof of the subexponential bound must use a property that fails for these words; the only clause of K's rule they break is that every odd run value is 1. For K itself we add two small facts: first returns to a phase at depth n ≥ 2 never repeat a block (their names form a square-free word), and the largest phase fibre q of an interval of N cuts satisfies q ≤ 3 + 4m·B(⌈4N/(q−1)⌉) with B(L) = 2 + 2⌈log_{4/3} L⌉, so on K the largest fibre and the opposite-seed count are equivalent up to a logarithm. *(Added in version 2.)* For s ≥ 12 and 0 < |η| ≤ 10⁻⁴ we also construct a word over {1, 2, 1+2^s} that equals its own run-length sequence, starts with any prescribed prefix of K, has K's crossing rule through depth 2s + 1 at every cut and at most |J|/2^{s−1} + 1 letters 1+2^s in any interval J, and in which every interval J has (#2 − #odd letters) = η|J| + O(1). So a proof of a tile-variance condition for Keane's density question that uses only these properties must use that every odd run value of K equals 1 (§6).

**Status.** Theorems 1 and 2 and the results of §5 are proved here. The proofs were refereed blind by an independent referee, who found no wrong step and no gap and asked for presentation repairs; all are applied. The algebra of §2 comes from an earlier, unpublished construction by the same method, which a second blind referee checked, including by exhaustive computation at small parameters. The reduction to Dekking's conjecture in §1.2 is Theorem 5 of [dekking-chain](../dekking-chain/NOTE.md) and is used as an input; nothing proved here depends on it. Text added for readability that the referee did not see is marked. `check.sh` reruns finite sanity checks; no proof step depends on a computation.

**Status of version 2 (§6).** Theorem 6.1 and Corollary 6.4 come from one write-up, refereed blind once by an independent referee, who found both proved, with one correction (the constant depends on the prefix as well as on s) and a narrower reading of what the construction rules out than the write-up gave; both are applied, and §6.4 follows the referee's reading. Details written out here that the referee did not see are marked "not in the refereed version".

**Disclosure.** This result was discovered with AI research tools, directed by the author. The proof was checked by an independent blind AI referee and all computations were rerun.

**Prior art.**
- *Dekking's conjecture.* That K contains every smooth (C^∞) word is part of Dekking's conjectures [De]; it is equivalent to closure of K's language under complementation [De]. Cassaigne and Henry show that if it holds then K is recurrent but not linearly recurrent and not morphic, with complexity close to n^{2.71} [CH, Theorem 1.40]. It is open.
- *Self-reading words over other alphabets.* Kolakoski sequences over other two-letter alphabets are surveyed by Sing [Si]; when both letters have the same parity they are substitutive [Si], [BS]. Self-reading sequences whose letters are chosen by an auxiliary sequence were studied by Boisson, Jamet and Marcovici [BJM] (random choices). Our earlier note [SRC] is a literal three-letter self-reader over {5, 10, 15} used as a control for parity locks. We found no self-reader with a sparse third value used to separate properties of K, and no lower bound of any kind on opposite-seed counts.
- *Barriers.* Our earlier [barrier theorem](../barrier-theorem/NOTE.md) concerns Keane's density question and words that read themselves correctly off a density-zero set; it is a different statement (approximate self-reading, balance) with a different construction. The present words read themselves exactly.
- *Squares and returns.* The squares in smooth words over {1,2} have half-lengths 1, 2, 3, 9 and 27 only (Lepistö [Le] and Carpi [Ca], as reported by Sing [Si, p. 10] and Brent [Br]); we have not read [Le] or [Ca] and use the list as an input. Lemma 5.1 follows from it in two lines. Its version with full columns instead of n bits is Theorem 1 of our note on [marked repetitions](../marked-repetitions/NOTE.md). Right-special and bispecial smooth words are studied by Weakley [We] and Cassaigne–Henry [CH]; we found no bound on phase fibres of K in terms of opposite seeds, and Theorem 5.3 appears to be new.
- *Biased self-readers (version 2).* Self-reading words with letter frequencies different from 1/2 are classical: the Kolakoski-(3,1) sequence is one [BS], and over {1, 3} every smooth sequence has letter frequencies that depend on its sequence of types and take many values other than 1/2 [JMPR]. So a self-reader with a bias is not new in itself; what §6 adds is the mixed alphabet {1, 2, 1+2^s} with K's crossing rule to depth 2s + 1 at every cut, a prescribed bias η, and bounded discrepancy on every interval. The closest method we know is the greedy left-to-right construction of Boisson, Jamet and Marcovici [BJM, Theorem 5 of the arXiv version], which chooses letters using block lengths already known and so moves a density; their sequence is directed by another sequence rather than self-reading, and no bias is prescribed. Earlier unpublished constructions by the same author already gave literal self-readers over {1, 2, 1+2^s} with a sparse third value; the prescribed permanent bias on every interval is what is new. We could not read Păun–Salomaa [PS] or Istrate [Is], both titled "Self-reading sequences"; they are the main remaining risk for the novelty of §6. No MathSciNet or zbMATH search was made.
- *Searches.* arXiv API (all fields "kolakoski", newest 60, titles read); web searches for generalized and three-letter Kolakoski sequences, self-reading sequences directed by a sequence, Dekking's conjecture and barriers, and return words of the Kolakoski sequence; our reading notes on the sources listed in the references.

---

## 1. Setting and statements

### 1.1 Cuts, rays and the opposite-seed count

All words here are one-sided words W = W₁W₂W₃… over positive integers. A *cut* i ≥ 0 is the place after the first i letters, and c_i = W_{i+1} is the letter just right of it, the *seed* of i. Put P(i) = c₀ + … + c_{i−1}. A word *reads itself literally* if its maximal runs, in order, have lengths c₀, c₁, c₂, …; run i then occupies the cuts J_i = [P(i), P(i+1)), and we write a_i for its value (the letter repeated in it). K is the word over {1, 2} starting with 1 that reads itself literally; its run values are a_i = 1 + (i mod 2).

For a word that reads itself literally with P(1) = 1 and P(2) = 3 (as for K), define

- the *ray* X(i) = (x_j(i))_{j≥0} with x_j(i) = P^j(i) mod 2, and the *history* X_n(i) = (x_j(i))_{j<n};
- the *rows* I_g = [P^g(2), P^{g+1}(2)), with lengths N_g = |I_g|; P maps the cuts of I_g onto the run starts in I_{g+1};
- the *opposite-seed count* at row g and depth n,

  m(g,n) = max_{t ∈ F₂ⁿ} min_{a ∈ {1,2}} #{ i ∈ I_g : X_n(i) = t, c_i = a };

- the *critical depth* of a terminal row r: n(r) = min{ h : 2·3^h ≥ N_r }, with source row g = r − n(r) and m_g = m(g, n(r)).

The ray X(i) is the parity column of i in the sense of [marked repetitions](../marked-repetitions/NOTE.md) and Della Corte [DC]. Only the seeds 1 and 2 are counted in m(g,n), also for words that use a third value.

### 1.2 Why the opposite-seed count matters (input, not proved here)

Let C_max(r) be the largest number of cuts i ∈ I_g, g = r − n(r), sharing the same *typed key* (c_i, X_{n(r)}(i)). Trivially m_g ≤ C_max(r).

**Input R** (proved in our note on [reductions to opposite-seed counts](../dekking-chain/NOTE.md), Theorem 5; not proved here). For K:
1. C_max(r) ≤ 1 + g(4 + 2m_g);
2. if C_max(r) = e^{o(n(r))} along some increasing sequence of rows r, then K contains every smooth word.

Hence *Dekking's conjecture follows if log(1 + m_g) = o(n(r)) along some sequence of rows.* *(Reference updated in version 3.)* Input R is used only to explain the interest of m_g. Nothing below depends on it.

Theorem 2 shows what any proof of a subexponential bound has to use.

### 1.3 Results

Fix an integer s ≥ 3 and put

  Q = 2^s + 1,  H = 2s + 2.

A *self-reader over {1, 2, Q}* is a word over {1, 2, Q} that reads itself literally, with

  a_i = 2 for odd i,  a_i ∈ {1, Q} for even i.  (1.1)

The values of consecutive runs have opposite parity, as on K. Let r(1) = r(Q) = 1, r(2) = 2 (the coding of Q as 1), and let g_c be K's binary crossing maps (§2.2).

**Theorem 1 (one deep bit, programmed).** Let s be large enough and ε > 0. There is D > H such that, for any rule assigning a bit G(k) to every late cut k that is computable once the rows containing k and k + 1 are written, there is a self-reader over {1, 2, Q} with a prescribed K prefix and one constant δ ∈ F₂ such that, on all sufficiently late cuts,

  x_D(k) = G(k) + δ,  (1.2)

and for every sufficiently late *birth* k (a cut k ≥ 2 that is not a run start; §3.1)

  c_{P^{D+1}(k)} = 1 + x_D(k) ∈ {1, 2}  as an integer.  (1.3)

At every cut, crossing the letter c acts on the first H − 1 bits of the ray as g_{r(c)}, exactly as for K, and the exceptional run indices (a_i = Q) and the exceptional letters (c_i = Q) have upper Banach density less than ε.

**Theorem 2 (linearly many opposite seeds).** Given a prefix of K, a depth n₀ and ε > 0, there are self-readers W over {1, 2, Q} (with 2s + 1 ≥ n₀) such that:
1. W reads itself literally, has the prescribed K prefix, and at every cut crossing c acts on the first n₀ bits of the ray as K's binary map g_{r(c)};
2. the run indices and the letters with value Q both have upper Banach density < ε;
3. every ray X(i), i ≥ 2, is aperiodic: it is not eventually periodic;
4. there is c > 0 such that, for all sufficiently late g, at least cN_g cuts of seed 1 and at least cN_g cuts of seed 2 in I_g have *the same infinite ray* (which may depend on g); in particular m(g,n) ≥ cN_g for every n simultaneously;
5. at the critical depth of every sufficiently late terminal row, the histories carrying both seeds have affine span F₂ⁿ; so no nonzero affine relation holds on the histories of either seed population;

and, in addition, W can be chosen with either of the following:
- **(all histories)** at every depth n, each late row has at least min(2ⁿ, ⌊cN_g⌋) histories carrying both seeds;
- **(omission)** a fixed block 1^a0 occurs in no ray, yet at the critical depth at least 2^⌈n/2⌉ histories carry both seeds;

and, in either case, optionally also
- **(polynomial complexity)** the number of factors of length l of W is bounded by a polynomial in l, and N_{g+1} = (43/25)N_g + O(1).

Since N_g grows exponentially in the critical depth n (§4.3), m_g ≥ cN_g is exponential in n.

**What the barrier says.** W shares with K literal self-reading, the parity alternation of run values, any prescribed prefix and K's crossing rule to any prescribed finite depth; its exceptions are arbitrarily sparse; its rays are aperiodic; it can have polynomial factor complexity, as K has [De], [CH]; it can miss a phase block (a failure of Dekking's conjecture would make K miss a typed phase key, see [omission markers](../omission-markers/NOTE.md)); and its occupied histories have full affine rank. Yet m_g is linear in N_g. So an argument that derives m_g = e^{o(n)} only from properties of this list proves a false statement for W. A proof must use something that is false for W. The only clause of K's defining rule that W breaks is that every odd run value equals 1; in W it may be Q = 1 + 2^s. Section 4.7 says where this enters.

**For K itself** (§5): first returns to a phase at depth n ≥ 2 have square-free name sequences (Lemma 5.1), and the largest phase fibre is at most 3 + 4m·B(L) (Theorem 5.3).

*(Added in version 2.)* §6 gives a simpler self-reader over {1, 2, Q}, aimed at Keane's density question instead of Dekking's conjecture: it has a prescribed permanent bias on every interval (Theorem 6.1), so it defeats a tile-variance condition for Keane's conjecture (Corollary 6.4).

## 2. Self-readers over {1, 2, Q} and the crossing algebra

### 2.1 Literal self-reading

Write a self-reader run by run. Start with sufficiently many whole rows of K, so P(1) = 1 and P(2) = 3. When the letters of the row I_g are known, so are the lengths c_l (l ∈ I_g) of the runs J_l and their positions in I_{g+1}. Choosing the values a_l by (1.1) writes the row I_{g+1}. Values of consecutive runs have opposite parity, also across row ends, so runs never merge and the word reads itself literally, whatever the choices. On cuts ≥ 2, P moves strictly to the right, and P fixes 0 and 1.

### 2.2 Crossing maps

For a letter c ≥ 1 define maps on infinite (or finite) bit sequences by

  g_c(p, y) = (1 − p, g_{1+p}^c y),  (2.1)

where p is the first bit and y the rest; on finite sequences this is a recursion on the length. On K, crossing the letter c_i from cut i to cut i + 1 maps X(i) to X(i+1) = g_{c_i}X(i): the first bit flips, and the run i, of value 1 + x₀(i), puts c_i copies of that value between P(i) and P(i+1). The maps g_1, g_2 are compatible with truncation (bit k of the image depends only on bits 0, …, k, and on bit k by addition), and so is every word in them. For a word V = v₁v₂… we let g_V cross the letters in order.

On H bits define B_t(x) as the change of bit 2t under g_1^{2^t}, and for t ≥ 1

  A_t(x) = (1 + x₀)·B_t(σx),

where σ deletes the first bit (so A_t(x) = B_t(σx) when x₀ = 0 and A_t(x) = 0 when x₀ = 1).

**Lemma 2.1.**
- (i) g_1^{2^t} and g_2^{2^t} fix the first 2t bits; g_2^{2^t} also fixes bit 2t.
- (ii) B₁ = 1, and for t ≥ 1, B_{t+1}(x) = B_t(x)·(x_{2t−1} + F_t(x₀, …, x_{2t−2})) for some function F_t. So B_t depends only on bits 0, …, 2t − 3 for t ≥ 2, and A_t only on bits 0, …, 2t − 2. Moreover B_t(g₁x) = B_t(x).
- (iii) For t ≥ 2, Σ_{q=0}^{2^t−1} A_t(g_1^q x) = B_{t−1}(x) in F₂.  (2.2)

*Proof.* A crossing word V acts on the first two bits by translation: bit 0 changes by |V| and bit 1 by ΣV (the sum of the letters), mod 2. Crossing V from a sequence with first bit p acts on the rest by the *section* E_{1+p}(V), the alternating expansion of V that starts with the letter 1 + p (letters 1+p, 2−p, 1+p, … repeated v₁, v₂, … times); so every section of a crossing word is a crossing word.

*The square formula.* For any word V, crossing V twice changes bit 2 by (|V| mod 2)(ΣV mod 2). Indeed, if |V| is even the two passes start with the same first bit, the two sections are equal, and bit 2 (bit 1 of the rest) changes by twice their sum. If |V| is odd the sections are E and its complement, whose total sum 3|E| = 3ΣV has the parity of ΣV.

(i) If a word V fixes the first 2t bits of every sequence, then at each vertex u of depth 2t its section S_u(V) is a crossing word and V² has section S_u(V)², which fixes two more bits because S_u(V) acts on two bits by a translation. Induction from t = 0 gives the first claim. Apply the square formula at depth 2t to V = g_a^{2^t} with section S: the change of bit 2t + 2 under g_a^{2^{t+1}} is (|S| mod 2)(ΣS mod 2), and |S| mod 2 is the change of bit 2t under g_a^{2^t}. For a = 2 this change is 0 at t = 1 (|2| = 1, Σ2 = 0), hence 0 for all t: g_2^{2^t} fixes bit 2t.

(ii) For a = 1 the same computation gives B₁ = |1|·Σ1 = 1 and B_{t+1} = B_t·(ΣS mod 2). The section S at depth 2t is the expansion of the section S′ at depth 2t − 1 with first letter 1 + x_{2t−1}; S′ depends only on x₀, …, x_{2t−2}. Changing x_{2t−1} complements S and changes ΣS by |S| = B_t (mod 2). So ΣS = x_{2t−1} + F_t(x₀, …, x_{2t−2}) whenever B_t = 1, which is (ii). For invariance, g₁ commutes with g_1^{2^t}, which fixes bits below 2t; comparing bit 2t of g_1^{2^t}(g₁x) and of g₁(g_1^{2^t}x) gives B_t(g₁x) = B_t(x), because bit 2t of a compatible map is x_{2t} plus a function of the lower bits.

(iii) For t = 1 the analogous sum is (1 + x₀) + x₀ = 1. For t ≥ 2 split the sum into the pairs q, q + 2^{t−1}. Then g_1^{q+2^{t−1}}x = g_1^{2^{t−1}}(g_1^q x) agrees with g_1^q x below bit 2t − 2 and differs at bit 2t − 2 by B_{t−1}(g_1^q x) = B_{t−1}(x). By (ii), A_t(y) = A_{t−1}(y)·(y_{2t−2} + (a function of y₀, …, y_{2t−3})), so each pair contributes A_{t−1}(g_1^q x)·B_{t−1}(x). The sum over q < 2^{t−1} is B_{t−1}(x)·B_{t−2}(x) by induction (or B₁·1 when t = 2), and B_{t−1}B_{t−2} = B_{t−1} by (ii). ∎

> Not in the refereed version: the proof of Lemma 2.1 is written out here in more detail than in the refereed source, which gives the same steps in a few lines; the referee of that source checked (i)–(iii) and Lemma 2.3 by exhaustive computation for t ≤ 4 and s ≤ 4. `check.sh` repeats these checks.

### 2.3 Shallow agreement

**Lemma 2.2.** In every self-reader over {1, 2, Q}, crossing the letter c at any cut acts on the first H bits of the ray as g_c (with c = Q allowed in (2.1)), and on the first H − 1 bits as g_{r(c)}. On H bits, g_Q and g_1 differ only at bit H − 1, by A_s.

*Proof.* By (i), g_1^{2^s} and g_2^{2^s} fix 2s bits, so g_Q(p, y) = (1 − p, g_{1+p}^{2^s}g_{1+p}y) agrees with g_1 on 1 + 2s = H − 1 bits. Now induct on the number h ≤ H of bits. Crossing c at the cut i flips bit 0 and crosses the c cuts of the run J_i, each carrying the letter a_i, on the rest; by induction each acts on h − 1 ≤ H − 1 bits as g_{a_i}, which equals g_{1+x₀(i)} there (if a_i = Q then i is even and g_Q = g_1 on H − 1 bits). This is (2.1). On H bits, g_Q and g_1 differ by g_{1+p}^{2^s} on the rest: for p = 0 it changes bit 2s of g₁y by B_s(g₁y) = B_s(y) = A_s(0, y), and for p = 1 it changes nothing by (i). ∎

**Left-to-right computability.** Since X(0) is the zero sequence, Lemma 2.2 gives

  X_H(i) = g_{c_{i−1}} ⋯ g_{c₀}(0^H),  (2.3)

so X_H(i) is determined by the letters strictly left of i, and X_{H−1}(i) only by their codes r(c). No future row is read. This is the fact behind every "already known" below. In particular X_{H−1} at the cuts of a row being written does not depend on the choices 1 or Q made in that row.

### 2.4 Where a change by 2^s first acts

Let Δ_j(i) = x_j(i+1) + x_j(i) in F₂. For an even cut i define

  C_s(i) = Σ_{j∈J_i} A_s(X(j)) = Σ_{q<c_i} A_s(g_1^q σX(i)).  (2.4)

The two expressions agree because the cuts of J_i are P(i) + q and the letters crossed inside J_i act on the relevant bits as g_1 (Lemma 2.2; A_s uses bits 0, …, 2s − 2 only). C_s(i) is computable from X_{2s−1}(i) and c_i, before a_i is chosen.

**Lemma 2.3.**
- (a) For even i, changing a_i between 1 and Q changes Δ_H(i) by exactly C_s(i), and changes no other Δ_H(i′) of the same row and no bit of X_{H−1} at any cut.
- (b) Let j be an even cut in a run J_l of odd value (so l is even and c_j = a_l ∈ {1, Q}), with A_{s−1}(X(j)) = 1. Then the two choices a_l = 1 and a_l = Q give values of C_s(j) that differ by 1:

  Σ_{q=1}^{2^s} A_s(g_1^q σX(j)) = B_{s−1}(σX(j)) = 1.  (2.5)

*Proof.* (a) Δ_H(i) = x_{H−1}(P(i+1)) + x_{H−1}(P(i)) = Σ_{j∈J_i} Δ_{H−1}(j), and each Δ_{H−1}(j) is the change of bit H − 1 when crossing c_j = a_i, which depends only on X_{H−1}(j) and c_j. By Lemma 2.2 the prefixes X_{H−1}(j) are the same for both choices, and the change at bit H − 1 differs by A_s(X(j)); summing over J_i gives C_s(i). Every other Δ_H(i′) depends only on letters outside J_i and on X_{H−1}, which does not change.
(b) The first equality is (2.2) at t = s applied to g₁σX(j), with B_{s−1}(g₁y) = B_{s−1}(y); the second is A_{s−1}(X(j)) = B_{s−1}(σX(j)) for even j. ∎

So a choice made at an *(s−1)-candidate* creates a cut j with C_s(j) = 1 one row later (Lemma 2.3(b)), and the value chosen at such a j one more row later toggles exactly one bit Δ_H(j) (Lemma 2.3(a)).

## 3. Proof of Theorem 1

### 3.1 Births and ages

Put S_v = P^v(ℕ₀). A *birth* is a cut k ≥ 2 outside S₁, that is, a cut strictly inside a run (a non-first child); 2 is a birth since P(1) = 1, P(2) = 3. Every cut i ≥ 2 is uniquely i = P^j(k) with k a birth and j ≥ 0, by strict monotonicity of P on cuts ≥ 2; j is the *age* of i. If i = P^j(k) then i ∈ S_j and i ∉ S_{j+1} (otherwise injectivity would put k in S₁), so "age exactly j" means membership in S_j ∖ S_{j+1}. Membership of a cut in S_v is known before its row is written, since all its preimages under P lie to its left.

### 3.2 Candidates and witnesses

Fix u (chosen in §3.3). In the row being written (the *output*):
- a *t-candidate* (1 ≤ t ≤ s − 1) is a cut j in a run of odd value with A_t(X(j)) = 1 (so j is even); it is *high* if its run has value Q;
- a *witness* is an even cut j ∉ S_u with C_s(j) = 1.

All candidate tests use X_{H−1}, so they do not depend on the choices being made in the output (§2.3).

**Lemma 3.1 (supply).**
- (a) Every window of W₁ = Q(2Q + 8) consecutive output cuts contains a 1-candidate.
- (b) Let 2 ≤ t ≤ s − 1. If every window of R_{t−1} consecutive input cuts contains a high (t−1)-candidate, then every window of W_t = Q(R_{t−1} + 3) consecutive output cuts contains a t-candidate.

*Proof.* (a) A 1-candidate is an even cut in an odd-valued run. A run J_l with l even and no even cut has c_l = 1 and P(l) odd. If this happens at l and at l + 2, then c_l + c_{l+1} = P(l+2) − P(l) is even, so c_{l+1} is odd. More than Q consecutive failures among even l would give more than Q consecutive odd letters in the input row. That is impossible: odd letters come from odd-valued runs, which alternate with runs of 2 and have length at most Q. A window of W₁ cuts contains more than 2Q + 4 complete runs.
(b) Let i be a high (t−1)-candidate of the input: i is even, c_i = Q and A_{t−1}(X(i)) = 1. Its output run J_i has odd value and length Q ≥ 2^t, and its first 2^t cuts carry the rays g_1^q σX(i), q < 2^t. By (2.2) the number of them with A_t = 1 is odd, since B_{t−1}(σX(i)) = A_{t−1}(X(i)) = 1. So J_i contains a t-candidate, and a window of W_t output cuts contains R_{t−1} complete consecutive output runs. ∎

### 3.3 Scales, the forcing rule and growth

Put β = 1 + 1/(Q+1). Since a run of 1s has length at most Q, any interval of l ≥ Q consecutive cuts is mapped by P onto an interval of length at least l + ⌊l/(Q+1)⌋ ≥ Q + β(l − Q). Iterating between the first and last elements of S_v in an interval of length l bounds their number:

  #(S_v ∩ interval of length l) ≤ Q + 1 + β^{−v}l.  (3.1)

Choose chunk sizes ℓ₁ < ℓ₂ < ⋯ < ℓ_{s−1} =: ℓ* in the order W₁, ℓ₁, R₁ = 4ℓ₁, W₂, ℓ₂, R₂, …, each much larger than the previous and so large that the middle half of an ℓ_t-chunk contains Q + 20 windows of length W_t, pairwise separated by gaps longer than Q, with at least Q cuts to spare at both ends. Choose u so large that β^{−(u−1)}ℓ* ≤ 1. Then choose d ≫ u (below) and put

  D = d + H.

The **forcing rule** at all sufficiently late writing steps is:

  at even i ∈ S_u put a_i = Q, EXCEPT at age exactly D, where a_i = 1 + (i mod 2) = 1.  (3.2)

**Lemma 3.2 (growth).** Every sufficiently late (u+3)-tile [P^{u+3}(l), P^{u+3}(l+1)) has length at least 2, and every late v-tile has length at least 2^{⌊v/(u+3)⌋}. The bound does not depend on which single age D > u is excepted.

*Proof.* P^u(l) and P^{u+1}(l) lie in S_u and their ages differ by one, so at most one of them has age D. The other has value ≥ 2 (forced Q if even, 2 if odd), so c_{P^{u+1}(l)} ≥ 2 or c_{P^{u+2}(l)} ≥ 2, since the first letter of run i sits at P(i). Tiles never shrink, so the (u+3)-tile has at least 2 cuts. A v-tile is a union of (u+3)-tiles of the descendants, which gives the second claim. ∎

Choose d so that every late d-tile has length at least L₀ ≥ 20ℓ*. Every age-D cut lies in S_D ⊂ S_{u−1} because D > u; this is why every grid, every reservation and every growth opportunity below avoids the age-D runs, and why the exception in (3.2) is never overwritten.

### 3.4 Pieces, grids and reservations

In the final regime the input row is I_{g+d}, cut into the *input d-tiles* T_k = [P^d(k), P^d(k+1)), k ∈ I_g (the successor k + 1 of the last cut of I_g is the first cut of I_{g+1}). The *piece* of T_k is its full image in the output row.

**Reservation.** In each input d-tile reserve the leftmost witness in its middle third, a run whose value is left free until the end. (A witness exists there: the middle third has length ≥ L₀/3 > R_{s−1}, and the top grid below, applied one row earlier, gives a witness in every R_{s−1}-window.)

**Grids.** On each piece and for each t ≤ s − 1, lay out the full ℓ_t-chunks from the left end of the piece, dropping the last incomplete chunk. In each chunk work in the middle half, using only runs lying wholly inside the chunk:
- *Top grid, t = s − 1, first.* Choose an (s−1)-candidate j whose run J_l avoids the reserved run and every run with index in S_{u−1}. Set a_l so that C_s(j) = 1 (Lemma 2.3(b)). Then j is a witness for the next row: j is even, and j ∉ S_u, because a cut of S_u is the start of a run with index in S_{u−1}.
- *Lower grids, t < s − 1.* Choose a t-candidate whose run avoids the reserved run, the runs with index in S_{u−1} and the runs assigned by the top grid, and set its value to Q (a high candidate). Two lower grids may choose the same run; they agree.
- *All other runs* get their ordinary value 1 or 2, subject to the forcing rule (3.2) (in the version of §4.5, the rule there decides some of them). The reserved run is decided last, by (3.3).

Use the leftmost admissible choice throughout. The choices are compatible: a run avoiding S_{u−1} is not in S_u, so it is not forced, and it is not of age D.

*Capacity.* The runs meeting a chunk have consecutive indices and there are at most ℓ* of them, so by (3.1) at most Q + 2 of them have index in S_{u−1} (Q + 3 if partial runs at both ends are counted). At most one reserved run meets a chunk (reservations are in middle thirds of long tiles), and when marking a lower grid at most two top-grid runs are relevant (one from each top chunk it meets). So at most Q + 6 runs are forbidden. Each blocks at most one of the Q + 20 separated windows, and each free window contains a candidate (Lemma 3.1), so the choices exist.

*Persistence across pieces.* Every piece is long, so any R_t-window meeting a piece boundary has at least 2ℓ_t cuts on one side inside one piece, which contain a complete chunk even after the partial ends are dropped. So the hypotheses of Lemma 3.1 persist from row to row, and reservations exist forever.

*Initialization.* For finitely many rows after the K prefix, use the whole row as one piece without reservations, and skip a marking when no candidate is available. The 1-candidates exist from the start (Lemma 3.1(a)); once rows are long, the grid at t = 1 supplies high 1-candidates, the next row has 2-candidates, and so on, so after finitely many rows all markings succeed. Rows grow without bound, and the forcing rule starts early enough that all later d-tiles are long. Then switch to the final regime.

### 3.5 The reservation equation

For each input d-tile T_k, after all other values in its piece are fixed, choose the reserved value so that

  Σ_{i∈T_k} Δ_H(i) = G(k+1) + G(k).  (3.3)

This is possible and affects no other equation: the reserved run is a witness (even, outside S_u, C_s = 1), it was avoided by every grid, and by Lemma 2.3(a) its choice toggles its own Δ_H and nothing else. The left side is known when the row is written: each Δ_H(i) is a sum of top-bit increments of output letters, which depend only on the output letters and on prefixes computed from the left (§2.3). The right side was known long before: k and k + 1 lie in rows written d rows earlier, including at a row end, where k + 1 is the first cut of the next row.

The left side of (3.3) telescopes to x_H(P^d(k+1)) + x_H(P^d(k)) = x_D(k+1) + x_D(k). So x_D(k) + G(k) is the same for consecutive late cuts, and since every late cut is the base of a d-tile, it is a single constant δ on the whole tail. This proves (1.2).

For a late birth k, the cut j = P^D(k) has age exactly D, so by (3.2) its run has the ordinary value, and

  c_{P^{D+1}(k)} = c_{P(j)} = a_j = 1 + (j mod 2) = 1 + x_D(k),

which proves (1.3).

**Remark 3.3 (where the integer value enters).** The identity c_{P(j)} = 1 + x₀(j) holds at every cut j of K: it is K's own rule a_j = 1 + (j mod 2). The only new content of (1.3) is that the run of j is not a Q. What the construction exploits is that x₀(j), the parity of the parent j, is *not a coordinate of the child's ray*: the ray of P(j) starts with x₁(j). The word W uses its third value elsewhere (in (3.3)) to set x_D(k) freely, which decouples the parent parity, and hence the child's seed, from the child's ray. In K the constraint a_j = 1 + (j mod 2) with a_j ∈ {1, 2} at every j is exactly what blocks this.

### 3.6 Sparseness

For every η > 0 the scales can be chosen so that, on any M consecutive input indices, the *compulsory* high values (forcing, grid marks, reservations) number at most ηM + C₀, with C₀ independent of d. Indeed: forcing contributes at most Q + 1 + β^{−u}M by (3.1); grid marks at most QMΣ_t 1/ℓ_t + O_s(1), since the output has length at most QM and the full chunks of one grid are disjoint; reservations at most M/L₀ + 2. Increase the chunk sizes, then u and d. The run indices with value Q therefore have upper Banach density at most η; multiplying by Q bounds the density of the letters Q, since an interval of l cuts meets at most l consecutive runs. Finite initial segments do not affect upper Banach density. This completes the proof of Theorem 1. ∎

## 4. Proof of Theorem 2

### 4.1 The prescription

In each row number its births from zero in physical order and write the rank of a birth as

  ρ = 8b + 2l + v,  0 ≤ l ≤ 3, v ∈ {0, 1}.

Let d_j(b) be bit j of b (least significant first; zero beyond the binary expansion). For this birth k, born in row p, prescribe G(k) = v and, along its first-child thread,

  G(P^{j+1}(k)) = e_{p+j+1} + w_l(b, j),  j ≥ 0,  (4.1)

with the four *channels*

| l | w_l(b, j) |
|---|---|
| 0 | 0 |
| 1 | d_j(b) (all-histories version); 0 (omission version) |
| 2 | d_{j/2}(b) for even j, 0 for odd j |
| 3 | d_{(j−1)/2}(b) for odd j, 0 for even j |

and the fixed *mask* e: e_{2t} = e_{2t+1} = f_t, where f_{2l} = z_l, f_{2l+1} = 1 − z_l, and z_l = 1 exactly when l is a positive power of two. Sampling e at multiples of four recovers z, which has infinitely many ones with unbounded gaps, so e is not eventually periodic; and no value occurs three times in a row in f.

Assignment (4.1) is unambiguous because every late cut is P^j(k) for a unique birth k (§3.1), and every required G is computable from rows already written.

### 4.2 Two seeds, one ray

Let k be a birth in row p, put g = p + D + 1 and i = P^{D+1}(k) ∈ I_g. Then (1.3) and (1.2) at the cuts P^{j+1}(k) give exactly

  c_i = 1 + (v + δ mod 2),  x_j(i) = x_D(P^{j+1}(k)) = δ + e_{p+j+1} + w_l(b, j)  (j ≥ 0).  (4.2)

The two choices v = 0, 1 leave the whole ray unchanged and give the two seeds 1 and 2.

**Counting births.** If ν_p is the number of births in I_p, then ν_p = N_p − N_{p−1}, since each cut of I_{p−1} has exactly one first child in I_p. Every Q + 1 consecutive letters contain a value ≥ 2, so ν_p ≥ ⌊N_{p−1}/(Q+1)⌋; and rows grow by a factor at most Q, so N_g ≤ Q^{D+2}N_{p−1}. Hence

  κ = ⌊ν_p/8⌋ ≥ cN_g

for a fixed c > 0 on all late rows, uniformly in the prescription, and all eight pairs (l, v) occur for every b < κ.

- *Channel 0* gives at least κ cuts of each seed in I_g with the same infinite ray δ + e_{p+1+j}. So m(g,n) ≥ κ ≥ cN_g for every n at once. This is item 4.
- *Channel 1* (all-histories version) gives histories δ + e_{p+1…p+n} + (d_0(b), …, d_{n−1}(b)), b < κ, each with both seeds: min(2ⁿ, κ) distinct histories at every depth n. In particular every history through ⌊log₂ κ⌋ bits carries both seeds.
- *Channels 2 and 3.* If 2^⌈n/2⌉ ≤ κ, they realize, each with both seeds, the translates τ + U_even and τ + U_odd of the coordinate subspaces of even and odd positions, with the same τ = δ + e_{p+1…p+n}. Their union has affine span τ + U_even + U_odd = F₂ⁿ.

### 4.3 The critical depth

Use the following baseline bound (proved in §4.5 for the adjusted version; for the version without adjustment, take the compulsory density η with Q(Q−1)η < 1/1000 and run the same induction): with λ = 43/25 there is C with

  Σ_{l∈I} c_l ≤ λ|I| + C  for every interval I inside a late row.  (4.3)

Then N_{g+n} ≤ C′λⁿN_g, and minimality of the critical depth gives 2·3^{n−1} < N_r ≤ C′λⁿN_g, that is

  n·log₂(3/λ) ≤ log₂ N_g + O(1),  log₂(3/λ) ≈ 0.80 > 1/2.  (4.4)

So 2^⌈n/2⌉ ≤ κ at every sufficiently late critical split, and channels 2 and 3 give item 5 (also in the omission version). Also N_g ≥ c′(3/λ)ⁿ, so m_g ≥ cN_g is exponential in n. If instead the depth is set to ⌈log₂ N_g⌉, the same conclusions hold.

### 4.4 Aperiodicity and omission

*Aperiodicity (item 3).* Fix a cut i ≥ 2, so i = P^j(k) for a birth k of rank 8b + 2l + v in row p. For m ≥ D, (1.2) and (4.1) give x_m(i) = e_{p+j+m−D} + w_l(b, j+m−D−1) + δ once j + m − D ≥ 1, and w_l(b, ·) vanishes eventually because b is finite. So the ray is eventually a shift of the mask, possibly complemented, and is not eventually periodic.

*Omission.* In the omission version channel 1 is zero, so in every channel one parity class of slots j in (4.1) is unmodified. Six consecutive slots contain three unmodified slots j, j + 2, j + 4 of one class, with values δ + e_y, δ + e_{y+2}, δ + e_{y+4} for some y, that is δ plus three consecutive values of f, which are not all equal. So on every late ray, after the first D + 1 slots, there are no six consecutive equal bits. The finitely many earlier cuts i ≥ 2 reach late rows after a bounded number of steps. The rays of the cuts 0 and 1 are constant (0 and 1). Hence the block 1^a0 occurs in no ray, for a sufficiently large fixed a. Channels 2 and 3 still give at least 2^⌈n/2⌉ histories with both seeds and full affine span at the critical depth.

> Not in the refereed version: a remark for orientation. If Dekking's conjecture fails, K misses a typed phase key (given a tile-embedding lemma; see our note on [omission markers](../omission-markers/NOTE.md)). The omission version shows that linear opposite-seed counts are compatible with a word that misses a phase block, so omission alone does not bound m_g either.

*Sparseness (item 2)* is §3.6 for the version without adjustment and §4.5 with it. Items 1 and the K prefix are Theorem 1 with 2s + 1 ≥ n₀. This proves Theorem 2 without the complexity option. ∎

### 4.5 Optional control of row lengths

This subsection is needed only for the polynomial-complexity option.

Let λ = 43/25, h = λ − 1 = 18/25, a = 2 − λ = 7/25. Choose Q ≥ 256 with 2/(Q−1) below the density allowance, and the compulsory density η of §3.6 with Q(Q−1)η < 1/1000. In an input d-tile, an *opportunity* is an unassigned even index l outside S_u with c_l ≤ 2, excluding the grid-marked runs and the reservation; increase u if needed so that all exclusions other than c_l > 2 cost at most 2ηM + O_Q(1) on any M consecutive input indices. (Constants below may depend on the fixed marking parameters.)

**Rule.** Start an *excess* E = 0 at the beginning of each output row and track the running sum of (output letter − λ). Inside a piece, count its single unresolved reserved run provisionally as 1. At an opportunity choose Q if the running excess just before the run is negative, otherwise 1. Give every other unassigned run its ordinary value. At the end of the piece resolve (3.3), update the excess to its true value and carry it on. So in the final output a skipped opportunity has true preceding excess ≥ 0, and a taken one has true preceding excess < Q². No decision uses a future reservation, and all earlier high assignments stay.

**Invariants.** On every input interval of M consecutive cuts in one row we maintain

  #Q ≤ (4/5)M/(Q−1) + C₁,  Σ c_l ≤ λM + C,  (4.5)

where #Q counts the letters equal to Q.

*Start.* The rows before adjustment satisfy (4.5) with fixed constants: for the first, by the compulsory density bound. For the second, an output interval made of the whole runs of M input cuts, of total length L, has letter sum at most 2L − M/2 + 1 + Q(Q−1)(ηM + C₀): at least ⌊M/2⌋ runs have odd value, baseline 1 and length ≥ 1, and each compulsory high run adds at most Q(Q−1). Subtracting λL and using L ≤ λM + C, the excess is at most (aλ − 1/2 + 1/1000)M + aC + O_Q(1), and aλ − 1/2 + 1/1000 < 0. So the excess is at most aC + O_Q(1); passing to a subinterval costs O_Q(1) for two end runs. Increasing C, this inducts from row to row. This also proves (4.3) for the version without adjustment.

*Closing the bounds with adjustment.* Take M complete input cuts with output length L. The first bound in (4.5) gives

  L ≤ 2.8M + (Q−1)C₁,  #opportunities ≥ M/3 − C₁ − C₂,

with C₂ independent of C₁ and C (subtract the inputs equal to Q and the excluded indices from the even indices). If every opportunity on the interval is taken, its output excess is at least

  −h[2.8M + (Q−1)C₁] + (Q−1)(M/3 − C₁ − C₂)/20,

using only one twentieth of the gain at each opportunity; the coefficient of M, −2.8h + (Q−1)/60, is positive for Q ≥ 256. Hence every output prefix has excess at least −K₀ with K₀ = (77/100)(Q−1)C₁ + O_Q(1): start at the last skipped opportunity (whose preceding excess is ≥ 0), or at the row start if there is none, and charge the skipped run and the partial end to the constant. On an interval with no discretionary high value, the baseline estimate gives excess at most aC + O_Q(1); starting just before the last taken opportunity (preceding excess < Q²) gives the same bound U₀ = aC + O_Q(1) for every prefix. So every interval has excess at most K₀ + U₀. All O_Q(1) terms are independent of C₁ and C.

For the first invariant on an output interval of length l, stop just before its last discretionary high run. Up to there the excess increases by at most K₀ + Q², and each letter Q adds Q − 1 over the baseline 1, so the discretionary letters Q number at most (hl + K₀ + Q²)/(Q−1) + O_Q(1). The compulsory ones number at most Qηl + O_Q(1). Since h < 4/5 and 77/100 < 1, take C₁ large first, then C so large that K₀ + U₀ ≤ C. This proves (4.5) for all rows, and by taking prefix differences also the lower bound, so on intervals inside late rows

  |Σ c_l − λM| ≤ C,  N_{g+1} = λN_g + O(1).  (4.6)

The letters Q have upper Banach density at most (4/5)/(Q−1), and the run indices with value Q at most (4/5)λ/(Q−1); across row ends the additive constants cost o(length), since rows grow geometrically (Lemma 3.2). The choice λ > 3/2 uses the product of a small frequency and a large letter; it is a real difference from K. The adjustment only changes values at opportunities, which lie outside S_u, the grids and the reservations, so §§3–4.4 are unaffected.

### 4.6 Polynomial complexity

All choices in §§3–4.5 are deterministic once the leftmost conventions are fixed. Fix a tile depth E > D + 1. An *E-tile* [P^E(k), P^E(k+1)) in a sufficiently late row can be *decorated* by its finite tree of cuts over the last E generations: all letters, absolute parities, the row-end flag and X_H at its leftmost top cut. There are finitely many decorations. The top interval is a union of complete d-tiles; every test of membership in S_v, v ≤ D + 1, at the top is determined, including the exception at age exactly D; a first-child test across a tile edge uses the unique ancestor in the recorded tree.

Given the G values of consecutive d-tile bases and the excess at the left end of the top interval, the next output and its decorations are determined. The H-bit phases inside the input follow by shallow crossings (§2.3); the (H−1)-bit phases on the output needed for the markings follow by shifting and crossing. To recover X_H at output run starts P(i), take x_H(i) at each input d-tile start from (1.2) (it is G + δ of the base) and move across the tile by Δ_H after the assignments. The next E-tiles are obtained by dropping the oldest generation. The incoming excess is a bounded multiple of 1/25 (§4.5), so it has finitely many values and can be supplied anew at each step.

*Information for t steps.* At the first step the d-tile bases form a bounded interval [L′₀, R′₀) in the row d generations behind the input; at step z they form [L′_z, R′_z), the descendants under P^z. Supply t + 1 prescribed bits along each old first-child thread starting in [L′₀, R′₀] (at most Q^E + 1 threads), the bit G of the right endpoint (the successor of the last base, needed only for (3.3)) at each step, and the common mask bits for these t steps. For births strictly inside later slabs it suffices to know their ranks. Let u_z be the offset of L′_z in its row of bases. By (4.6), 25u_{z+1} − 43u_z is an integer in a fixed finite set. Supply these t integers and u₀ modulo 50^{t+4}. If u_z is known modulo 50^j, then 43u_z + (25u_{z+1} − 43u_z) = 25u_{z+1} is known modulo 50^j, so u_{z+1} is known modulo 2·50^{j−1}. If an input index l of the slab has a non-first child P(l) + q, 1 ≤ q < c_l, its zero-based birth rank in the output row is

  u_{z+1} + Σ_{L′_z≤h<l} c_h + q − (u_z + l − L′_z) − 1,  (4.7)

its offset in the row minus the number of first children up to and including that of l. When a birth is created at step z the remaining modulus is at least 50^{t+3−z}, which has more than 3 + (t − z) binary digits: enough for the three low rank bits (l, v) and for the bits d_j(b) used in the remaining steps.

*Why only internal offsets are needed (added at the referee's request).* P maps each row onto the next, so the descendants of an interval of one row stay in one row, and every cut of a slab lies in the same row as L′_z. Hence the sums and child offsets in (4.7) are sums of letters of cuts inside the generated tree, and u_z, u_{z+1} are the only external quantities. The only object outside a slab is the successor of its last base: at a row end it is the first cut of the next row, and it enters only through the supplied bit G in (3.3), never through (4.7).

*Counting.* All this costs O(t + 1) bits, including the initial decoration, so there are exp(O(t + 1)) possible expanded words at distance t from one E-tile. Every late E-tile expands after t steps to length at least 2^{⌊t/(u+3)⌋} (Lemma 3.2) and at most Q^{E+t}. With t = O(log(l + 1)), every window of length l far enough out lies inside one or two adjacent expanded E-tiles, possibly across a row end, with at most Q^{E+t} offsets; the initial rows with fewer than t predecessors after startup have total length exp(O(t + 1)). So W has polynomially many factors of each length. ∎

### 4.7 Scope

- **What fails, and what is not claimed.** The examples refute two heuristics. (a) *Counting constraints:* a relation at a fixed lag imposed on every late cut, such as x_D(i) = F(X_D(i), row), also holds at P(i), P²(i), …, so on a row it determines the whole ray from X_D(i); at depth n it is n − D triangular constraints, not one. So "one imposed relation halves the phases and changes the opposite-seed count by a bounded factor" is not a valid argument for self-readers. (b) *Column rank:* Theorem 2 has linear m together with all histories through ⌊log₂ κ⌋ bits carrying both seeds and full affine span at the critical depth, so m is not controlled by the number of occupied histories or by their affine rank. We do not claim that every word satisfying a fixed-lag relation has a linear opposite-seed count.
- **What the examples are not.** The long runs of Q destroy cube-freeness, although they can be arbitrarily sparse; none of the examples is cube-free everywhere. K's crossing rule holds only to the prescribed finite depth 2s + 1. The two parent rays used in (4.2) have opposite first bits and identical tails, so differences of distinct rays need not be aperiodic. None of the examples is a binary word, and none is a counterexample to Dekking's conjecture.
- **Where the integer value enters.** In the proof of Theorem 1 the freedom to use 1 + 2^s instead of 1 at even indices is what makes each equation (3.3) independently solvable (Lemma 2.3). In K that choice does not exist. On the K side, no long squares (§5) and the identity c_{P(j)} = 1 + x₀(j) (Remark 3.3) are concrete places where the difference enters; we do not know whether any one of them suffices.

## 5. Two facts about K

Throughout this section W = K, so the seed of i is c_i = K_{i+1}, and crossing the word u = K[i, i + |u|) maps X_n(i) to X_n(i + |u|) = g_u X_n(i) (§2.2); this depends only on u and X_n(i).

**Input S (squares in smooth words).** Every square ww that is a factor of K has |w| ∈ {1, 2, 3, 9, 27}. (Lepistö [Le], Carpi [Ca]; stated in Sing's survey [Si, p. 10] for all smooth words over {1, 2}, and for K by Brent [Br, slide 12]. Not proved here; `check.sh` confirms it for |w| ≤ 60 in the first 6·10⁵ letters.)

**Lemma 5.1 (first returns are square-free).** Let n ≥ 2 and let p < p′ be cuts of K with X_n(p) = X_n(p′). Then K[p, p′) ≠ K[p′, 2p′ − p). Consequently, if p₁ < ⋯ < p_M are the visits to one history t in an interval and R_i = K[p_i, p_{i+1}) are the first returns, the sequence of names of R₁, …, R_{M−1} (equal words get equal names) is square-free; in particular no word occurs twice in a row, and a word occurs at most ⌈(M−1)/2⌉ times.

*Proof.* Suppose w = K[p, p′) is followed by a second copy of w, so ww is a square in K. Since x₀(p) = x₀(p′), |w| = p′ − p is even, so |w| = 2 by Input S. Then w ∈ {12, 21}, because 11 or 22 would give the cube 1111 or 2222 inside ww. So the letters of w sum to 3, and x₁(p′) = x₁(p) + P(p′) − P(p) = x₁(p) + 3 differs from x₁(p): a contradiction, as n ≥ 2. A repeated block of names R_i ⋯ R_{i+k−1} = R_{i+k} ⋯ R_{i+2k−1} would give such a square with p = p_i, p′ = p_{i+k}. ∎

*Remark.* For n ≥ 30 only the weaker input "K has no square ww with |w| > 27" is needed. Expanding the two halves of the square n times along the common history keeps a square w_j w_j at P^j(p) for j ≤ n (both halves are expanded with the colour 1 + x_j(p) = 1 + x_j(p′)); |w₀| ≥ 2 is even, |w₁| ≥ 3 since w₀ ∉ {11, 22}, and each later expansion adds at least one letter because K has no 111. So |w_n| ≥ n + 2 > 27.

A word u is *right-special* in K if u1 and u2 are both factors of K. Put

  B(L) = 2 + 2⌈log_{4/3} L⌉  (L ≥ 1).  (5.1)

**Lemma 5.2.** For every suffix of K and every L ≥ 1, at most B(L) prefixes of the suffix with lengths 0, 1, …, L are right-special in K.

*Proof.* Let f(L) be the largest such number over all suffixes. Lengths 0 and 1 contribute at most 2. Let u be a right-special prefix of length k ≥ 2. Its last run (inside u) is a single letter x, because a final xx would make u·x contain xxx; and u has at least two runs. Write

  k = r₀ + u₁ + ⋯ + u_j + 1,

where r₀ ≥ 1 is the part of the suffix's first run inside u and u₁, …, u_j (j ≥ 0) are the lengths of the following complete runs. In occurrences of ux and uy (y ≠ x), the runs u₁, …, u_j are complete runs of K and the final x-run has length 2, respectively 1. Since the run lengths of K are K, u₁ ⋯ u_j is right-special in K (j = 0 is allowed: the empty word). It is a prefix of the *derived suffix*, the run lengths of the suffix after its first run, which is again a suffix of K. The map k ↦ j is strictly increasing, and since K has no 111, u₁ + ⋯ + u_j ≥ j + ⌊j/3⌋, so k ≥ 2 + j + ⌊j/3⌋ and j ≤ 3k/4 − 1. Hence f(L) ≤ 2 + f(⌊3L/4⌋ − 1) (with f = 0 at negative arguments), and induction from f(0) ≤ 1, f(1) ≤ 2 gives f(L) ≤ B(L). ∎

**Theorem 5.3 (largest fibre versus opposite seeds).** Let n ≥ 2 and let I be an interval of N consecutive cuts of K. Put

  q = max_t #{i ∈ I : X_n(i) = t},  m = max_t min_{a∈{1,2}} #{i ∈ I : X_n(i) = t, c_i = a}.

If q ≥ 2, then with L = ⌈4N/(q−1)⌉

  q ≤ 3 + 4m·B(L).  (5.2)

In particular, on intervals of increasing length, m = o(N) if and only if q = o(N); and q = O(1 + m[1 + log(N/max(1, m))]).

*Proof.* Take a history t with q visits p₁ < ⋯ < p_q in I and the s = q − 1 first returns R_i. Their lengths sum to less than N, so fewer than s/4 of them are longer than 4N/s, and more than 3s/4 have length at most L. Form the prefix tree of these short returns, keeping multiplicities, and walk down it, at each split following the larger branch. At a node w, every surviving return R_i has w as a prefix, and the cuts p_i + |w| all have the history g_w t and lie in I.
- *No stop beside a continuation.* If some R_i equals w, then g_w t = t, so any other surviving R_{i′} with w as a proper prefix would visit t strictly inside itself, contradicting first return.
- *Splits.* At a split, the surviving cuts p_i + |w| have the same history g_w t and opposite seeds, so the smaller branch has at most m members. The node w is then right-special in K and is a prefix of the suffix of K at p_i for any survivor i, of length < L. By Lemma 5.2 there are at most B(L) splits on the path.
- *The leaf.* The path ends at a single word, which occurs at most ⌈s/2⌉ times among the s returns by Lemma 5.1.

So 3s/4 < m·B(L) + (s + 1)/2, which gives s < 4mB(L) + 2, that is (5.2). For the corollaries use m ≤ q/2: if q ≥ εN then L ≤ 4/ε + 1 is bounded and (5.2) gives q = O(m); and if m ≥ 1 then q − 1 ≥ m, so L ≤ 4N/m + 1. ∎

> Not in the refereed version: the proofs of Lemma 5.1, Lemma 5.2 and Theorem 5.3 are written out in slightly more detail than in the refereed source (the same steps; Lemma 5.1 in the form for n ≥ 2 that the referee proposed).

On rows of K the bound (5.2) is loose by one to two orders of magnitude (`check.sh`: rows g = 10…23, every depth n ≥ 2 available, at most 1/37 of the bound; the referee found a factor of about 50–100 on rows 12–32). Empirically q ≈ 2m. Neither Lemma 5.1 nor Theorem 5.3 bounds m or q on K unconditionally; Theorem 5.3 shows that on K the largest phase fibre and the opposite-seed count carry the same information up to a logarithm.

## 6. A self-reader with a permanent bias

*[Added in version 2 and refereed separately.]*

The words of §§3–4 are built against a counting argument on the Dekking side. This section gives a much simpler word over the same alphabet, aimed at Keane's question whether the letters 1 and 2 have density 1/2 in K [Ke]. It reads itself literally for ever, follows K's crossing rule to depth 2s + 1 at every cut, uses the third value sparsely, and has a prescribed small bias on every interval, with bounded discrepancy. As in §§3–4, the only line of K's rule that it breaks is "an odd run value equals 1". Unlike the words of our [barrier theorem](../barrier-theorem/NOTE.md), which read themselves correctly only off a density-zero set, W reads itself exactly at every cut.

> Not in the refereed version: this introductory paragraph (a comparison for orientation only).

### 6.1 Statement

For a word over {1, 2, Q} put, for an interval J of cuts,

  ω(J) = #{i ∈ J : c_i = 2} − #{i ∈ J : c_i ∈ {1, Q}},

so Q is counted as an odd letter, through the coding r of §1.3.

**Theorem 6.1.** Let s ≥ 12, G = 2^{s−1}, Q = 2^s + 1 = 2G + 1 and 0 < |η| ≤ 10⁻⁴. For every prefix of K there is a word W over {1, 2, Q} that begins with that prefix and has the following properties.
1. W reads itself literally: run l of W has length c_l, the letter of W at cut l, for every l. Its run values are a_l = 2 for odd l and a_l ∈ {1, Q} for even l, so W is a self-reader over {1, 2, Q} in the sense of (1.1).
2. Every interval J of cuts contains at most |J|/G + 1 letters Q.
3. There is a constant C, depending on s and on the prefix, such that every interval J of cuts satisfies

  |ω(J) − η|J|| ≤ C.  (6.1)

By Lemma 2.2, at every cut of W, crossing the letter c acts on the first 2s + 1 bits of the ray as K's binary map g_{r(c)}, with Q read as 1. On 2s + 2 bits, g_Q and g_1 differ by A_s at the last bit (Lemma 2.2).

*Remarks.* (i) The constant depends on the prefix because the potential Φ below starts from its value at the end of the copied prefix. (ii) The range of s comes from the inequality 1/150 − 2/G ≥ 0.005 in Lemma 6.3, which needs G ≥ 1200: s = 12 (G = 2048) is covered and s = 11 is not covered by this argument. The range of η comes from the cost bound 25|η| ≤ 0.0025 in the same lemma. Both signs of η are allowed.

### 6.2 The rule

Lengthen the prefix if necessary, so that it consists of the first runs 0, …, l₀ − 1 of K with l₀ ≥ 3; then P(1) = 1 and P(2) = 3. Write W run by run as in §2.1. For every cut j put

  Φ(j) = −Σ_{u<j} ((−1)^u + η)·c_u = ω([0, P(j))) − η·P(j),  (6.2)

the discrepancy of the first P(j) letters. When run l is about to be written (l ≥ l₀ ≥ 2), the letters at all cuts below P(l) are known, so c_l and Φ(P(l)) are known. Across run l, that is from j = P(l) to j = P(l + 1), every crossed cut carries the letter a_l, so Φ changes by

  Φ(P(l+1)) − Φ(P(l)) = a_l·(σ_l·1[c_l odd] − η·c_l),  σ_l = −(−1)^{P(l)}.  (6.3)

Since P(l + 1) = P(l) + c_l, the sign σ changes exactly across the indices l with c_l odd. So **σ_l alternates along the indices l with c_l odd**.

*Rule.* Runs l < l₀ copy K. For l ≥ l₀:
- odd l get the value 2;
- an even l is *eligible* if c_l = 1 and none of the runs l − G, …, l − 1 has value Q; an eligible run gets the value Q if σ_l·Φ(P(l)) < 0, and 1 otherwise;
- all other even l get the value 1.

Taking Q instead of 1 at an eligible run changes the step (6.3) by (Q − 1)(σ_l − η) = 2G(σ_l − η), which has the sign of σ_l, that is, the sign opposite to Φ(P(l)).

**Item 1.** Values of consecutive runs have opposite parity, so W reads itself literally (§2.1).

**Item 2 (sparseness).** A run of value Q has length c_l = 1, and the indices of two such runs differ by more than G. Their positions P(l) therefore differ by more than G, which gives at most |J|/G + 1 letters Q in an interval J. Consequently the letters in an interval J sum to at most 2|J| + (Q − 2)(|J|/G + 1) ≤ 5|J| + Q.

### 6.3 Supply and drift

**Lemma 6.2 (supply).** Let I be an interval of M consecutive cuts of W, and let e be the number of even cuts in I whose letter is odd. Then e ≥ M/150 − C₁, with C₁ depending only on s.

*Proof.* Let I′ be the set of runs contained in I, and M′ = |I′|; their indices form an interval of M′ cuts.
- The runs of I′ and at most two clipped runs, each of length at most Q, cover I, so M ≤ 5M′ + 3Q by item 2 applied to the index interval of I′.
- Runs of value 2 alternate with runs of odd value. Applying the same bound to the index interval of I′, it contains at least (M′ − 3Q)/5 complete runs, of which at least half, less 1/2, have value 2. So at least (M′ − 3Q)/10 − 1/2 indices l′ of I′ have c_{l′} = 2.
- Call an even index l′ of I′ *bad* if its run contains an even cut. That cut has an odd letter, since even runs have odd values, so there are at most e bad indices. An even index that is not bad has a run of length 1 starting at an odd cut.
- If c_{l′} = 2 with l′ even, then l′ is bad. If c_{l′} = 2 with l′ odd, then l′ − 1 and l′ + 1 are not both good: the starts of their runs differ by 1 + c_{l′} = 3, which is odd, while two good starts are both odd. Counting the two ends of I′ separately, I′ has at most e + 2e + 2 = 3e + 2 indices with c_{l′} = 2.
- Comparing, 3e + 2 ≥ (M − 3Q)/50 − 3Q/10 − 1/2, so e ≥ M/150 − C₁. ∎

**Lemma 6.3 (drift).** Let runs l₁, …, l₁ + M − 1 (all ≥ l₀) satisfy Φ(P(l)) < 0 at every run start. Then

  Φ(P(l₁ + M)) − Φ(P(l₁)) ≥ 0.0025·M − C₂,

with C₂ depending only on s. The same holds with Φ > 0 and −Φ in place of Φ.

*Proof.* Let I be the index interval [l₁, l₁ + M), let e_± be the numbers of even l ∈ I with c_l odd and σ_l = ±1 (so e_+ + e_− = e of Lemma 6.2), and let q be the number of l ∈ I with c_l = Q. Sum (6.3) over I.
- *Without values Q*, the term Σ σ_l a_l over the l ∈ I with c_l odd equals 2Σσ_l − Σ_{l even} σ_l. The first sum runs over alternating signs, so it lies in {−1, 0, 1}; the second sum is e_+ − e_−. So this part is at least e_− − e_+ − 2.
- *Values Q.* Each run of value Q adds (Q − 1)σ_l. In the stretch, every eligible l with σ_l = +1 is taken and none with σ_l = −1. At least e_+ − q even l ∈ I have c_l = 1 and σ_l = +1. A run of value Q makes the even indices among the next G ineligible, at most G/2 of them, and runs of value Q before l₁ block at most G/2 even indices of I. So at least (e_+ − q − G/2)/(1 + G/2) runs are taken, each adding Q − 1 = 2G. This adds at least 2(e_+ − q) − 2G.
- *Together,* the sign terms sum to at least e − 2q − 2G − 2. By Lemma 6.2 and item 2 (q ≤ M/G + 1), this is at least M/150 − 2M/G − C ≥ 0.005M − C, because G ≥ 2048.
- *The η term* costs at most |η|·Σ_{l∈I} a_l c_l. This is |η| times the sum of the letters at the cuts P(l₁), …, P(l₁ + M) − 1, an interval of length at most 5M + Q (item 2), so by item 2 again it is at most |η|(25M + 6Q) ≤ 0.0025M + C.
- So Φ rises by at least 0.0025M − C₂. The case Φ > 0 is the mirror image, with σ_l = −1, e_− and the opposite signs. ∎

**Proof of item 3.** By (6.3), Φ changes by at most Q(1 + Q) across one run, and by at most that much between a run start and any cut inside the run. Let l ≥ l₀ with Φ(P(l)) < 0, and let l₁ ≤ l be the first index of the maximal stretch of runs with Φ < 0 at their starts that ends at l. Either l₁ = l₀, or Φ(P(l₁ − 1)) ≥ 0 and so Φ(P(l₁)) ≥ −Q(1 + Q). By Lemma 6.3, Φ(P(l)) ≥ Φ(P(l₁)) − C₂. With the mirror argument and the finitely many values on the prefix, |Φ| ≤ C₃ at every cut, where C₃ depends on s and on the prefix.

By (6.2), the first P(y) letters minus the first P(x) letters give, for cuts x < y,

  ω([P(x), P(y))) − η(P(y) − P(x)) = Φ(y) − Φ(x).  (6.4)

An arbitrary interval J of cuts is an interval of this form plus at most two clipped runs, each of at most Q cuts, and each clipped run changes ω(J) − η|J| by at most (1 + |η|)Q. So |ω(J) − η|J|| ≤ 2C₃ + 4Q, which is (6.1). ∎

> Not in the refereed version: the identity (6.2) for Φ as a prefix discrepancy, and the bounded-below argument in the proof of item 3, are written out here in more detail than in the refereed source, which states them in one line each (the referee checked the step "Φ is bounded below" and added the dependence of the constant on the prefix). The proof is otherwise the refereed one.

### 6.4 The tile-variance target

The rows I_g = [P^g(2), P^{g+1}(2)) and their lengths N_g are defined in §1.1 for any word that reads itself literally with P(1) = 1 and P(2) = 3. For 0 ≤ d ≤ r and a cut x ∈ I_r, the *age-d tile* of x is the interval [P^d(k), P^d(k + 1)) that contains x with k ∈ I_{r−d}; the age-d tiles of the cuts of I_r partition I_r, because P maps each row onto the run starts of the next. Choose a cut x of I_r uniformly at random, let T_d be its age-d tile, and put

  y_d = ω(T_d)/|T_d|,  V_{r,d} = E y_d².

An age-b tile is a union of age-a tiles for a ≤ b, so E[y_a | T_b] = y_b and

  V_{r,a} − V_{r,b} = E(y_a − y_b)² ≥ 0  (a ≤ b ≤ r).  (6.5)

**Target T (tile-variance target).** For every sufficiently small η′ > 0 there are disjoint age bands [a_i, b_i), with a₁ < a₂ < ⋯ → ∞, and numbers c_i > 0 with Σ_i c_i = ∞, such that for each i and every sufficiently large r (depending on i)

  V_{r,a_i} > 2η′²  ⟹  V_{r,a_i} − V_{r,b_i} ≥ c_i.

*Input (from the author's unpublished work; not proved here).* For K, Target T implies Keane's conjecture that 1 and 2 have density 1/2 in K. It is a sufficient condition that a proof of Keane's conjecture might aim at; nothing below depends on this implication.

**Corollary 6.4.** Let W be a word of Theorem 6.1. Then for every r and every b ≤ r,

  E y_b = ω(I_r)/N_r = η + O(1/N_r),  so V_{r,b} ≥ η² − O(1/N_r),

uniformly in b. Target T fails for W at every η′ < |η|/√2, so it fails for W.

*Proof.* The age-b tiles partition I_r, and the random site lands in a tile T with probability |T|/N_r, so E y_b = Σ_T ω(T)/N_r = ω(I_r)/N_r, which is η + O(1/N_r) by (6.1). Then V_{r,b} ≥ (E y_b)² ≥ η² − O(1/N_r). Rows grow without bound: I_{g+1} consists of the N_g complete runs with indices in I_g, and at least ⌊N_g/2⌋ of them have value 2, so N_{g+2} ≥ N_{g+1} + ⌊N_g/2⌋, while N_1 = 2.

Suppose Target T held for W at some η′ with 2η′² < η². Take finitely many bands with Σ c_i > 1. Since |y_d| ≤ 1 and V_{r,d} is non-increasing in d by (6.5), Σ_i (V_{r,a_i} − V_{r,b_i}) ≤ V_{r,a₁} ≤ 1 for every r ≥ max b_i. So for every sufficiently large r some premise fails: V_{r,a_i} ≤ 2η′² for one of the finitely many i. This contradicts V_{r,a_i} ≥ η² − O(1/N_r) once N_r is large. ∎

> Not in the refereed version: the definitions of this subsection, the growth of N_g and the telescoping step are written out here; the refereed source states the corollary in two lines and cites the telescoping argument from the author's unpublished work, and the referee checked it in that form.

### 6.5 What the construction rules out, and what it does not

"Ruled out" means that W satisfies everything the argument uses and the conclusion of the argument is false for W. The following reading is the referee's; it is narrower than the one in the refereed write-up.

1. **Odd run values.** A proof of Target T for K, for small η′, that uses only literal self-reading, the alternating parity of run values (one map P, nested rows and tiles), agreement with a finite prefix of K, and K's crossing rule to some finite depth at every cut, fails on W, whatever that depth is. The depth may even depend on η′: for η′ < 7·10⁻⁵ and any depth, take η = 10⁻⁴ and s with 2s + 1 at least that depth. Such a proof must use that every odd run value of K equals 1. In W this is the only line of K's rule that fails.
2. **Binary words are not addressed.** W is not binary. Nothing here excludes a proof of Target T that uses exact structure of K (for example, exact tiles of a height that depends on η′) together with the fact that K is a word over {1, 2}. The construction covers η-dependent depth only for arguments that also accept the letter Q.
3. **W is not a small-error example.** The letters Q are sparse when counted (density at most 1/G), but the share of cuts lying in runs of length Q is Q times the density of Q divided by the mean letter, which is not small: for s = 12 the referee measured a density of Q of about 0.00016 and found about 30% of all cuts in runs of length Q. So W says nothing about arguments that tolerate errors on a small share of cuts. Such an argument must say in which law the errors are counted (a uniform cut of a row, a uniform site weighted by tile length, or a path law) and at what speed they vanish.
4. **No bound on K.** Nothing here gives an estimate for K, and W is not a counterexample to Keane's conjecture.

*Sampling laws.* Theorem 6.1 is a worst case over all intervals. The density of Q in item 2 is a count of cuts; Corollary 6.4 uses the uniform site of a row. No other law is used.

### 6.6 Computations

`code/selfread.py` (run by `check.sh`, about five seconds) builds W by the rule of §6.2 from the first 40 runs of K and checks it on 3·10⁶ letters, for (s, η) = (3, 0.01), (3, −0.02), (4, 0.01), (5, 0.001), (6, 0.02), below the proved range of s and above that of |η| (a test of the mechanism only), and for (12, ±10⁻⁴), in the proved range. In every case W equals its own run-length sequence on the whole sample. For s ≤ 6 the global value of (#2 − #odd)/n agrees with η to 1.3·10⁻⁵, |Φ| at run starts is at most about 1.4Q, and no crossing to depth 2s + 1 fails (38 to 3,998 cuts tested). For s = 12, |Φ| at run starts stays below 1.2Q; at this length the bound C of (6.1) is still large compared with η·n, so the global mean does not yet resolve η, and no cut has its depth-25 ray inside the sample, so the crossing test is empty there.

The referee checked independently, for s = 12 on 9·10⁶ letters: every reading agreed; the least value of e/M over sampled windows of 20Q cuts was 0.187 (Lemma 6.2 needs 1/150); and the largest |ω(J) − η|J|| was 8,914 for η = 10⁻⁴ and 9,608 for η = −10⁻⁴, about 2.3Q. For s = 2, 3 the referee checked that g_Q and g_1 agree on 2s + 1 bits and differ on 2s + 2. None of these computations is used in a proof.

> Not in the refereed version: the two runs at s = 12 in `code/selfread.py` were added for this release; the refereed source ran only s ≤ 6.

## 7. Computations

`check.sh` runs `code/checks.py` (standard-library Python 3, about fifteen seconds) and compares its output with `expected/checks.expected`. It checks:
- Lemma 2.1 (i)–(iii) and Lemma 2.2 exhaustively for t ≤ 4 and s ≤ 4, and identity (2.5);
- on two random self-readers over {1, 2, Q} (s = 2, 3): literal self-reading, the crossing rule of Lemma 2.2 at every cut where the H-bit ray is available, the left-to-right formula (2.3), and Lemma 2.3(a) by toggling single run values;
- Input S for half-lengths ≤ 60 in the first 6·10⁵ letters of K, that phase agreement at a square never reaches bit 1 (Lemma 5.1), and (5.2) on rows 10…23 of K.

None of these computations is used in a proof.

*(Added in version 2.)* `check.sh` also runs `code/selfread.py` (standard-library Python 3, about five seconds) and compares its output with `expected/selfread.expected`; §6.6 describes what it checks. No proof depends on it.

## References

- [BJM] C. Boisson, D. Jamet, I. Marcovici, *On a probabilistic extension of the Oldenburger–Kolakoski sequence*, RAIRO Theor. Inform. Appl. 58 (2024), Art. 11; arXiv:2301.01116.
- [BS] M. Baake, B. Sing, *Kolakoski-(3,1) is a (deformed) model set*, Canad. Math. Bull. 47 (2004), 168–190; arXiv:math/0206098.
- [Br] R. P. Brent, *Fast algorithms for the Kolakoski sequence*, slides, 2016.
- [Ca] A. Carpi, *On repeated factors in C^∞-words*, Inform. Process. Lett. 52 (1994), 289–294.
- [CH] J. Cassaigne, R. Henry, *The complexity of smooth words over binary alphabets*, arXiv:2603.10733 (preprint).
- [DC] A. Della Corte, *Kolakoski sequence: links between recurrence, symmetry and limit density*, Open J. Discrete Appl. Math. 4 (2021), 29–44; arXiv:2002.08306.
- [De] F. M. Dekking, *What is the long range order in the Kolakoski sequence?*, Report 95-100, TU Delft, 1995; in The Mathematics of Long-Range Aperiodic Order (R. V. Moody, ed.), NATO ASI Ser. C 489, Kluwer, 1997, 115–125.
- [Is] G. Istrate, *Self-reading sequences*, Discrete Appl. Math. 50 (1994), 201–203. (Not read; added in version 2.)
- [JMPR] D. Jamet, I. Marcovici, L. Poirier, T. de la Rue, *Frequency of patterns in smooth sequences over the alphabet {1, 3}*, arXiv:2604.11387 (preprint). (Added in version 2.)
- [Ke] M. Keane, *Ergodic theory and subshifts of finite type*, in: Ergodic Theory, Symbolic Dynamics and Hyperbolic Spaces (T. Bedford, M. Keane, C. Series, eds.), Oxford Univ. Press, 1991, 35–70. (Added in version 2.)
- [Le] A. Lepistö, *Repetitions in Kolakoski sequence*, in Developments in Language Theory, World Scientific, 1994, 130–143.
- [PS] G. Păun, A. Salomaa, *Self-reading sequences*, Amer. Math. Monthly 103 (1996), 166–168. (Not read; added in version 2.)
- [Si] B. Sing, *More Kolakoski sequences*, Integers 11B (2011), A14; arXiv:1009.4061.
- [SRC] J. Paglino, *A literal three-letter self-reader with a measurable but nowhere-continuous parity lock*, kolakoski-results, [results/relatives/self-reader-control](../../relatives/self-reader-control/NOTE.md).
- [We] W. D. Weakley, *On the number of C^∞-words of each length*, J. Combin. Theory Ser. A 51 (1989), 55–62.
