# Parity lock is equivalent to non-morphicity for the Kolakoski word

**Author:** Johnny Paglino

**Abstract.** Let K = 1,2,2,1,1,2,1,2,2,1,… be the Kolakoski sequence, the sequence over {1,2} that starts with 1 and equals its own run-length sequence. Say that K has a *parity lock* if for some h every length-h factor of K occurs only at positions of one parity. We prove, with no recurrence hypothesis, that K has **no** parity lock if and only if K is **not morphic** (a letter coding of a fixed point of a possibly nonprimitive substitution), if and only if the two-sided hull of K has infinitely many left-infinite pasts followed by both letters. In that case the first difference of the factor complexity tends to infinity, so p(n)/n → ∞. Unconditionally (computer-assisted, using the published frequency bound for smooth words) the factor complexity satisfies p(n) ≥ 8n − O(1) for large n. Whether K is morphic is a well-known open problem; the theorem identifies the lock question with it exactly. In an appendix we record consequences of a parity lock: p(n) = O(n log n), and the limiting density of 2s, if it exists, is irrational. Version 2 adds a computer-assisted finite bound: a factor of length 22,701,073 occurs at both parities, so any lock has length at least 22,701,074, with counts of the parity columns that occur among the first 2²⁸ cuts. Version 3 adds a rate to the divergence in the unlocked case: if K is not morphic, then p(n) > n log₂n − 2.028n for every n ≥ 1, and p(n) ≥ 2.46·n ln n for all large n.

**Status:** Proved (Theorem A); computer-assisted (Theorem B, via a finite integer search); independently refereed (blind); computations rerun; the Appendix A additions and the §3 κ coding were checked by a separate blind referee, with repairs applied. Theorem C (version 2) is a finite computation, checked by two independent sets of programs that share no code. Theorem D (version 3) was refereed blind by a separate referee, who found it correct as stated; the explicit form (7.1) was supplied by that referee. Theorem E (version 4, Appendix B) was refereed blind by another separate referee, who found it correct.

**Disclosure:** This result was discovered with AI research tools, directed by the author. The proof was checked by an independent blind AI referee and all computations were rerun.

**Prior art.** The construction that proves "parity lock ⇒ morphic" is the block substitution that Cassaigne and Henry use inside the proof of Theorem 1.40(ii) (p. 22) of their preprint [CH]; they use it under a uniform-recurrence hypothesis only to *obtain* a lock, and do not state the implication separately. The converse "morphic ⇒ parity lock" (equivalently "no lock ⇒ not morphic"), the branching-past statements, and the unconditional bound p(n) ≥ 8n − O(1) are not in [CH] or in [CH2] (arXiv:2611.38850), which treats only same-parity alphabets, where a lock is automatic. The theorem removes the recurrence hypothesis from the dichotomy of [CH].

---

## 0. Notation and results

Words are over {1,2}. K = K₁K₂… starts 1221121221…. The run-length word of a (finite or infinite) word is the list of lengths of its maximal runs; K equals its own run-length word. Put p(n) = |L_n(K)|, where L_n(K) is the set of length-n factors, and s(n) = p(n+1) − p(n). A word is *right special* if it has both continuations; since every factor of K extends to the right, s(n) is the number of right-special words of length n.

**(I)** For every n there is a factor of K of length n that occurs in K at positions of both parities (starting positions of different parity).
**(II)** = not (I): there is h ≥ 3 such that every length-h factor occurs only at positions of one parity (a *lock of length h*). (A lock of length h gives a lock of every larger length, since a word inherits the lock of its prefix.)

A word is *morphic* if it is the image under a coding (letter-to-letter map) of a fixed point of a substitution; nonerasing, possibly nonprimitive substitutions are allowed. We use the normal form K = τ(σ^ω(a)) with a nonerasing σ and a letter coding τ (Cobham; see [CLR]).

**Theorem A.** The following are equivalent, without any recurrence hypothesis.
1. (I) holds.
2. K is not morphic.
3. The two-sided hull of K has infinitely many left-infinite pasts with both possible next letters.
4. For every n there is a word v of length n such that each of v1 and v2 starts at both parities in K.

In this case s(n) → ∞ and hence p(n)/n → ∞. If the hull has only finitely many minimal subsystems, (I) even gives s(n) = Ω(n^{1/d}) for some derivative cycle length d. No converse from superlinear complexity alone is asserted. *(Version 3: §7, Theorem D, gives a rate that needs no assumption on the minimal subsystems.)*

**Theorem B (computer-assisted).** Unconditionally, for all sufficiently large n, s(n) ≥ 8 and p(n) ≥ 8n − O(1). The proof uses the published smooth-word frequency interval of [CH, Proposition 5.1] (a computer-assisted result, itself quoting Rao and Nilsson), is not effective in the starting length, and is conditional on that input.

We do not decide which side K takes. The separate statement "if K is uniformly recurrent then its language is the full language of smooth words" is not addressed.

## 1. Run boundaries and minimal subsystems

Cuts are placed before letters, with cut 0 before the first letter. For a finite or bi-infinite word of lengths, E_q, q ∈ {1,2}, emits maximal runs of those lengths with alternating symbols, starting with symbol q at the marked letter; put q̄ = 3 − q. Opposite phases give complementary words.

Let X be the set of bi-infinite words all of whose finite factors occur in K (equivalently, occur infinitely often in K). X is compact and shift invariant; two-sided limits of ever longer factors of K avoid any issue at the initial cut. "Minimal" means a nonempty closed invariant subset with no smaller one; every nonempty compact system has one, and every orbit in a minimal system is dense.

**Lemma 1.** Derivation maps the minimal subsystems of X onto minimal subsystems of X, and every minimal subsystem of X is obtained this way. There are no periodic points in X.

*Proof.* Let B = {x : x₋₁ ≠ x₀}, which is clopen and is met by every orbit (runs have length ≤ 2). On B the map to the next run start advances by one or two, and its inverse goes to the preceding start. Reading the full run lengths with the current run indexed 0 gives a continuous map D : B → X intertwining this return map and the shift (complete runs, framed by their neighbouring symbols, of a word of X read consecutive letters of K). Conversely every long central block of any y ∈ X occurs as a length word in K; expand there, center at the indicated boundary and pass to a subsequence, giving a preimage in B.

For a minimal A, visits of a dense orbit to relatively open subsets of A ∩ B occur at run starts, so the return system on A ∩ B is minimal (B is clopen). Put DA = D(A ∩ B), minimal as the image of a minimal system. For surjectivity on minimal subsystems, take a minimal return subsystem of D^{-1}(Y), Y minimal, and fill in each run; the resulting shift system is minimal by orbit density, meets B exactly in the chosen subsystem and derives to Y.

A periodic point is not constant since runs have length ≤ 2. An alternating point (12)^∞ derives to 1^∞ ∉ X. Otherwise the number of runs per period, measured from a boundary, is strictly less than the period and gives a period of the derivative; infinite descent is impossible. ∎

**Lemma 2.** Under (I) there is a minimal A ⊂ X with Ā ⊂ X (Ā the complement). If X has finitely many minimal subsystems, this A is complement invariant (Ā = A).

*Proof.* Expand arbitrarily long mixed-parity factors in their two occurrences. The complementary outputs, centered and passed to a limit, put a point in X ∩ X̄. Choose a minimal subset A there; its complement is also minimal and has the same derivative. On a finite collection of minimal sets Lemma 1 makes derivation a permutation, so DA = DĀ forces A = Ā. ∎

This step uses neither recurrence of K nor complement closure of the language of K.

## 2. Branching pasts

For a subshift Y let R(Y) be the set of left-infinite strings (…,−2,−1) that occur in Y followed by both letters at index 0 (*branching pasts*). Every aperiodic minimal system has at least one: otherwise, by compactness, there is a finite length at which every word has a unique next letter, the resulting finite deterministic graph has only periodic bi-infinite paths, contradicting aperiodicity. Any m distinct branching pasts have pairwise distinct suffixes at every sufficiently large length; so an infinite R(Y) forces s(n) → ∞ (and linear complexity forces finite R(Y)).

**Lemma 3 (branch lifting).** Let A be minimal and Y = DA. Each u ∈ R(Y) gives at least one past in R(A); if A = Ā it gives two. Lifts of different inputs are disjoint.

*Proof.* Encode a boundary point of A by its length word y and present run symbol q; this is injective with continuous inverse given by expansion. Its compact image Z is minimal for (y,q) ↦ (Sy, q̄) and projects onto Y. Z and its flip are minimal sets of one map, so they coincide or are disjoint. If they coincide, both symbols occur over every y. If disjoint, Z is the graph of a continuous function q(y) which flips under the shift; q agrees on any two points with the same infinite past (shift both far enough back that the finite deciding windows coincide, then forward equally). If A = Ā, the first case holds.

Choose points with common past u and current lengths 1 and 2; we can choose the same q for both. Expand the past backwards with last complete run symbol q̄, then append one q. Call this past F_q(u). The two next symbols are q̄ and q respectively. The last symbol recovers q, and deleting it and reading complete runs backwards recovers u; so lifts are injective in (q,u). ∎

**Consequences.** (a) *(I) ⇒ 3.* If X has infinitely many minimal subsystems, each supplies a branching past and no two share one (shift two points sharing a past arbitrarily far back; the limit lies in the intersection). [Here (I) is not used.] If it has finitely many, take A from Lemma 2 and go backwards around the derivative cycle A = A₀ → A₁ → … → A_d = A₀: at least one step doubles and every other step preserves at least the number of distinguishable pasts, so |R(A₀)| ≥ 2|R(A₁)| ≥ 2|R(A₀)| ≥ 2, hence R is infinite.

(b) *Quantitative bound.* If the last L letters distinguish the inputs, the last 2L+2 distinguish the outputs (final symbol, ≤ 2L letters for L complete runs, one delimiter). Starting from L = 1, after kd steps there are at least 2^k pasts distinguished at length L_k = 3·2^{kd} − 2 (L_j = 3·2^j − 2), and their suffixes remain distinct at all larger lengths. So s(n) ≥ 2^k for n ≥ 3·2^{kd} − 2, i.e. s(n) = Ω(n^{1/d}) when there are finitely many minimal subsystems.

(c) *(I) ⇒ 4.* Even without finiteness, lift a branching past in DA using Lemma 3, and also take the complementary lift in Ā. Each lift has both continuations. A suffix of n complete runs before the appended q, framed on the left and followed by a complete run of length 1 or 2 framed on the right, occurs in K (for length 2 the next run must change after two copies, by the run bound). The complementary lift interchanges the starting run symbol, hence the parity of the run index, while the length word is the same. So (I) ⇒ 4. And 4 ⇒ (I) is immediate.

**Lemma 4 (locked case).** Under (II) the set R(X) is finite.

*Proof.* A lock of length h determines the phase of the run emitted after any past from its last h letters (starting parity plus h). Hence there is a single lift F on R(X) (approximate both extensions by occurrences in K, take their expansions and pass to limits). F is onto: a branching past ends in a singleton symbol relative to its preceding letter (a double would force the next symbol); removing it leaves complete runs ending just before; the two continuations certify current run lengths 1 and 2, so derivation gives a branching past, and the lock forces its lift to be the one we started with. Two pasts agreeing on their last L ≥ h symbols lift to pasts agreeing on at least L+1. For every k, surjectivity of F^k bounds the number of length-(h+k) suffixes by p(h). Hence there are at most p(h) pasts. ∎

This proves 1 ⇔ 3 ⇔ 4. In particular under (I) the divergence of s(n) holds along all lengths.

## 3. Equivalence with morphicity

**Lemma 5.** If a morphic word has no periodic point in its two-sided hull, then its hull has finitely many minimal subsystems, each of linear upper complexity.

The scheme is that of Byszewski–Konieczny–Krawczyk [BKK, Proposition 2.2 and Corollary 2.3], which is stated there for *growing* substitutions; the explicit treatment of bounded letters below is the new point, and the hypothesis "no periodic point" is what makes it work (it is the classical non-pushy condition of Ehrenfeucht–Rozenberg).

*Proof.* Retain only letters appearing in the generating fixed point z. A source letter is *bounded* if its iterate lengths stay bounded and *growing* otherwise. Lengths are nondecreasing; images of bounded letters contain only bounded letters; each growing letter produces at least one growing letter.

*Uniform bound on runs of bounded letters in z.* For a growing letter c let σ(c) = u_c b_c … with b_c the first growing letter. The bounded-letter prefix of σ^m(c) is the concatenation σ^{m−1}(u_c) σ^{m−2}(u_{b_c}) … down to exponent zero. The chain of first growing letters is eventually periodic, and iterates of each of the finitely many bounded words are eventually periodic since they take finitely many values. Except for a bounded number of terms at each end, the list of blocks therefore repeats with a common period P, and only finitely many period words W occur (W depends on m mod P and may be empty for some residues). Unbounded length would give arbitrarily high powers of one nonempty word, hence a periodic point after coding, excluded. The same argument works for suffixes. An internal gap between consecutive growing letters in an iterate is either inherited inside one child iterate or crosses between two growing children; in the latter case it consists of a bounded suffix, an iterate of a bounded intervening word from one substitution image, and a bounded prefix; all are uniformly bounded. This proves the claim, since every factor occurs in an iterate of the initial letter.

*Finitely many minimal subsystems.* Lift a minimal subsystem of the coded hull to a minimal subsystem W of the source hull (a minimal subset of its compact preimage; the coding maps the source hull onto the coded hull by extraction of limits). Pass to a power of σ for which the support relation is idempotent (powers of a finite relation are eventually periodic); the fixed point is unchanged. For each m, sufficiently long words in W contain a whole σ^m(c) for a growing c (by the tiling of z, the bounded gap just proved, and finiteness of the maximum tile size for fixed m). One c works for unboundedly many m. Among its growing descendants choose a terminal strongly connected class of the growing-letter graph and a letter b in it. Idempotence means every class member produces every member in one step and no other growing letter; also b occurs in every positive iterate of c. Thus every σ^k(b) belongs to the language of W. Conversely every word of W occurs in these iterates by minimality, since it has bounded gaps in W and these words grow without bound. So b determines W, giving at most as many minimal sets as letters.

*Linear bound.* Let m be least such that the shortest level-m tile of the class has length ≥ n. For m ≥ 1 the longest class tile at level m−1 is at most the shortest at level m, and for m ≥ 2 the longest at level m−2 is below n. Applying the morphism twice gives maximum level-m length O(n). Inside sufficiently high iterates of b, a length-n word meets at most two growing tiles and a bounded number of bounded tiles; there are a constant number of such tile lists, each with O(n) offsets after expansion. So complexity is O(n), also after coding. ∎

**Morphic ⇒ (II).** If K were morphic, its hull (which has no periodic point by Lemma 1) would have finitely many minimal subsystems, each with finitely many branching pasts (finite since linear complexity forces finite R, §2). Under (I), Lemmas 2–3 and Consequence (a) give infinitely many branching pasts, a contradiction. This proves "(I) ⇒ K is not morphic". (It matters that a general morphic word need not have linear complexity; Lemma 5 uses the no-periodic-point hypothesis.)

**(II) ⇒ morphic.** (This is the block substitution of [CH, proof of Thm 1.40(ii), p. 22], run without recurrence.) Assume a lock of length h ≥ 3. Code each position of κ = K₂K₃… (every factor of κ is a factor of K, and a factor of K is a factor of κ unless it occurs in K only as a prefix, and the same lock) by the length-h window b_i = ⟨κ[i,i+h)⟩. Send a window v to the list of windows starting in the first run of its phase-determined expansion: σ⟨v⟩ = ⟨E(v)[0,h)⟩ if v₁ = 1 and σ⟨v⟩ = ⟨E(v)[0,h)⟩⟨E(v)[1,h+1)⟩ if v₁ = 2, with E the expansion with the phase determined by the lock. These windows fit because the remaining h−1 runs each contribute at least one letter (|E(v)| ≥ v₁ + h − 1). The window sequence is a fixed point of σ (self-reading), and its first window b₀ maps to b₀b₁, so the window sequence is σ^ω(b₀) and κ is its image under the first-symbol coding. To obtain K = 1κ, write σ(b₀) = b₀u; introduce a fresh prolongable letter a′ ↦ a′u, leave the other images unchanged, and use an output morphism sending a′ to 12 and each other window to its first symbol. This prepends the initial 1 and restores the initial 2 of the tail. Closure of morphic words under nonerasing morphisms and Cobham's normal form [CLR] give a letter coding if desired. So K is morphic. This completes the proof of Theorem A (1 ⇔ 2 ⇔ 3 ⇔ 4 and the quantitative statements).

**Column formulation.** A lock at length h determines the entire "column" of a cut (the run-index parities of its images under repeated expansion) from its next h letters: expand with the inferred phase and take the first h letters again to recover the next phase, and iterate. Conversely, if only finitely many columns occur, a state consisting of the next letter and the column determines the states of its children; the first child has symbol one plus the first bit and column obtained by deleting that bit, and for a second child advance this shifted column by one letter (the first child's symbol). By induction on the number of bits this defines a nonerasing substitution on the finite state set fixing the state sequence; its initial state maps to itself alone and the second generates the tail as above; coding gives morphicity and hence (II) by Theorem A.

## 4. An unconditional lower bound for the complexity

Let n ≥ 3 be a *locked length* (every length-n factor of K occurs at one parity only).

**Lemma 6.** At every locked length n ≥ 3 there is an integer matrix H of size s(n)+1 such that
* tr(H^j) ≥ 1 for every j ≥ 1; and
* H has a real eigenvalue R in [1.499920, 1.500080] which bounds the moduli of all its eigenvalues.

*Proof.* The Rauzy graph has the length-n factors as vertices and the length-(n+1) factors as edges (prefix to suffix); it is weakly connected by the walk of K. Map a vertex to the initial length-n window of its expansion (with the phase fixed by the lock) and an edge to the path of length-(n+1) windows starting in the first expanded run of that edge; this fits and respects endpoints because successive phases alternate (the head of an edge occurs one position later, so its lock phase is the flipped one). Let M be the edge-count matrix of this edge map and V the vertex matrix (column vectors); then ∂M = V∂ for the boundary map ∂. Restricting M to the cycle lattice ker ∂ (a spanning-tree basis) gives H, of dimension p(n+1) − p(n) + 1 = s(n)+1. From the exact sequences 0 → ker ∂ → ℤ^E → im ∂ → 0, with im ∂ the sum-zero vectors and V acting trivially on ℤ^V / im ∂ (which is one-dimensional with identity action),

  tr H^j = 1 + tr M^j − tr V^j.

Every vertex expansion has length ≥ n+1 (K has no 111), so the first edge of the image of any outgoing edge depends only on the vertex; the same holds at each positive iterate. At a vertex v fixed by V^j, the preferred edge e* = f(V^{j−1}v) leaves v and M^j(e*) begins with e*; distinct fixed vertices give distinct e*. Hence tr M^j ≥ tr V^j and tr H^j ≥ 1.

For the eigenvalue, take an initial walk of K of length N ≥ 2 containing all edges and let w count them; then 1ᵀM^j w = P^j(N), where P(N) = K₁+…+K_N, since a path of consecutive positions becomes exactly the positions of its expanded runs. Positivity of w makes the exponential growth rate of this expression the spectral radius ρ(M) (compare with the maximum column sum norm). By [CH, Prop. 5.1] (the liminf over smooth words of the density of 2s exceeds 1/2 − 0.00008; one-sided, computer-assisted, quoting Rao and Nilsson; the other side follows by complement symmetry), applied to prefixes of K, the ratio P^{j+1}(N)/P^j(N) lies eventually in (1.49992, 1.50008), so ρ(M) ∈ [1.49992, 1.50008]. The nonnegative matrix M has ρ(M) as a real eigenvalue. The spectrum satisfies spec M = spec H ∪ spec(V | im ∂), and the latter lies in {0} ∪ roots of unity (V is a vertex map with spectral radius ≤ 1), while ρ(M) > 1; hence ρ(M) is an eigenvalue of H, and all eigenvalues of H are eigenvalues of M, so bounded by ρ(M). ∎

**Lemma 7 (finite certificate).** No integer matrix of size at most 8 satisfies the conclusions of Lemma 6.

*Proof.* Pad with zero eigenvalues to size 8: the monic characteristic polynomial F of degree 8 has the same traces p_i = tr H^i for i ≥ 1 (the power sums here are traces, unrelated to the factor complexity). Put D = 0.00008, x = 3/2, Q = x + D. For 1 ≤ i ≤ 24,

  1 ≤ p_i ≤ ⌊8 (3/2)^i (1002/1000)⌋,

since (Q/x)^{24} < 1.002. Set u = 256 F(x), v = 256 F′(x). Then u = Σ c_i 3^i 2^{8−i} is an odd integer (only the term i = 8 is odd), so u ≠ 0 and |u| ≥ 1. The polynomial F has a real root R with |R − x| ≤ D, and all other roots have modulus at most 3.001 (Lemma 6); hence |u| ≤ 256·D·(3.001)^7 ≈ 44.9, so |u| ≤ 46 (the program uses 46; 44 also suffices). On the segment from x to R, |F″| ≤ 56·(3.001)^6 (differentiate the product). Taylor's formula gives |v| ≥ 12500|u| − 256·28·D·(3.001)^6 > 12000|u| since |u| ≥ 1.

The program `code/trace.cpp` enumerates all admissible first eight traces by Newton's identities. At degree i, with c₀ = 1, set a = −Σ_{j=1}^{i−1} c_j p_{i−j}. The possible p_i are exactly the integers in the stated range congruent to a mod i, and c_i = (a − p_i)/i. Horner updates compute the scaled value u_k = 2^k F_k(3/2) and derivative v_k at each level. After the two filters (value filter |u| ≤ 46; derivative filter: reject every candidate with |v| ≤ 12000|u|, since the Taylor estimate shows a genuine matrix has |v| > 12000|u|) the remaining traces up to index 24 follow from the characteristic recurrence and are tested against the same trace bounds. All arithmetic is integral, and the loose overflow bound |c_i| ≤ binom(8+i−1, i) 2^i for i ≤ 8 (from Newton's identities and p_i ≤ 8·2^i) keeps all values within signed 64-bit range. The output (see `expected/trace.expected`) shows visited node counts 1, 12, 108, 972, 9720, 116640, 1769760, 34510320, 884817300 at degrees 0–8, 1,808,092 survivors of the value test, 3,799 of the derivative test, and 0 survivors after the trace bounds. In fact all 3,799 derivative survivors die by trace index 10. ∎

**Proof of Theorem B.** Under (II), every n ≥ max(h,3) is a locked length, so by Lemmas 6–7 s(n)+1 ≥ 9, i.e. s(n) ≥ 8. Under (I), Theorem A gives s(n) → ∞. Summing, s(n) ≥ 8 for all large n and p(n) ≥ 8n − O(1). The bound is non-effective in the starting length. ∎

## 5. Controls

* **{1,3}.** The lifting mechanism works, but every run has odd length, so its starting position has the parity of its run index; a length-4 window contains a change, and the symbol after it fixes the parity: there is no mixed-parity input to Lemma 2 (lock holds), and the numerical interval of Lemma 6 fails. This shows that lifting alone cannot prove (I).
* A perturbed rule in which a run can merge with the next block (e.g. alternation 1, 11/2, 21) breaks the identity "derivative of the expansion = input", the two phases no longer give complementary outputs, and the appended-symbol test fails.
* `code/check.py` tabulates, for the rules {1,2}, {1,3} and a perturbation of {1,2}, the numbers of factors, right-special words, factors seen at both parities and lifted words, and tests that every lift of a right-special word with both extensions at a common parity has both continuations (it does for K's rule, fails for the perturbed rule). The data are consistent with the theory and prove nothing about the infinite word.

## 6. A finite lower bound on the lock length (version 2)

Write c(i) = (i mod 2, P(i) mod 2, P²(i) mod 2, …) for the *parity column* of the cut i (the place after the first i
letters), as in the [reversal-obstruction](../reversal-obstruction/NOTE.md) note; it is Della Corte's parity history.

**Theorem C (computer-assisted).** The factor of K of length 22,701,073 that starts after the cut 3,976,161,060,261 also
starts after the cut 4,304,951,442,142. The first cut is odd and the second even. Hence any lock (II) has length
h ≥ 22,701,074; equivalently, if K is morphic, every lock length is at least 22,701,074.

*Proof of the deduction.* If h ≤ 22,701,073 were a lock length, the length-h prefix of this factor would occur at both
parities. ∎

*How the pair was found, and what is computed.* Two cuts a = 809,110 and a′ = 876,020 have columns that agree in bits 0–37
and differ in bit 38, and the letters just after them agree. The 38 shared phase bits make the 38-fold expansions of the
letters around a and a′ coincide letter by letter outward from P³⁸(a) = 3,976,170,414,115 and P³⁸(a′) = 4,304,960,795,996,
until the first expansion that meets different input letters; bit 38 makes these two positions of opposite parity. The
programs compute both columns to bit 39, expand the neighbourhoods to levels 38 and 39, and compare the actual letters of K:
the common factor extends 9,353,854 letters to the left of P³⁸ and 13,347,219 to the right, and the letters just outside
differ on both sides, so it is maximal at this alignment. One level further down the two copies expand to *complementary*
factors (each letter exchanged 1 ↔ 2) of length 34,051,748, contained in a maximal complementary match of 34,051,750
letters.

*Context.* We know of no earlier finite bound on a lock length, explicit factor of K at both parities, or count of the
columns that occur in K. For the Thue–Morse word in base 3/2 every factor occurs at both parities [CERS, Prop. 14]; [CERS]
note that their method does not reach K and that an equidistribution of generalized parities (our columns) would be needed.
Columns are Della Corte's histories of parity [DC, Def. 7]; Shen conjectures that each (letter, column of length k) has
density 2^{−k−1} [S]. The counts below are occurrence-only evidence for these conjectures, not frequency evidence.

**Column counts (data).** Among the cuts 0, …, 2²⁸ − 1, the number of distinct initial segments of length d of the columns
is 2^d for d ≤ 23 (every column of length ≤ 23 occurs), and 16,777,215; 33,543,339; 65,880,475; 116,051,921 for
d = 24, 25, 26, 27. Counting the letter after the cut as well, all 2^{d+1} pairs occur for d ≤ 22. Distinct initial segments
come from distinct columns, so in the notation of the reversal-obstruction note, V ≥ 116,051,921: if K is morphic, it has
at least that many parity columns.

**Verification.** Two independent sets of programs, sharing no code, give the same numbers (`lock/`, run with
`lock/check-lock.sh`; several minutes, about 2 GB):
* `lock/witness.cpp`, `lock/cross.cpp` and `lock/columns.cpp` (with `lock/common.h`): column bits by a table recursion
  and, separately, by direct generation of K to 2·10⁹ followed by tables; naive expansion of the 16 letters around each cut
  to levels 38–39 and letter-by-letter comparison; the column counts. The tables are checked against naive recursion, and
  P^j(i) against direct generation for all i ≤ 876,028.
* `lock/check_witness.cpp` and `lock/verify_inventory.cpp`: a second implementation with the opposite bit convention (the
  witness from the two seed cuts alone; the column counts by a different traversal).

These computations are finite. They do not decide whether K is morphic.

## 7. A rate in the unlocked case (version 3)

*[Added in version 3 and refereed separately.]* Theorem A says that s(n) → ∞ if K is not morphic, and §2(b) gives a power of n when X has finitely many minimal subsystems. The following bound needs no assumption on the minimal subsystems.

**Theorem D.** Suppose that K is not morphic. Then

  s(n) ≥ ⌊log₂((n+2)/3)⌋ + 2 and p(n) > n log₂n − 2.028·n  for every n ≥ 1,  (7.1)

  p(n) ≥ 2.46·n ln n  for all sufficiently large n.  (7.2)

(7.1) uses no computation. (7.2) uses the frequency bound [CH, Proposition 5.1], as Theorem B does, and is not effective in the starting length. (In the same units, n log₂n = 1.4427·n ln n.) All statements are about counting factors; nothing is probabilistic.

Equivalently: a single n ≥ 1 with p(n) ≤ n log₂n − 2.028·n, or arbitrarily large n with p(n) < 2.46·n ln n, would show that K is morphic. Growth above these bounds decides nothing, since a morphic K may have p(n) of order n log n (Appendix A). By Theorem A the hypothesis can be replaced by (I). It would follow from density 1/2 for the 2s (Appendix A), or from the occurrence of every smooth word in K (then an expansion of a given word and the complement of that expansion both occur, so the word itself occurs at both parities).

For a past u and q ∈ {1,2} let F_q(u) be, as in the proof of Lemma 3, the expansion of u into alternating runs whose last complete run has symbol q̄, followed by one letter q.

**Lemma D1 (records).** Every u ∈ R(X) is F_q(u′) for a unique q and a unique u′ ∈ R(X). Iterating gives a sequence c(u) = (q₀, q₁, …), the *record* of u. The map u ↦ c(u) is injective, and the set C of all records satisfies σC ⊆ C, where σ deletes the first digit.

*Proof.* Let q be the last letter of u. The last run of u has length 1 so far, since after a double letter the next letter is forced. Delete it and read the complete runs backwards; this gives u′. The continuation uq completes the current run with length 2, and uq̄ completes it with length 1, so u′ is followed by both letters. Complete runs of a point of X are consecutive letters of K, because K is its own run-length word; so u′ ∈ R(X). Uniqueness is clear, and c(u′) = σc(u). If c(u) = c(v), then u and v have the same last letter, and agreement of u′ and v′ on their last j letters gives agreement of u and v on at least j + 1. The same holds at every level, so u and v agree on arbitrarily many letters, and u = v. ∎

**Lemma D2 (reading length).** The last L_k = 3·2^{k−1} − 2 letters of u determine q₀, …, q_{k−1}. For every β > 1.50008 the same holds with some length L_k ≤ C_β β^k.

*Proof.* L₁ = 1. For k digits it is enough to read the last letter, the L_{k−1} complete runs before it, and one delimiter. So one may take L_k = 2 + S(L_{k−1}), where S(m) is any upper bound for the sum of a factor of length m. With S(m) = 2m this is L_k = 2L_{k−1} + 2, which gives the first claim. By [CH, Proposition 5.1], S(m) = β′m is allowed for large m, for any β′ with 1.50008 < β′ < β. ∎

*Proof of Theorem D.* By Theorem A, R(X) is infinite, so C is infinite by Lemma D1. Let p_C(k) be the number of k-digit prefixes of records; p_C(0) = 1. If p_C(k+1) = p_C(k) for some k, then the first k digits of a record determine the next one. Since σC ⊆ C, the same rule applies after every shift, so the first k digits determine the whole record and C is finite, a contradiction. (This is the argument of Morse and Hedlund.) Hence p_C(k) ≥ k + 1 for every k.

Let n ≥ L_k. By Lemma D2, branching pasts whose records have different k-digit prefixes have different suffixes of length n. These suffixes are right special in K, so s(n) ≥ p_C(k) ≥ k + 1. For n ≥ 1 the first form of L_k allows k = ⌊log₂((n+2)/3)⌋ + 1, which gives the first half of (7.1), and so s(n) > log₂(n+2) + 1 − log₂3 > log₂(n+2) − 0.585; this also holds for n = 0, where s(0) = 1. Since p(n) = 1 + Σ_{m<n} s(m) and log₂((n+1)!) ≥ (n ln n − n)/ln 2, we get p(n) > n log₂n − (1/ln 2 + 0.585)n, and 1/ln 2 + 0.585 < 2.028.

For (7.2) take the largest k with C_β β^k ≤ n. Then s(n) ≥ ln n/ln β − O_β(1) for every large n, and summation gives p(n) ≥ n ln n/ln β − O_β(n). Since 1/ln 1.50008 = 2.46597…, some β > 1.50008 has 1/ln β > 2.46. ∎

*Scope.* If X has finitely many minimal subsystems, §2(b) already gives a larger bound, so Theorem D is new only when there are infinitely many. The theorem does not exclude a lock. *Where K is used:* that K is its own run-length word enters in Lemma D1 (u′ lies in the same hull) and in Theorem A. For the corresponding word over {1,3}, which is morphic and has a built-in lock, R(X) is finite, and the proof stops there. We know no earlier superlinear bound for K; a short literature search found none. A counting argument of the same kind, for a hypothetical proper subsystem, is in our note on [the zero-one law](../dekking-zero-one/NOTE.md), Theorem 29(e).

## Appendix A. Consequences of a parity lock

> Not in the refereed version: the incidence-matrix formulation L_k = 1ᵀA^k e in (iii) and the remark that a lock of K is a lock of κ are written out here; in the sources they are implicit. The statements and proofs of (ii) and (iii) are those of the refereed project notes. These additions were checked by a separate blind referee, with repairs applied.

In this appendix assume (II) with lock length h. Part (i) is [CH]'s construction (Section 3 above); parts (ii)–(iii) are consequences.

**(ii) Complexity.** p_K(m) = O(m^{1.00027}) and p_K(m) = O(m log m).

*Proof.* Since every window of length ≥ h is locked, the level-j window of length h+1 of any start x is Ψ^j(K(x,x+h+1]) with Ψ(v) = E_{φ(v)}(v) deterministic. The level-j atoms partition the positions, so every length-m factor lies inside such a window at an offset in its first atom, provided every level-j length-h window has length ≥ m. Hence p_K(m) ≤ p_K(h+1)·max_x |atom_j(x)|. Using the frequency bound of [CH, Prop. 5.1] (liminf of the density of 2s in smooth words > 1/2 − 0.00008, and by complement symmetry limsup < 1/2 + 0.00008; computer-assisted, quoting Rao and Nilsson): for some δ < 0.00008 and L₀, every factor of length ≥ L₀ has density of 2s in (1/2 − δ, 1/2 + δ). Take h ≥ L₀ (allowed since a lock propagates upward). Windows grow by a factor ≥ 1.5 − δ per level; atoms satisfy a_{j+1} ≤ 2a_j always and a_{j+1} ≤ (1.5+δ)a_j once a_j ≥ L₀, so a_j ≤ 2L₀(1.5+δ)^j. Hence p_K(m) = O(m^{1+γ}) with γ = log(1.5+δ)/log(1.5−δ) − 1 = 2.631·10⁻⁴ at δ = 0.00008. (With Chvátal's δ = 0.00084 one gets 1.00277.)

For O(m log m): y = σ^ω(b₀) is a pure morphic word (with σ the block substitution above) and p_y(m) = p_κ(m+h−1) ≤ p_K(m+h−1) = O(m^{1.00027}). By Pansiot's classification [P], as restated in [D, p. 1] and [L, p. 2], the factor complexity of a pure morphic word is one of O(1), Θ(n), Θ(n log log n), Θ(n log n), Θ(n²); the exponent 1.00027 excludes Θ(n²), so p_y = O(m log m); since K is a coding of y (up to its first letter), p_K(m) ≤ p_κ(m) + 1 ≤ p_y(m) + 1 = O(m log m). ∎

**(iii) Density.** Under (II) the prefix density of 2s in K does not converge to any rational number; in particular, if the density exists and is rational (e.g. 1/2), then (I) holds, so K is not morphic.

*Proof.* Let L_k = |σ^k(b₀)|, so L_{k+1} = L_k + #₂(κ[0,L_k)) and L_{k+1}/L_k = 1 + ρ_k with ρ_k the density of 2s in the prefix of length L_k. Since σ is a nonerasing substitution on a finite alphabet, L_k = 1ᵀA^k e, where b₀ = ⟨κ[0,h)⟩, A is the incidence matrix of σ on the set of length-h windows of κ (A_{uv} = number of occurrences of u in σ(v)) and e is the unit vector of b₀; L_k is strictly increasing because κ₀ = 2, and L_k > 0 for all k. Suppose the prefix density converges to ρ. The prefix densities of K and κ differ by O(1/n), and ρ_k → ρ because L_k → ∞. Then L_{k+1}/L_k → 1+ρ. Lemma: if A ∈ ℤ_{≥0}^{N×N}, y, c ∈ ℤ_{≥0}^N and u_j = yᵀA^j c > 0 for all j, and u_{j+1}/u_j → L, then L is an eigenvalue of A, hence an algebraic integer. Proof: F(z) = Σ u_j z^j = yᵀ adj(I − zA) c / det(I − zA) (Cramer), and det(I − zA) = z^N χ_A(1/z). The ratio limit gives radius of convergence 1/L (Cauchy–Hadamard). By the Vivanti–Pringsheim theorem (nonnegative coefficients; see [FS, Thm IV.6]) z = 1/L is a singularity of F; F is rational, so it is a pole, so det(I − A/L) = 0 and L is an eigenvalue of A. So 1+ρ is an algebraic integer; if ρ were rational, 1+ρ would be a rational integer, impossible because K has no run of length 3, so ρ ∈ [1/3, 2/3]. ∎

(More generally, define Λ = limsup L_k^{1/k}; by the same theorem Λ is an eigenvalue of A, hence an algebraic integer, and under (II) the density of 2s along (L_k) has no rational limit.)

## Appendix B. A Toeplitz tail forces a lock (version 4)

*[Added in version 4. The proof was refereed blind by a separate referee, who found every step correct and asked for step 0 to be written out.]*

A sequence x₀x₁… is *Toeplitz* if every position n has a period: some p ≥ 1 with x_{n+kp} = x_n for all k ≥ 0. Such sequences are built by filling in periodic patterns one after the other.

**Theorem E.** If some tail of K is a Toeplitz sequence, then (II) holds, so K is morphic.

Consequently no tail of K is Toeplitz if the 2s have density 1/2 (Appendix A), or if every smooth word occurs in K (§7). We do not know whether a morphic K could have a Toeplitz tail; this is a case of a question on substitutions left open in [DG, §4]. Every statement in the proof holds for all positions; no frequencies are used.

*Proof.* In this proof positions start at 0: K = K₀K₁…, P(n) = K₀ + … + K_{n−1}. So run n starts at P(n) and has letter 1 if n is even, 2 if n is odd. Let the tail from position n₀ be Toeplitz. All positions below are ≥ n₀, and "class mod p" means the part of a residue class in [n₀, ∞).

*Step 0 (periods work in both directions).* If n has period p, then K is constant on the class of n mod p. Suppose that n − jp ≥ n₀ carries another letter and has period q. Then n − jp + kpq carries that other letter for all k ≥ 0, but it carries K_n as soon as kq ≥ j, a contradiction.

*Step 1 (reading residues).* For p ≥ 1 let S_p be the word on ℤ/p that shows the letter of each class on which K is constant, and * elsewhere. If p′ is the least period of S_p, then p′ divides p, every class mod p′ that contains a constant class mod p is constant, and S_{p′} has least period p′. Call p *essential* if p is the least period of S_p. So every position has an essential period. *Claim:* if p is essential, there is L such that K[i, i+L) = K[j, j+L) implies i ≡ j (mod p).

Let 0 < r < p. Some class a has S_p(a) = c, a letter, and S_p(a + r) ≠ c. Otherwise the shift by r would map the set of classes showing c into itself, hence onto itself, for both letters c, and r would be a period of S_p. So K_m ≠ c for some m ≡ a + r (mod p). Let q be a period of m. By step 0, K ≠ c on the class of m mod lcm(p, q). Let L be the largest of these p − 1 numbers lcm(p, q). If j − i ≡ r (mod p), the window at j contains a position t in the class of m mod lcm(p, q), where K_t ≠ c; the corresponding position i + (t − j) of the window at i lies in the class a, where K = c. So the windows differ.

*Step 2 (even periods).* If some even p is essential, equal windows of length L in the tail start at positions of equal parity. Then equal windows of length L + n₀ anywhere in K start at positions of equal parity, which is (II). From now on assume that every essential period is odd. The least common multiple of essential periods of the positions of a finite window is then an odd π with the property that the window recurs at distance π.

*Step 3 (odd periods are impossible).* Fix n₁ ≥ n₀. Let p be an essential period of the position P(n₁) ≥ n₁, let L be as in step 1, and put U_n = K[n, n+L).
- If U_n = U_m and n ≡ m (mod 2), then runs n, …, n+L−1 and runs m, …, m+L−1 have the same lengths and the same letters. So K agrees on L letters from P(n) and from P(m), and P(n) ≡ P(m) (mod p).
- Call m a *partner* of n if U_m = U_n and m ≢ n (mod 2). Partners exist by step 2, and any two partners of n have equal parity. So c(n) := P(m) − P(n) mod p does not depend on the partner m.
- Let π be an odd recurrence distance of the window K[n, n+L], which has L + 1 letters. Then n + π is a partner of n, n + 1 + π is a partner of n + 1, and K_{n+π} = K_n. So c(n+1) = c(n), and c is constant.
- If m is a partner of n, then n is a partner of m, so c = −c. As p is odd, c = 0.

Now take n = n₁ and a partner n₁ + π. Then P(n₁ + π) ≡ P(n₁) (mod p), and p is a period of the position P(n₁), so K has the same letter at both positions. But these are the first letters of runs n₁ and n₁ + π, which have opposite letters because π is odd. This contradiction shows that some essential period is even, and step 2 gives (II). By Theorem A, K is morphic. ∎

## References

* [CH] J. Cassaigne, R. Henry, *The complexity of smooth words over binary alphabets*, arXiv:2603.10733 (preprint; version v6, Nov. 2026). Cited: Theorem 1.40, its proof (p. 22), Proposition 5.1 (p. 21).
* [CH2] J. Cassaigne, R. Henry, *Smooth sequences over two letters of same parity*, arXiv:2611.38850 (preprint). Prop. 1.32, Lemma 2.14 treat the same-parity alphabets, where a lock is automatic.
* [BKK] J. Byszewski, J. Konieczny, E. Krawczyk, *Substitutive systems and a finitary version of Cobham's theorem*, arXiv:1908.11244 (preprint). Proposition 2.2, Corollary 2.3.
* [CLR] É. Charlier, J. Leroy, M. Rigo, *Asymptotic properties of free monoid morphisms*, Linear Algebra Appl. 500 (2016), 119–148; arXiv:1507.00206 (Cobham's normal form). See also M.-P. Béal, D. Perrin, A. Restivo, *Decidable problems in substitution shifts*, arXiv:2112.14499.
* [DG] F. Durand, V. Goyheneche, *Decidability, arithmetic subsequences and eigenvalues of morphic subshifts*, Bull. Belg. Math. Soc. Simon Stevin 26 (2019); arXiv:1811.03942. The question after Proposition 16.
* [P] J.-J. Pansiot, *Complexité des facteurs des mots infinis engendrés par morphismes itérés*, ICALP 1984, Lecture Notes in Computer Science 172, Springer, pp. 380–389.
* [D] R. Devyatov, *On subword complexity of morphic sequences*, arXiv:1502.02310 (restates Pansiot's five complexity classes, p. 1).
* [L] A. Hilion, G. Levitt, *A Pansiot-type subword complexity theorem for automorphisms of free groups*, arXiv:2208.00676 (same classes, p. 2).
* [FS] P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009, Theorem IV.6.
* J. Nilsson, *Letter frequencies in the Kolakoski sequence*, Acta Phys. Polon. A 126 (2014), 549–552; M. Rao (2012), web page on the Kolakoski sequence (the sources of the frequency band quoted in [CH, Prop. 5.1]).
* V. Chvátal, *Notes on the Kolakoski sequence*, DIMACS Technical Report 93-84, 1993.
* [CERS] J. Cassaigne, B. Espinoza, M. Rigo, M. Stipulanti, *Symbols frequencies in the Thue–Morse word in base 3/2 and related conjectures*, arXiv:2602.21895 (preprint). Proposition 14 and the closing remarks.
* [DC] A. Della Corte, *Kolakoski sequence: links between recurrence, symmetry and limit density*, arXiv:2002.08306. Definition 7, Conjecture 2.
* [S] B. Shen, *A uniformness conjecture of the Kolakoski sequence, graph connectivity, and correlations*, arXiv:1703.00180.
* F. M. Dekking, M. Keane, *Two-block substitutions and morphic words*, Adv. Appl. Math. 148 (2023), 102536 (arXiv:2202.13548); states that morphicity of K is open.
