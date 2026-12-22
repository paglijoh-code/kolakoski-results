# A literal three-letter self-reader with a measurable but nowhere-continuous parity lock

**Author:** Johnny Paglino

**Abstract.** We construct a computable one-sided word X over the alphabet {5, 10, 15} that reads itself exactly: the lengths of its maximal runs, in order, are the letters of X itself (DX = X). It has bounded powers and zero topological entropy, and its letter lengths have mixed parity. Every limit law of its prefixes, and every limit law of its rows, has a measurable parity lock: a measurable sign that changes under every shift. Yet on almost every ergodic component every occurring finite word occurs at both parities along a typical trajectory, so the lock has no continuous representative on that support.

The example is a **control**. For self-reading sequences such as the Kolakoski sequence K over {1, 2}, one may hope that a measurable parity lock forces a continuous one (a finite word that pins parity). Theorem D shows that exact self-reading, mixed parity, bounded powers and zero entropy together do *not* force this. A proof of such a rigidity statement for K must use more, for instance that K has two letters, so that the colour of each run is forced by the previous one.

**Status.** Version 1.1. Every result is proved here. The proof was refereed blind by an independent referee, who found no wrong step; the referee asked that the level-by-level induction of §4 be written out, and it is (marked below as not in the refereed version). The code in `code/` checks the algebra of the construction on finite pieces; the statements about limit laws are proved, not computed.

**Disclosure.** Developed with the assistance of AI research tools; all proofs were checked by independent blind review and all computations rerun.

**Prior art. The phenomenon is known; the literal self-reader is the new part.**
- **Measurable but not continuous eigenvalues** occur in zero-entropy, even linearly recurrent, Cantor minimal systems. Bressaud, Durand and Maass give a linearly recurrent system with a nontrivial Kronecker factor and trivial maximal equicontinuous factor [BDM1], and show that for Toeplitz-type systems of finite rank all measurable eigenvalues are rational [BDM2, Theorem 28] but need not be continuous: the example of rank three that closes [BDM2, §7] has the measurable, non-continuous eigenvalue −1. Durand, Frank and Maass characterise such measurable rational non-continuous eigenvalues [DFM]. A parity lock is a measurable eigenfunction for the eigenvalue −1, so "measurable lock, no continuous lock, bounded powers, zero entropy" is known; "no parity marker" is the support form of the same thing.
- **Self-reading with external choices.** Self-reading (Kolakoski-type) sequences whose letters are chosen by an auxiliary sequence were studied by Boisson, Jamet and Marcovici [BJM] (i.i.d. or Markov choices) and by Akiyama, Jamet, Marcovici and Trân-Công [AJM] (choices directed by periodic sequences). Sing [Si] discusses Kolakoski-type sequences over three letters; OEIS A108103 [OE] is a {1, 2, 3} Kolakoski-type fixed point with a cyclic colour order. Alphabets of a single parity (such as {1, 3}) carry a built-in continuous lock. Jamet, Marcovici, Poirier and de la Rue ask whether the smooth-sequence systems over {1, 3} can have nontrivial measurable eigenfunctions [JMPR, §5.3, Problem 3].
- **New, to our knowledge:** a literal self-reader (DX = X) of mixed parity whose row limits carry a measurable but nowhere-continuous parity lock.

---

## 0. Definitions

**Run reading.** For a one-sided word X = X₀X₁X₂… over positive integers whose adjacent letters may repeat, DX is the word of lengths of its maximal runs. X is a *self-reader* if DX = X literally. Write P(i) = Σ_{j<i} X_j (zero-based indices), so that the i-th run of X occupies [P(i), P(i+1)) when consecutive runs carry different letters. Rows are I_j = [u_j, u_{j+1}) with u_j = P^j(2); exact self-reading maps the runs of row I_j one-to-one to the positions of row I_{j−1}.

**Limit laws.** A *prefix limit* is a weak limit of the empirical laws of X seen from a uniform position of [0, M), M → ∞; a *row limit* is the same for uniform positions of I_j, j → ∞. Both are shift-invariant probability measures on two-sided sequences. S is the shift. For an invariant law μ, Dμ is the run-start Palm law (condition on a run start at the origin, normalise) projected to the run lengths. Exact self-reading maps row limits to row limits under D.

**Locks and markers.** A *(parity) lock* of an invariant law μ is a measurable f with values ±1 and f∘S = −f μ-a.s.; equivalently −1 is an eigenvalue. A *parity marker* of a subshift Y is a word that occurs in Y and such that any two of its occurrences in the same point of Y are at even displacement. If an invariant law has a continuous lock on its support, the finite window deciding the lock contains a parity marker; so a support with no parity marker carries no continuous lock.

**Theorem D.** There is a computable word X over {5, 10, 15} with DX = X literally. It has bounded powers (no twentieth powers) and zero topological entropy: log p_X(n) = O(log²(n + 1)), where p_X is the factor complexity. Every prefix limit and every row limit along u_j = P^j(2) has a measurable parity lock. On almost every ergodic component, every finite word of positive probability occurs at both parities on a typical trajectory. In particular the lock has no continuous representative on that support; on every cylinder of positive measure it takes both values with positive probability, so no version of it is continuous at any point of the support.

**Scope.** The alphabet size three is deliberate. All letters are multiples of five, the run colour has a free choice at one class of indices, and the factor complexity is more than polynomial (§5). For K, with two colours, the next run colour is forced, and K has polynomial complexity. The example therefore does not decide rigidity for K. It rules out deriving a continuous lock from exact self-reading, mixed parity, bounded powers and zero entropy alone.

## 1. A supply of low-complexity marks

Start with V₀ = 0. With M_j = 2^{j+8} put

  V_{j+1} = V_j^{M_j} (V_j 0)^{M_j} \overline{V_j} (01)^{j+1},  l_j = |V_j|,

where \overline{V} is the binary complement. Let θ be the weak limit of the uniform cyclic readings of V_j (j → ∞).

**Existence and support.** For a fixed word length k, all but O(k/l_j + 1/M_j) of the positions of V_{j+1} lie in unflipped copies of V_j away from joins. This bound is summable in j, so all cylinder probabilities converge. Each factor of V_j has positive limiting frequency: the contribution of whole unflipped copies persists with the factor Π_{i≥j} 2M_i l_i / l_{i+1}, which is positive because the deficits are summable. A cyclic factor of fixed length appears in a later ordinary copy, since V_j² occurs. Thus the language of θ is closed under complement and contains arbitrarily long alternating pieces. The mean p = θ[1] satisfies 0 < p < 1/2: V₁ has length 771 and two ones, and at step j ≥ 1 the only possible increases of the fraction of ones come from the flipped copy and the alternating tail, adding at most (l_j + 2j + 2)/(2M_j l_j) ≤ 1/M_j.

**Ergodicity.** In a cyclic V_N, N > j, the fraction of positions outside whole unflipped V_j copies of its hierarchical decomposition is at most Σ_{i≥j} (1 − 2M_i l_i / l_{i+1}) = o_j(1), uniformly in N. For a fixed cylinder, average over l_j steps from a random start. The expected fraction outside such copies has the same bound. The averaging interval meets at most two partial copies; to see that their internal biases cannot hurt, use whole unflipped V_{j−1} copies instead (the same o(1) bound): the two partial copies then cost at most 2l_{j−1}/l_j, and inside each complete V_{j−1} copy the cylinder average agrees with its cyclic frequency up to O(k/l_{j−1}). Let N → ∞, then j → ∞: the averages tend in L¹ to the constant cylinder mean, so θ is ergodic.

**Weak mixing.** For each collar radius R, a proportion of positions bounded below by an absolute constant, for all large j, has matching radius-R collars at displacement l_j (from the first string of repetitions V_j^{M_j}), and likewise at displacement l_j + 1 (from the second string (V_j 0)^{M_j}). These proportions persist in θ by the whole-copy estimate at j + 1. If f is an eigenfunction of modulus one with eigenvalue λ, approximate it in L² by a collar function within ε. On the matching event the two approximants agree, so (probability of the event)·|λ^d − 1|² ≤ 4ε² for d = l_j and d = l_j + 1. Hence both powers tend to 1 and λ = 1; by ergodicity f is constant. An ergodic system without nonconstant eigenfunctions is weakly mixing, so its product with any ergodic probability system is ergodic. (One proof: a nonconstant invariant function of the product, after centring, is a Hilbert–Schmidt intertwiner between the mean-zero spaces; its nonzero positive compact square would give a finite-dimensional invariant subspace and an eigenfunction.)

**Complexity.** Fix n and choose m with l_{m−1} < n ≤ l_m; then l_m = O(n²). Decompose longer words V_j into V_m or \overline{V_m} blocks and intervening spacers. By induction, each spacer is a stack of the successive final alternating strings of levels m + 1, …, j, with orientations changing at each step, possibly globally complemented and optionally followed by one bit (empty stacks allowed): every higher word begins with a block and its last full lower word is complemented. A trailing spacer obeys the same rule. After truncating alternating pieces longer than 2n to length 2n, the initial part of a stack has length O(n²); windows lying among the longer pieces meet at most one join and have O(n) possibilities. So prefixes, suffixes and internal windows of a stack, of length at most n, have polynomially many possibilities, even for unbounded j. A length-n interval meets at most two length-l_m blocks; choosing offsets, block signs and spacer fragments gives a polynomial bound on the number of length-n factors, also for cyclic windows (via V_j²). In particular θ has zero entropy.

## 2. The self-reader

Use zero-based indices. The i-th run of X consists of X_i copies of the letter a(i mod 5, Y_i), where

  a(0,0) = 5, a(0,1) = 15, a(1,y) = 10, a(2,y) = 5, a(3,y) = 15, a(4,y) = 10,  Y_i = (i mod 2) XOR Z_i,

and Z is the mark sequence of §3, with Z₀ = 0. Write the first run (five 5s) and proceed. Adjacent runs always carry different letters, so runs never merge and DX = X literally. The written length P(i) is at least 5i, so the construction never reads a letter it has not yet written.

The colours of a two-sided sequence of runs reveal their indices modulo 5: the runs of colour 10 are exactly classes 1 and 4, and the gaps to the next 10-run are 3 and 2 respectively. At class 0 the colour reveals Y_i.

## 3. Choosing the marks

We need Z to have asymptotic law θ, independently of the local source and of i mod 10. The following deterministic rule suffices.

Partition the indices after 0 into blocks [s², (s+1)²), s ≥ 1. Enumerate all pairs of cylinders

  A_i = indicator of a specified centred finite window of X at i together with a specified residue i mod 10,
  B_i = indicator of a specified nonempty binary string beginning at i in Z.

Order them by increasing (source radius + mark-word length), then radius, source word in numerical order, residue, and mark word in lexicographic order. At block s, activate tests 1, …, s, with zero cumulative error for newly activated tests. Use zero contributions where the source collar is not yet written at the block start or the B-window would leave the block; at fixed radius the first omission stops for large s, since P(s²) ≥ 5s². Choose a length-(2s + 1) cyclic factor of the first V_j of sufficient length that minimises

  Σ_{t≤s} 2^{−t} (S_t + Δ_t)²,  Δ_t = Σ_{eligible i} A_i (B_i − p_{j,t}),

where p_{j,t} is the cyclic frequency in V_j of the t-th mark string and S_t is the sum of the earlier increments (earlier frequencies are not recomputed). Break ties lexicographically, update S_t, and emit the block of runs with the chosen bits. All choices use finite rational arithmetic.

Under a uniform cyclic start every Δ_t has mean zero and absolute value at most 2s + 1, and eligibility does not depend on the choice. So the minimal potential increases by at most (2s + 1)² per block. For each fixed test the cumulative error through N indices is O_t(N^{3/4}); a partial final block and the omitted seams cost O_t(√N). Replacing cyclic means by θ-means costs o(N). Hence every limit on index intervals [a, b) with b − a ≥ cb (c > 0 fixed, b → ∞) of the law of (source window, residue mod 10, mark string) is

  (base law of (source X, residue mod 10)) × θ.                    (3.1)

Forward mark cylinders suffice, by shifting the test and enlarging the source window. This covers prefixes and rows, since P(i) ≥ 5i; each complete earlier row used as a source has the same form, and for prefix limits one discards at most one partial run per fixed derivative. The property also holds on almost every ergodic component: decompose the base and use that θ is weakly mixing, so each product of a base component with θ is ergodic; then use uniqueness of the ergodic decomposition.

**Complexity of X.** The chosen mark sequence has polynomial complexity: a length-n word starting before block n has O(n²) possible positions, and after that it crosses at most one seam between legal words, so §1 bounds it (including the parity XOR). A length-n factor of X is described by a starting run offset, the class, and aligned source and mark words of length at most ⌊n/5⌋ + 2. Hence log p_X(n) ≤ log p_X(⌊n/5⌋ + 2) + O(log(n + 1)), which gives O(log²(n + 1)) and zero topological entropy.

## 4. The measurable sign, and no finite marker

**Components across levels.** In a limit law, the run-start law of the terminal word is the projection of the earlier marked law by the run emission rule; this follows by counting complete runs. The component correspondence is legitimate: inducing on run starts reweights by a start intensity between 1/15 and 1/5, inducing an ergodic law gives an ergodic law, and the image of each ergodic marked source is ergodic for the return map. Use a common subsequence for every fixed derivative and keep the residue labels; countably many full-probability properties then hold simultaneously along almost every chain of components. In the joint marked source system one may keep, as extra base coordinates, any finite number of earlier ancestor windows determined from x; no vertical independence is needed. In (3.1) the residue modulo 10 distinguishes the two possible parity classes over a fixed class modulo 5.

**Run-index parity.** From a run start, read forward to the next class-0 run and then use every tenth run. The observed bits Y have limiting mean p or 1 − p according to the parity of that class-0 index, by ergodicity of θ under the tenth power of the shift (θ is weakly mixing). Since p < 1/2, the run-index parity is recovered almost surely.

**Site parity.** Write b = (1, 2, 1, 3, 2) and q(i) = P²(i) mod 2. Since a(j, y) ≡ b_j (mod 2) and every run length is a multiple of five,

  q(i) = Σ_{j<i} X_j b_{j mod 5} mod 2,  q(P(i)) = q(i).              (4.1)

Indeed, the increment of q(P(i)) over run k is the parity of its constant letter times (X_k/5)·Σb, with Σb = 9 odd and letter parity b_{k mod 5}. So P³ ≡ P² (mod 2), and χ(i) = P(i) − i mod 2 vanishes at every depth-two boundary P²(k). Depth-two boundaries are locally visible (they are the run boundaries where the two adjacent run lengths differ), with gaps at most 15² = 225, so a bounded collar determines χ by parsing back to the preceding such boundary and summing the increments X_j − 1. At a terminal site of offset d in the run emitted by i, the parity of the site is

  i mod 2 + χ(i) + d mod 2.                                      (4.2)

The local correction is evaluated on the source recovered by run parsing. So (4.2) recovers the actual residue modulo two in the joint limit law, and this sign flips under the shift: it is a lock. The argument applies at every derivative. Also q is measurable from source and residue: at the preceding run start g, q(g) ≡ P(g) ≡ g + χ(g) by (4.1); then integrate the visible increments in (4.1). In particular the residue in (3.1) is determined almost surely by the base word alone: its part modulo 5 is the offset from a run start, and its parity follows from (4.2) one level earlier. This justifies carrying the actual residues, including q, across levels of the component decomposition. So the lock is a measurable function of the point alone, almost surely in every prefix or row limit.

**The support fact.** Given the source and residue, the allowed finite mark strings have the same support at either parity, because θ has complement-closed support; their probabilities may differ. The same holds for the bits used by the rule only. So any previously allowed finite choice of colours can be reimposed, with positive probability, over a source event of positive probability at the same start class. By (3.1) and the component correspondence this holds at every link of a component chain.

**Both values of q occur.** For each letter and each site class modulo 5, both q-values occur with positive probability, on every component of the full-measure set above.
- Every class occurs in every complete run, since run lengths are positive multiples of five. Letter 10 occurs with positive probability, since two of the five run classes force it. So, in the source, class 2 and class 3 each carry 10 with positive probability, and their emitted runs consist of ten copies of 5 and of 15 respectively. For either odd letter and each site class, copies five apart in such a run have opposite q by (4.1) (since 5·Σb = 45 is odd).
- For 10, take two runs with indices k and k + 5, k ≡ 1 (mod 5), where the five source letters starting at k are all odd (possible inside the ten-copy odd runs just found). Both emitted runs have colour 10. Their starting q-values differ, since q(P(k)) = q(k) and the five terms changing q have odd sum. The value of q is constant along each even run, and each run contains all five classes.

**No parity marker.** Let W be a finite word of positive probability on a terminal component. For some n ≥ 2, W lies with positive probability inside a single n-tile (the image of one letter n levels up), since the edge cost is at most (|W| − 1)·5^{−n}. Fix one such finite description: the ancestor letter, its start class, the successive colour choices at the levels below, and the offset. At the top the same letter and class occur with either q-value. The terminal start of the n-tile has parity q(top), because P^n ≡ P² (mod 2) for n ≥ 2 by (4.1). Imposing the specified colour choices level by level (each step has positive probability by the support fact), W occurs at both parities. An ergodic trajectory therefore contains two occurrences of W at odd displacement. This holds for every W, so there is no parity marker on the support and, in particular, no continuous lock.

*The level-by-level induction, written out [not in the refereed version; written out at the referee's request, following the referee's outline].* Fix the description above, with top cut τ at level n. For 0 ≤ k ≤ n let E_k be the event, for the component D^{n−k}ξ at level n − k, that the origin lies in the expansion of a letter with the prescribed (letter, class, q) at the top and that the colour choices at the levels n − 1, …, n − k inside that expansion are the prescribed ones. E₀ has positive probability for either value of q, by the previous paragraph. The colours at level n − k − 1 inside the tile are determined by the class-0 bits Y_i, i ranging over the class-0 indices of the level-(n−k) tile, and Y_i = (i mod 2) XOR Z_i. For these i, i mod 2 is the offset parity (a fixed pattern) plus the constant P^k(τ) mod 2. So the required block of Z is the prescribed block XOR a fixed pattern, possibly globally complemented according to P^k(τ) mod 2; by the support fact both a block and its complement have positive θ-probability. The source window needed at level n − k must cover the whole level-k tile, whose length is at most 15^k, a fixed finite radius. By (3.1) on the component, the mark string is independent of this source window and residue, with law θ, so P(E_{k+1} | E_k) > 0. By induction E_n has positive probability for both values of q(τ), which is the claim.

## 5. Scope checks

**Bounded powers.** Suppose twenty copies of a nonempty word U occur in X, with at most two letters trimmed at each end. If U is constant, the retained length exceeds 15, impossible since runs have length at most 15. Otherwise every cyclic run of the periodic reference occurs as a complete run, of length between 5 and 15. Write its boundaries as g_i, with g₀ ≤ 0 < g₁ and g_s = g₀ + |U|. For the twenty copies of the cycle of run lengths, all but at most two runs at either end have both boundaries strictly inside the retained interval, since g₂ ≥ 6 and g_{20s−1} ≤ 20|U| − 5. Reading those lengths gives in X = DX twenty copies of a period of size s ≤ |U|/5, again trimmed by at most two letters at either end. This infinite descent excludes twentieth powers.

**The complexity is more than polynomial.** At a class-0 start, the visible bits are the fifth-power sample of θ with a deterministic alternating XOR of fixed initial phase; for counting one may drop the XOR, a bijection on each finite block. The fifth-power sample is weakly mixing with a nonconstant one-symbol marginal, so it is not periodic and has at least k + 1 words of length k (otherwise a deterministic finite continuation graph would force periodicity). A block that starts as one letter at class 0 has length at least 5^j after j expansions, and stage j permits at least 5^{j−1} + 1 choices of visible mark blocks for j ≥ 1, each available over every previously constructed block by the support fact. Whole expanded blocks decode uniquely back to their source and the class-0 choices used, because their first and last runs are complete. So there are at least 5^{n(n−1)/2} distinct outputs of length at most 15^n, and by right extendability p_X(15^n) is at least this count divided by 15^n. Thus log p_X(N) is of order log² N.

By contrast, K has polynomial complexity: three consecutive letters of K expand to at least n sites within O(log n) levels (a word of length m ≥ 3 gains at least ⌊m/3⌋ sites per expansion), and a length-n factor of K is determined by its first containing key at that depth, the offset and the next three source letters. A rigidity proof for K may use this difference, or the forced colours.

## 6. Computations

`code/control.py` (standard-library Python 3, about two seconds) checks the algebra of §§1–4 on finite pieces:
- the mark words: (|V₁|, #ones) = (771, 2) and (|V₂|, #ones) = (790791, 2819);
- for all 2^14 choices of the fourteen colour bits after the first (the rest zero, 256 runs): the runs are maximal with the prescribed lengths and letters, and P³(i) ≡ P²(i) (mod 2) at all 98,304 cuts where it can be evaluated;
- the greedy mark rule of §3 for 64 blocks with V₁ as cyclic approximant (4,225 runs, 42,275 sites): the potential bound (2s + 1)² per block after every choice, and the 40 cut identities that can be evaluated.

These test the construction and the identity (4.1); the statements about ergodic components are proved in §4.

## References

- [AJM] S. Akiyama, D. Jamet, I. Marcovici, M.-L. Trân-Công, *Self-descriptive sequences directed by two periodic sequences*, EPTCS 403 (2024), 18–22; arXiv:2406.16391.
- [BDM1] X. Bressaud, F. Durand, A. Maass, *Necessary and sufficient conditions to be an eigenvalue for linearly recurrent dynamical Cantor systems*, J. London Math. Soc. 72 (2005), 799–816; arXiv:0801.4619. Theorem 1, and the example of a linearly recurrent system with nontrivial Kronecker factor and trivial maximal equicontinuous factor.
- [BDM2] X. Bressaud, F. Durand, A. Maass, *Eigenvalues of finite rank Bratteli–Vershik dynamical systems*, arXiv:1208.3348 (preprint). Theorems 25 and 28.
- [BJM] C. Boisson, D. Jamet, I. Marcovici, *On a probabilistic extension of the Oldenburger–Kolakoski sequence*, RAIRO Theor. Inform. Appl. (2024); arXiv:2301.01116.
- [DFM] F. Durand, A. Frank, A. Maass, *Eigenvalues of Toeplitz minimal systems of finite topological rank*, Ergodic Theory Dynam. Systems 35 (2015), 2499–2528; arXiv:1507.06879. See also F. Durand, A. Frank, A. Maass, *Eigenvalues of minimal Cantor systems*, J. Eur. Math. Soc. 21 (2019).
- [JMPR] D. Jamet, I. Marcovici, L. Poirier, T. de la Rue, *Frequency of patterns in smooth sequences over the alphabet {1, 3}*, arXiv:2604.11387 (preprint). §5.3, Problem 3.
- [OE] OEIS Foundation, *The On-Line Encyclopedia of Integer Sequences*, sequence A108103.
- [Si] B. Sing, *More Kolakoski sequences*, Integers 11B (2011), Proceedings of the Leiden Numeration Conference 2010; arXiv:1009.4061.
