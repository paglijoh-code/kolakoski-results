# A barrier for the Kolakoski balance problem: uniform balance of smooth words is equivalent to balance of approximate self-readers

**Author:** Johnny Paglino

**Abstract.** The Kolakoski sequence K = 1,2,2,1,1,2,1,2,2,1,… is the unique sequence over {1,2} that begins with 1 and is its own run-length sequence. Whether the frequency of the letter 2 in K is 1/2 is open (Keane's conjecture). A natural stronger statement U says that every *smooth* word (a word whose iterated run-length words all stay in {1,2}) is uniformly balanced in the limit. We show that U is equivalent to a seemingly weaker statement Z about *approximate self-readers*: every {1,2}-word whose runs have length at most 2 and which reads itself correctly off a set of positions of density zero has letter mean exactly 3/2. Consequently any proof of balance for K that uses only properties shared by all these words proves U, which is open.

**Status:** Proved; independently refereed (blind); computations rerun; the added Lemma 1 exposition was checked by a separate blind referee, with repairs applied. (The finite computations in `check.sh` are sanity checks of the construction and are not used by the proof.)

**Disclosure:** This result was discovered with AI research tools, directed by the author. The proof was checked by an independent blind AI referee and all computations were rerun.

**Prior art.** The equivalence U ⇔ Z does not appear in the sources we know. U itself is a published conjecture: Cassaigne and Henry conjecture that letter frequencies in smooth words over any even or mixed alphabet are asymptotically 1/2 (arXiv:2603.10733, preprint, Remark 1.37). Over the mixed alphabets {1,b} with b divisible by 8 this is false ([relatives/mixed-alphabets](../../relatives/mixed-alphabets/NOTE.md)); for {1,2}, which is the statement U, it is open. It is implied by Conjecture 1 of Chvátal (e_d = O(1.46157^d), *Notes on the Kolakoski sequence*, DIMACS Technical Report 93-84, 1993, p. 8), which is a stronger statement, and by Dekking's conjectural unique ergodicity of the Kolakoski shift. *(Corrected in version 2: version 1 called U "Chvátal's uniform-balance problem".)* Frequency bounds 1/2 ± 0.00008 for long smooth words are quoted in Cassaigne–Henry (arXiv:2603.10733, preprint, Prop. 5.1) from M. Nilsson (2014) and M. Rao (2012); this note does not use them.

---

## 0. Conventions

Words and sequences are over {1,2}. The *run-length word* ΔW of a finite or infinite word W is the list of lengths of its maximal runs of equal letters, read from the start. K satisfies ΔK = K. A *smooth word* is a finite word W such that W, ΔW, Δ²W, … (taking, for finite words, only complete runs when needed; see below) all have runs of length at most 2. We use smoothness only through the following subshift.

Let **X** ⊂ {1,2}^ℤ be the set of bi-infinite words x such that every iterated run-length word is again a bi-infinite word over {1,2} (so all runs of x, of Δx, of Δ²x, … have length 1 or 2). X is compact and shift invariant (S denotes the shift). For an S-invariant Borel probability measure μ write b(μ) = ∫ x₀ dμ for its mean letter; let inv(X) be the set of invariant probability measures supported on X. Put λ = 3/2.

The two statements:

* **U.** b(μ) = 3/2 for every μ ∈ inv(X). By compactness this is equivalent to: the letter means of long factors of X tend uniformly to 3/2.
* **Z.** Every infinite word W ∈ {1,2}^ℕ whose runs have length at most 2 and which satisfies
  \#{ i ≤ N : (ΔW)_i ≠ W_i } = o(N)    (1)
  has prefix means (W₀+…+W_{N−1})/N → 3/2.
  Here ΔW is the literal run-length word of W (no insertions, deletions or index shifts are allowed in (1)).

**Theorem.** U and Z are equivalent.

Remark on scope. Z quantifies over *all* words with o(N) defects. The proof shows more precisely that the properties of self-reading that hold for every word of the class (alternation of runs, closure of prefix limits under the derivative D, the domination inequality, existence of preimages, all fixed-order derivative identities on limits) cannot distinguish the class from X. A proof of balance for K that uses only such properties proves U. It does not say anything about arguments that use the exact equality ΔK = K at carefully chosen positions, or that are stable only under sparser edit sets (for instance O(N^{1−δ}) edits); see §5.

## 1. Prefix limits and the derivative

For W as in Z and N ≥ 1 let μ_N be the empirical distribution of the pointed words S^i W' for 0 ≤ i < N, where W' is W with its left end padded arbitrarily to a bi-infinite word; for each fixed cylinder the choice of padding changes μ_N by O(1/N). A *prefix limit* of W is a weak limit of a subsequence of (μ_N); prefix limits are S-invariant. Let V(W) be the set of prefix limits.

For a word W with runs of length ≤ 2, a prefix of length N contains m ≥ N/2 runs and its run-length word is a prefix Y[0,m) of Y = ΔW, up to one letter at the end. If Y differs from W on o(N) sites, then, for each fixed window length, the empirical distributions of Y and W on matching prefix lengths differ by o(1) (each changed site affects boundedly many windows).

**Lemma 1 (closure under D).** Let W be as in Z. Let A be the operator on invariant measures that restricts to the set B = {x₀ ≠ x₋₁} of run starts and reads the sequence of run lengths with the marked run at the origin, and put Dμ = Aμ / μ(B). Then (a) every μ ∈ V(W) has runs of length ≤ 2 and Dμ ∈ V(W); (b) Aμ ≤ μ; (c) every μ ∈ V(W) is the image Dν of some ν ∈ V(W) ; (d) every μ ∈ V(W) belongs to inv(X).

*Proof.* Counting run starts in the prefix of length N_i reads a prefix of Y of length m_i ≈ N_i·μ(B). On words with runs of length ≤ 2 each cylinder of the run-length sequence is a finite union of cylinders of x, so Aμ_{N_i} → Aμ on cylinders; take the padding W′ with runs of length ≤ 2. Since Y and W agree off o(N) sites, A μ_{N_i} = (m_i/N_i) μ_{m_i} + o(1) on cylinders, which gives Dμ = lim μ_{m_i} ∈ V(W), and (b) because counts in the shorter prefix are at most those in the longer. This gives Aμ[w] ≤ μ[w] for every cylinder w on every finite window. Cylinders form a semiring generating the Borel σ-algebra, so μ − Aμ is a nonnegative measure. For (c), let μ = lim μ_{m_i} and put N_i = Y_0+…+Y_{m_i−1}, so that W[0,N_i) has exactly m_i runs; a limit ν of a subsequence of (μ_{N_i}) is in V(W) and Dν = μ. For (d), iterating (a) shows that every iterated run-length word of a μ-typical point has runs of length ≤ 2: by stationarity run starts recur, and a countable union of shifted null sets is null. ∎

> Not in the refereed version: the source cites an earlier in-house proof for the domination inequality Aμ ≤ μ and for closure under D. Here Lemma 1 is written out directly from the counting argument that the source uses for the easy direction and that the referee checked (items on "closure under D, Aμ ≤ μ" and "easy direction"). The only change is that the in-house citation is replaced by this counting argument. No new idea is used, and this exposition of Lemma 1 was checked by a separate blind referee, with repairs applied.

## 2. U ⇒ Z

Let W be as in Z. By Lemma 1(d) all prefix limits lie in inv(X); by U they have mean 3/2. The prefix means of W are integrals against μ_N, so every subsequential limit equals 3/2, so the prefix means converge to 3/2. ∎

## 3. Z ⇒ U (the construction)

We prove the contrapositive: if U fails, we build a word W as in Z with prefix means not converging to 3/2.

### 3.1 Tools

Zero-based indices. For a finite word T let E_c(T), c ∈ {1,2}, be its *alternating run expansion*: the word in which the i-th letter of T gives a run of length T_i, the runs alternate in symbol and the first run has symbol c. E₁(T) and E₂(T) are complements of each other. The words E_c(T) have no run of length > 2 when T ∈ {1,2}^*.

*Basic device.* Construct Y and W with W the alternating run expansion of Y starting with 1, so ΔW = Y exactly. At a stage Y is chosen on [0,r) and W is known on [0,s), where s is the sum of Y[0,r). The *current row* is W[r,s). Choosing Y on [r,s) generates the next row W[s,t), t = s + ΣY[r,s), the expansion of the current row starting with symbol 1+(r mod 2). Always s − r ≤ r.

A designated consecutive segment of the row (the *core*) follows a prescribed history T₀, T₁, … with T_{j+1} = E_{c_j}(T_j), c_j ∈ {1,2} free and 3 ≤ |T₀| ≤ 5. Put the core at the left edge of the row. Overwrite the first few letters of Y there to equal the seed and thereafter copy each core exactly. The core's next image is the desired word provided r has the required parity. Keep one or more *end buffer* sites at the right of each row, filled with ones, the last one optionally changed to 2; this chooses the parity of t, hence the orientation of the row two transitions ahead, and increases the buffer by at most one per step. (The first two parities are free: choose r and the number of 2s in the initial Y prefix.) Each buffer choice fixes exactly one future parity, so there are no conflicts. For j ≥ 1 the word T_j is an expansion, so it has no triples and |T_{j+1}| ≥ |T_j| + ⌊|T_j|/3⌋; for j = 0 we use |T₁| ≥ |T₀|. So cores grow exponentially.

### 3.2 Case A: some infinite history is unbalanced

If some infinite history (T_j) has row means not tending to 3/2, run it forever with only an end buffer. The total mismatch through row j is O((j+1)²) plus a finite initialisation, so (1) holds, also inside rows. Rows grow geometrically (factor ≥ 4/3 − o(1)) so each late row is a positive fraction of the prefix at its end; the means of infinitely many entire rows are separated from 3/2, and prefix means cannot converge to 3/2 (subtract the previous prefix). So Z fails.

### 3.3 Case B: every infinite history is balanced

**Uniform growth.** For every 1 < a < 3/2 there is c_a > 0 such that |T_h| ≥ c_a a^h |T₀| for all seeds of length 3 to 5 and all finite phase strings c₀…c_{h−1}. (2)

*Proof.* For each infinite history some h > 0 satisfies |T_h| ≥ a^h|T₀| (multiply successive length ratios; they tend to 3/2 in the balanced case). This is a finite-prefix condition, so by compactness of the phase space and finiteness of the seeds there is a common bound H on the first such h. To reach a prescribed horizon take such a step whenever at least H steps remain and split the resulting word into consecutive seeds of length 3 to 5; their later images are contiguous subwords with inherited phases, so the argument applies independently to each. With fewer than H steps left use that lengths do not decrease. Induction on the remaining time gives (2) with c_a = a^{−H}. ∎

**Biased finite histories.** If U fails there are histories of arbitrarily large finite length h whose final word has mean separated from 3/2 by a fixed δ > 0. Indeed take μ ∈ inv(X) with b(μ) ≠ 3/2 and decompose the row into h-tiles; on the h-boundary induced system take three consecutive parent letters at once. The expected bottom sum over the three tiles divided by the expected bottom length is the mean of the original law by the return formula (Kac). So some triple has bias in the given direction of at least half the original absolute bias, for each h. A late history may start from a new seed at a cost of at most five errors.

**Making the history occupy almost the whole row.** Fix an epoch of h steps and 0 < ε ≤ 1/8. In a large row, partition the row into: the new core, a one-site separator, the remaining *background*, and a one-site end buffer. Carry these four parts to the next row as their expanded images; repartition only at the next epoch. At each step change up to ⌊εm⌋ occurrences of 2 in the background (m its current size) to 1, from the left (all of them if fewer). This deterministic edit is independent of the starting colour. The separator contains ones with the option of changing one to 2; this changes its image length by one, which can choose the parity of the next background's starting index in Y without changing the next background word. The two expansions of the next background are complements, and the edited input is known by the deterministic rule, so we choose the one with mean at most 3/2 **two steps ahead**. The end buffer independently chooses the parity of t. Each buffer grows by at most one per transition.

For every step j ≥ 2 within the epoch the current background has mean ≤ 3/2. Its next size satisfies m_{j+1} ≤ (3/2 − ε)m_j + 1; if there are too few 2s the next length is m_j, which also works. The first two transitions cost at most a factor 4. Put ρ = 3/2 − ε > 1; then ρ − 1 ≥ 3/8, so

  m_h ≤ (4M₀ + 1/(ρ−1)) ρ^{h−2} ≤ (4M₀+3) ρ^{h−2},  (3)

with M₀ the initial row size. (The additive 1's sum to (ρ^{h−2}−1)/(ρ−1), which is absorbed in this form.) By (2) with a = 3/2 − ε/2 > ρ the final core dominates the background plus the two buffers as h grows at fixed ε and M₀. Choose a sufficiently long biased history so that the final row has absolute bias at least half the guaranteed core bias; this survives the next epoch overwriting its seed.

**Infinite concatenation.** Use ε_e = 1/(8+e) at epoch e. All epoch lengths and phases can be chosen in advance by induction, since at each epoch start the row size is at most the initial size times 2^{(steps so far)}, independently of the phases still to be chosen; (3) is monotone in M₀. Require each epoch to have at least three steps. The two parity choices across a transition of epochs use the single concatenated phase schedule: the first two core orientations of epoch e+1 are fixed by the end buffers of the last two rows of epoch e, and the epoch-(e+1) history is known by then. The first two background orientations of each epoch are uncontrolled (factor ≤ 4, already counted). Choose the initial row large (r large, with a large number of 2s of the required parity).

Row growth: let M be the current row size at within-epoch step i. The W segment has no triples so its sum is ≥ 4M/3 − 1, and the number of edits is at most εM + 2(i+1) + 5. Thus M_{i+1} ≥ (4/3 − 1/8)M_i − 2i − 8 ≥ 1.1 M_i if M₀ ≥ 1000, by induction. The edit fraction in a row is at most ε_e + O((i+1)/M_i) → 0. Summing completed rows and using M ≤ r for the partial row proves (1). By geometric growth every late row is a positive fraction of the ending prefix. The final rows of epochs have absolute bias ≥ δ/2, so the prefix means do not converge to 3/2: Z fails. ∎

This completes the proof of the Theorem.

## 4. What the theorem says

Alternation of runs, the identities Aμ ≤ μ, closure under D, the existence of D-preimages, and all fixed-order derivative identities on limits hold for every word satisfying (1) — in particular for the whole class constructed above. A cancellation argument for K that is valid for every word satisfying (1) and uses only these facts would therefore prove U. The construction is conditional on the failure of U; it does not produce a counterexample to Keane's conjecture. U is open and not believed false, so the theorem is a reduction ("cannot be easier than the uniform statement"), not an impossibility result.

## 5. Limits of the barrier

* The edit density in the construction is at most ε_e + O((i+1)/M_i) with ε_e → 0 at a rate fixed by the construction (the epoch length depends on ε_e and on the row size). The theorem therefore covers arguments that are valid for *every* word satisfying (1). It says nothing about arguments stable only under a sparser class, such as O(N^{1−δ}) or O(log² N) edits. In Case A the number of edits is O(log² N). A sharper statement "Z_φ ⇔ U for edit budget φ(N)" is open.
* Arguments that use exact identities (for example exact cut arithmetic P(N), or the specific position-type structure of K) at selected positions escape the barrier.

## References

* V. Chvátal, *Notes on the Kolakoski sequence*, DIMACS Technical Report 93-84, 1993.
* J. Cassaigne, R. Henry, *The complexity of smooth words over binary alphabets*, arXiv:2603.10733 (preprint).
* F. M. Dekking, *What is the long range order in the Kolakoski sequence?*, in The Mathematics of Long-Range Aperiodic Order (Waterloo, 1995), NATO ASI Ser. C 489, Kluwer, 1997, pp. 115–125.
* M. S. Keane, *Ergodic theory and subshifts of finite type*, Chap. 2 in Ergodic Theory, Symbolic Dynamics and Hyperbolic Spaces, Oxford University Press, 1991, pp. 35–70.
