# Consecutive matches of parity histories in the Kolakoski sequence

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** Group pairs of cuts with equal initial parity histories into consecutive matches along diagonals. Each match has one descendant under run-length expansion. New matches begin with at most one common letter. This gives a sufficient condition for every full parity history to have zero mass in every limit of prefix frequencies. The condition concerns the proportion of pairs with the same next letter among those sharing a long parity history. It is open for the Kolakoski sequence.

**Status.** Computer-assisted. An independent AI reader verified the transport and generating-function arguments and reproduced the sixteen-step enumeration. The stronger numerical threshold also uses the published prefix density bound. This note gives no unconditional density claim.

**Disclosure.** These results were discovered with AI research tools, directed by the author.

## 1. Statement

Let K = 1221121221… be the Kolakoski sequence, numbered from 0, and let P(x) be the sum of its first x letters. Run number x begins at cut P(x), has length Kₓ, and has letter 1 or 2 according as x is even or odd. Write c_t(x) for the first t entries of the parity history (x mod 2, P(x) mod 2, P²(x) mod 2, …).

Among ordered pairs of cuts 0 ≤ x,y < N, let E_t(N) count the pairs with c_t(x) = c_t(y). Let D_t(N) count those pairs with different next letters. Let Q_t(N) = E_t(N) − 2D_t(N). If each t-digit string has multiplicities n₁ and n₂ before the two letters, its contribution to Q_t is (n₁−n₂)². Set

  e_t = limsup_{N→∞} E_t(N)/N²,  h_t = limsup_{N→∞} Q_t(N)/E_t(N).

> **Theorem.** If liminf_{t→∞} h_t < 0.34996, then e_t → 0. The conditional fraction of next-letter agreements is (1+Q_t/E_t)/2. The same implication for h_t holds with 0.43253 using the computer-assisted density bound [DB, Theorem B].

If e_t → 0, every subsequential law of the full histories is atomless, because the squared masses at depth t sum to at most e_t. The converse holds by taking a subsequence approaching the maximum collision mass at increasing depths and then passing to a law at every fixed depth. In particular, these criteria would exclude a morphic K by [PL, Theorem A and §3], since a morphic K has only finitely many full histories. Neither threshold is known to be met. The ratio in the hypothesis takes the limsup of the quotient at fixed t.

## 2. How a match expands

Include cut N temporarily, which changes the pair counts by O(N). On diagonals (x+i,y+i) in this square, join consecutive equal-history pairs. For t ≥ 3, crossing a common letter preserves this matching in either direction, because the update is bijective. Crossing a letter a sends a bit b followed by a tail q to the opposite bit followed by the result of crossing 1+b exactly a times on q. This follows from the run at P(x), and induction from the empty history gives bijectivity. Crossing unequal letters makes the second digits disagree. Thus a maximal diagonal component with ℓ edges consists of ℓ+1 matched cuts and a common word u of ℓ letters. The number of components is D_t(N)+O(N), since components end at a next-letter disagreement or the boundary.

Pass to the square ending at P(N) and compare t−1 digits. Every matched parent pair lifts to a pair of run starts. The common word u expands in both copies with the same initial colour b. Away from the boundary each endpoint extends by one common letter. At the left, the two preceding runs have opposite colour to b and lengths 1 and 2, because the preceding parent letters differ. Exactly one letter can therefore be appended there. At the right, the next runs likewise have a common colour and lengths 1 and 2. The full common word has length sum(u)+2.

Conversely, any internal change of colour in a child word lies at run starts in both copies. The common colour shows that their parent cuts have equal first digits. The child history supplies the next t−1 digits, so the two cuts form a matched parent pair. More generally any matched pair of run starts with equal parent parities comes from a parent match, and each child component containing one such pair is accounted for by that parent component. The one-letter extensions cannot reach another pair of run starts with equal parent parities, since the two runs traversed have different lengths. Consequently each parent component has exactly one child component, and only components with no parent are new. Off the boundary a new component has at most one edge. It has no internal colour change, and a common double would have a pair of starts with equal parent parities. The O(N) boundary components can lose at most the two endpoint extensions at a lift.

## 3. Counting by age

Write Fᵦ(u) for the expansion of u starting in colour b, with one extra letter 3−b on the left and the next alternating colour after the runs on the right. For the empty word these two letters alone remain. This is precisely the internal lift in §2. If w is a factor of u, then Fᵦ(u) contains the corresponding padded expansion of w, using the colour at its start. The neighbouring runs supply the padding at interior endpoints. At either outside endpoint the existing padding does so. This also works for an empty factor at a cut.

Thus after j lifts away from the boundary a component contains some j-fold padded image of the empty word. The minimum number of vertices in these images is one plus their minimum word length. For j from 0 through 16, trying both colours at each lift gives

    v = 1, 3, 6, 10, 16, 25, 38, 58, 88, 133, 200, 301, 452, 679, 1019, 1528, 2291.

For later ages keep v constant, using just the last sixteen lifts. Run [check.sh](check.sh) with Python 3 to compare the [enumeration and exact fractions](code/lifts.py) with the [recorded output](expected/lifts.txt).

Suppose e_t does not tend to zero. Choose prefixes N along which the full limiting history law has an atom, and pass to a diagonal subsequence so that all fixed-depth pair frequencies at P^i(N), and P^i(N)/N, have limits for each i≥0. First take the prefix limit at fixed history depth, then take the history depth to infinity. The depth limits exist because both the matched count and its next-letter disagreement subcount decrease weakly with depth. Take their linear combination for the imbalance. Normalise all counts by N², including at later steps. Call the resulting pair and imbalance counts E_i and Q_i. Then E₀>0. With L an upper bound for the limiting squared prefix growth in one step, E_i ≤ L^i. By [LL, (1.4)] take L=(14/9)². By [DB, Theorem B] one may instead take L=(1.500025)² as an upper bound in the limit.

In these limits n_i=(E_i−Q_i)/2 is the component count. Set s₀=n₀ and s_j=n_j−n_{j−1} for j≥1. The exact transport implies s_j≥0. The age count implies

  n_i = Σ_{j≤i} s_j,  E_i ≥ Σ_{j≤i} s_j v_{i−j}.

Only finitely many lifts enter each such inequality. The O(N) endpoint errors vanish after normalisation and the loss of one digit per lift disappears when the depth tends to infinity.

Suppose h_t≤η<1 along arbitrarily large t. This bound passes to Q_i≤η E_i for every i, by the order of limits just given. For real x>L, put S(x)=Σ_j s_j x^(−j). This series converges since s_j≤n_j≤E_j≤L^j, and it is positive because n₀≥(1−η)E₀/2>0. Summing the two age relations against x^(−i) gives

  (1−η) S(x) Σ_j v_j x^(−j)/2 ≤ Σ_i n_i x^(−i) = S(x)/(1−1/x).

Cancel S(x). Every term in (1−1/x)Σ_j v_j x^(−j)=Σ_j (v_j−v_{j−1})x^(−j), with v_{−1}=0, is nonnegative. Truncate at j=16 and let x decrease to L. Substitution of the vertex counts yields

  η ≥ 1 − 2/[Σ_{j=0}^{16}(v_j−v_{j−1})L^(−j)]
      > 0.34996 when L=(14/9)²,
      > 0.43253 when L=(1.500025)².

Either claimed strict liminf bound contradicts the corresponding inequality. ∎

## References

- [DB] J. Paglino, [Density of 2s within 25 ppm of 1/2](../../density/density-bound/NOTE.md), Theorem B.
- [LL] J. Paglino, [Limit laws of K and its minimal subsystems](../limit-laws/NOTE.md), (1.4).
- [PL] J. Paglino, [Parity lock is equivalent to morphicity](../parity-lock-morphicity/NOTE.md), Theorem A and §3.
