# One descendant path witnesses repeated losses and recoveries of rank

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** Unbounded finite splits at cut 3 give one path in the actual run-length expansion carrying every finite request for marked factors and disjoint copies. If K also omits a smooth word, every fixed site on the path sees arbitrarily long recoveries of maximal rank and infinitely many losses, with restrictions on early return ages.

**Status.** The single-path construction, comparison of loss ages and spacing argument were read separately. Omission is used for the rank conclusions. The hypotheses do not locate a high-rank run at a prescribed split.

**Disclosure.** These results were discovered with AI research tools, directed by the author.

---

## Setting

Let K = 122112… be its own run lengths. A cut x follows the first x letters. Its history C(x) lists the parities of x,P(x),P²(x),… . Write P for the prefix sum, λ=P−1, ρ=P+1, and W_i=K(λⁱ(3),ρⁱ(3)] for the padded bands. The actual ith row is I_i=K(Pⁱ(2),Pⁱ⁺¹(2)]. A split at height t is a later history matching cut 3 through exactly t bits. Rank means [two-return rank](../omission-markers/NOTE.md). A mark records any fixed finite precision of the history at the start of a word.

The proof uses [simultaneous placement of marked words](../rank-transfer-at-splits/NOTE.md). The chosen path works for all requests. The comparison ages and disjoint occurrences depend on the particular request.

## The first loss of maximal rank

Assume **both** that K omits a smooth word and that finite split heights at cut 3 are unbounded. Use [simultaneous placement of marked words](../rank-transfer-at-splits/NOTE.md) throughout. Write P for prefix sum, λ=P−1, ρ=P+1, Aᵢ=λⁱ(3), Bᵢ=ρⁱ(3), Wᵢ=K(Aᵢ,Bᵢ], Iᵢ=K(Pⁱ(2),Pⁱ⁺¹(2)]. A band occurrence is an interval inside some Wᵢ. Let R be the maximum two-return rank of the Iᵢ. Call rank R high, smaller ranks low.

**Claim.** Take any L consecutive high rows followed immediately by a low row. Among the L rows no earlier word occurs in a later one with even relative displacement. In particular there is no chain of three under factor containment. At least ⌈L/2⌉ are pairwise incomparable.

For L consecutive high **bands** Wₐ,…,W_{f−1} with W_f low (f=a+L), the last L−1 high words are pairwise incomparable even without tracking parity. More precisely, for every i with a<i<f,

    no y in [4,B_{f−i}] matches cut 3 through i history bits.

Both kinds of runs exist for arbitrarily large L. These are necessary conditions under the two hypotheses, not a bound on L.

### One line, shared by all bands

R is finite by [the two-return rank theorem](../omission-markers/NOTE.md). It is also the maximum band rank. Indeed, the simultaneous placement theorem places every finite list of band occurrences with their two-bit marks in one row. Conversely Iᵢ lies in Wᵢ for i≥2 and the first two rows are unmixed. In particular R≥0.

For **all pairs** of equal high band occurrences, the differences of their starting marks (x,P(x)) mod 2 lie on one common line D. Otherwise place the four occurrences together. The return vectors in letter coordinates are obtained by (b,c)↦(c,b+c), which preserves independence, giving rank ≥R+1 in a row. This also covers pairs from different bands. If all differences vanish choose any line.

There are infinitely many low bands. At a finite split t≥2 a copy of W_t in a later band differs in the first digit. A copy of W_{t−1} differs in the second digit alone. These translations and the transport of exact agreement from the centres to the starts are as in the simultaneous placement theorem. Thus W_t and W_{t−1} cannot both be high. Infinitely many rows are low too, by containment. Arbitrarily long high runs occur in rows by the simultaneous placement theorem and hence in bands as well. From each run take the first subsequent loss.

### Time to first loss

Use either whole expansion (x,y]↦(P(x),P(y)] or padded expansion (x,y]↦(λ(x),ρ(y)], consistently. Both preserve containment and send intervals inside Wᵢ into Wᵢ₊₁. Thus every high band occurrence eventually has a low image, by the infinitely many low bands. Its lifetime is the number of expansions to the first low image.

Equal high words at band occurrences of the same starting parity have equal lifetimes. One expansion gives identical words, including both exterior sites in the padded case since run colours alternate. Stop if low. If high, the next starting parities agree as well.

* If D is the vertical line spanned by (0,1), use D on the **new** high words.
* Otherwise use D on the **old** high words. Equal first bits force equal second bits. Subtracting one from both new starts for padding preserves equality of parity.

Induction proves the assertion. It does not require the entire history to agree. Containment gives a lifetime inequality in the other argument we need. A high subinterval cannot outlast its high container because its image is inside the low image at the container's first loss.

For whole expansion, in the stated run of rows ending just before row n, row i has lifetime n−i. An even displacement of its word into row j with i<j<n would give lifetime n−i inside a container of lifetime n−j. Every containment therefore has odd displacement. Two successive ones compose to an even one. Row lengths strictly increase here because each high row contains a 2. Partition into the rows containing no earlier member, and the rest. Neither part can contain a comparable pair.

### Reading the pads back

Use padded expansion. Suppose Wᵢ occurs in Wⱼ with a<i<j<f. If D is vertical, the start parity agrees immediately. Otherwise remove one site on each side of the copy of Wᵢ. Both exposed cuts are run boundaries because each pad has colour opposite to the adjoining run. They lie between P(A_{j−1}) and P(B_{j−1}). Reading complete runs gives an occurrence of W_{i−1} in W_{j−1}. Its starting cut s has the same parity as A_{i−1} by the first run colour. These are high parent words, so nonvertical D gives P(s)≡P(A_{i−1}) mod 2. Subtract one on both sides to get the required start parity for Wᵢ. Its lifetime f−i now exceeds f−j, impossible.

Finally if 4≤y≤B_{f−i}, take the first k≥1 with y≤B_k. Then k≤f−i and A_k≤y since A₁=4 and B_{k−1}≥A_k for k≥2. Agreement of the first i parities under iterated P gives a copy of Wᵢ on (λⁱ(y),ρⁱ(y)] inside W_{i+k}. If i+k=f this violates low rank directly. Otherwise it is the forbidden containment above. Exact ties also count as matches in this exclusion.

## One path chosen before all finite requests

Let K read its own run lengths, P be its prefix sum, a_b=Pᵇ(2) and I_b=K(a_b,a_{b+1}]. For an interval U on cuts (u,v], let EⁿU have cuts (Pⁿ(u),Pⁿ(v)]. For a site z use (z−1,z]. A path chooses one site z_b in each I_b, starting at 3, with z_{b+1} in E z_b. Thus for b≤B≤n, E^{n−B}z_B lies in E^{n−b}z_b in the actual row I_n.

Use [simultaneous placement of marked words](../rank-transfer-at-splits/NOTE.md). A band W_i is the padded i-fold expansion of cut 3. A mark of length q at cut u specifies the first q bits of C(u)=(Pʲ(u) mod 2)_{j≥0}. A marked word includes its starting mark. Assume **unbounded finite split heights at 3**.

### Claim and order of choices

There is **one path** with the following property. Fix any B≥0, any finite list of marked words occurring in bands, and any positive integers L,M,N. There are n>max(N,B) and M disjoint nonempty intervals inside E^{n−B}z_B such that for each of these intervals U,

    for every 0≤j<L,  EʲU contains every word in the list with its specified mark.

The same intervals and times work for every earlier z_b, b≤B, using the common absolute rows I_{n+j}. The M expanded intervals at each step stay disjoint. Different entries of the list within one interval need not be disjoint. There is no upper bound on n here.

Under the additional assumption of **omission** let R be the maximum row rank. Include one word of rank R in the list, for example a whole row attaining R, with empty mark. Then every one of the M intervals stays at rank R throughout the run. At any finite split t≥7 with t>B+1 the descendants of z_B in rows t−1 and t have rank below R by the simultaneous placement theorem. Thus every fixed site on the path loses and regains maximal rank infinitely often, with arbitrarily long common runs of recovery. No such run is obtained at a prescribed split. Nor must the same subinterval remain high forever.

### Multiplicity with exact marks

For any one nonempty band word V at a specified occurrence in W_i and any prescribed initial precision q there, arbitrarily many disjoint copies of V matching those q bits occur in a single arbitrarily late row.

Indeed take as many distinct finite split heights t≥i+q as needed. The translation of W_i by a witness at t gives an occurrence in a band whose starting history for V agrees with the original through exactly t−i bits. At the central cut this follows by shifting the history i times. Transport to the start of V across identical letters preserves exact first difference by bijectivity of the column walk at every finite depth. Thus the copies have pairwise distinct marks at one common finite precision Q greater than every chosen t−i. Use the simultaneous placement theorem to place all these marked words **retaining Q bits** in one arbitrarily late row. Their starts remain distinct. Selecting the leftmost available start each time excludes at most |V| starts including itself. Taking |V| times the required number suffices.

### Packing across every fixed partition

By the simultaneous placement theorem, first choose arbitrarily late consecutive rows I_s,…,I_{s+L−1} each containing the prescribed list. Take s≥2 so I_s fits in a band. Use V=I_s above with precision L+q, where q is the largest required mark length (zero for an empty list). A placed copy U expands identically to I_{s+j} through j<L steps. Equal starting colours give the same whole runs. The remaining bits at the left cut agree through at least q digits, hence so do all the interior marks at the corresponding positions. In particular copies are being followed through time, not reselected independently at each level.

For a fixed B partition a sufficiently late receiving row I_n into the p=|I_B| whole descendants of the individual sites in I_B. Pack at least pM+p disjoint copies. Even if a rank witness within a copy crosses a join, at most p−1 **copies** straddle a partition cut. At least one part therefore contains M complete copies. The part can initially depend on the request.

### Choosing the path once

Call a site sufficient if it satisfies the claim for every finite request at its own level. At each level at least one site is sufficient. Otherwise choose a failed request for each of the finitely many sites. Take the union of the lists and the largest L,M,N. The preceding packing meets this combined request at some site, contradicting its failed request. Sufficiency passes to the parent by containment. A finitely branching tree with such sites at every depth has an infinite path of them, as required.

### Phase information after a loss

Fix z=z_B on this path with B≥2, an arbitrary precision q and L≥1. Its letter and q bits at z−1 occur in W_B. Apply the claim to this one marked letter. There are fixed actual sites y_k of that same marked type in Eᵏz for k in a consecutive interval [a,a+L−1], a≥1.

Assume omission. Pick a first low age f of z after at least a+L consecutive high ages. Infinitely many such f exist by the two conclusions above. For each k in the fixed interval,

    rank(E^{f−k}z)=R,    rank(E^{f−k}y_k)<R,

because E^{f−k}y_k is inside Eᶠz. The same finite list of comparators works for infinitely many windows of L consecutive ages. One comparator is used per age in a window. Precision q can be chosen **after** specifying any finite number of early losses and recoveries to be reproduced. Agreement on that whole finite past does not determine the later high/low outcomes. No disagreement at a prescribed absolute age follows.

## Comparing first losses after a common high run

Assume K omits a smooth word and the finite split heights at cut 3 are unbounded. Use [One path chosen before all finite requests](#one-path-chosen-before-all-finite-requests) for the actual path z_b in row I_b and the whole expansion E. Use [The first loss of maximal rank](#the-first-loss-of-maximal-rank) for the maximum row and band rank R, the common line of mark differences, and finite lifetimes. Call rank R high and smaller ranks low. A seed here is a nonempty interval lying in some padded band W_b. Both cuts must be in the closed cut interval [A_b,B_b], equality allowed. The mark at the left cut u is the initial segment of C(u) in K, using the actual value even at a boundary. No exterior letter is required inside W_b. Whole expansion sends both cuts inside W_{b+1}, since W_{b+1} adds one site at each end. The age n image is Eⁿ of the interval.

### Common high ages

**There is a single seed letter with arbitrarily many different loss ages**, in the following sense. There is a nested choice of initial phase prefixes of all lengths for this letter. The limiting infinite history need not itself occur. For any precision q, number m, separation D≥1, length L≥1, and any fixed marked high word V in a band, select m actual occurrences of the letter with that same q-bit prefix. They can be selected once for arbitrarily late comparison ages n. At those ages:

* All m images are high for at least L steps starting at n. Each contains V with its mark at each of those steps, even with any prescribed disjoint multiplicity.
* The first low ages at or after n are finite, strictly ordered and separated by at least D.

It is the **containers** that have different loss ages. This does not assert different lifetimes for identical copies of V at the same parity. All finite schedules through the last of these losses can also be realized simultaneously inside a single descendant of any fixed site of the path.

**Proof.** Among z_b with b≥2 retain an infinite class with a common letter, then successively retain an infinite subclass at each additional bit of the starting cut. For fixed q select levels b₁<…<b_m in that class with gaps at least D. Apply the single-path theorem to z_{b_m} for L+b_m−b₁ absolute rows with V on the list. Every earlier selected site contains the same intervals in its descendants in these rows. If the common run starts at absolute row s, take n=s−b₁. Every selected age n through n+L−1 lands inside this run.

Write F_i for the first low **absolute** row for the ith site starting at row b_i+n. Such a row exists by later splits. All are high up to at least b_m+n inclusive when measured from their respective starts. Nesting in absolute rows implies F_i≥F_{i+1}. The first low **ages** therefore satisfy

    (F_i−b_i) − (F_{i+1}−b_{i+1}) ≥ b_{i+1}−b_i.

For the simultaneous realization, list the original seeds with their actual marks through the last required age, then apply the single-path theorem to this list. Equal marks through age h give identical whole expansions to age h. To preserve q or a mark on V as well, add the required precision. Different schedules cannot collapse to the same starting cut. The transplanted sites need not lie on the path.

### What can be required of the initial word?

Use the radius-d interval about site z_b, including d letters on each side, d≥3. For fixed d it lies in W_b for all sufficiently large b: A_b≤a_{b−1} and B_b≥a_{b+2} for b≥7, and row lengths grow without bound. Its expansion contains the next radius-d interval since the two margins expand to at least d letters each and z_{b+1} is a child of z_b. Hence the same nesting and comparison proof applies to any infinite subsequence of these intervals. High runs follow by containment of the path sites. Infinitely many low images follow from the infinitely many low bands and E W_b contained in W_{b+1}.

There are two possibilities on this path.

1. **Some fixed radius is high infinitely often.** Pass to one identical high word and one start parity occurring infinitely often. All have the same finite first loss by the first-loss lemma. The comparison above gives unboundedly many distinct later loss ages for this common high initial word. Either the first recovery ages after that first loss are unbounded, or an infinite subclass has one common finite first recovery age. In the latter case make all the selections on that subclass. The first loss and recovery are then fixed before m is chosen. In the former case one can take a subsequence with first recovery ages strictly increasing, retaining infinitely many in each successively selected prefix class.
2. **Every fixed radius is eventually low.** For every fixed age bound h, the first h images of a late single path site are all low. Indeed each lies within radius 2ʰ of the corresponding path site and every radius at least three is eventually low. The same holds for the initial site itself. Thus for one fixed seed letter the first high ages are finite but tend to infinity along the path subsequence. Even after fixing arbitrarily many initial bits from the chosen prefixes, first hits remain unbounded. The common high-age comparison still holds. By taking a diagonal limit of increasing neighbourhoods about late path sites at every fixed integer time offset, one obtains a two-sided tower of words all of whose finite factors have rank below R. To see the expansion relation in the limit, retain the selected child's offset in its parent run and the first colour at each central site. Every fixed output window uses only finitely many parent sites, and the true complete runs and alternating colours pass to the limit. This tower need not describe the ranks of the entire expanding intervals.

The proof does not select between these cases. The second case does not supply a bounded first hit. Neither case prescribes the time of a high run relative to the next split.

### A count conditioned on past low ages

Fix one initial word and a starting parity. At age n among its high occurrences count **different remaining lifetimes**. For each such value choose one occurrence, and let l be its number of low ages in 0,…,n−1. Then

    sum over the chosen occurrences of 2^(−l) ≤ 1.

In particular at most 2^p different lifetimes can be represented using at most p low ages each. Count ages, not episodes of consecutive lows.

Indeed two representatives of distinct lifetimes must differ in some phase bit through index n by the first-loss lemma. Build their binary prefix tree, keeping phase bits 0 through n. At a branching bit i≥1 the two paths have identical images through i. If the common line is vertical in (cut,P-cut) coordinates, age i is low since its start parities differ. Here i<n since the representatives are high at n. Otherwise age i−1 is low because the difference there is (0,1). Different branch positions charge different ages with the same convention throughout. Bit zero is fixed. Splitting unit mass equally only at branches gives each leaf mass at least 2^(−l), proving the bound.

This does not count how long one must wait to see the many losses. It locates the cost of distinguishing them in actual earlier low ages. The ordering uses the single nested K path and the row/band losses, whereas the tree estimate uses only the one-line condition and deterministic whole expansion. Compare the [common-line argument](../../returns/split-residues/NOTE.md#the-same-offset-at-every-split) and the comparison in the single-path proof above.

## Spacing of early return ages

Assume omission and unbounded finite splits at 3. Use [One path chosen before all finite requests](#one-path-chosen-before-all-finite-requests) and [The first loss of maximal rank](#the-first-loss-of-maximal-rank). Fix any one site on the descendant path at depth B≥2, or a fixed interval V in a band containing that site. Use that actual occurrence as the seed V. Its age n image EⁿV is the whole expansion on the two cuts iterated by P. Call n high if EⁿV has maximum band rank, low otherwise. There are arbitrarily late arbitrarily long high runs by the single-path theorem and infinitely many low ages by containment in later low bands.

Let T(p) consist of **all positive ages k** such that EᵏV contains a copy of V agreeing in the first p bits of its starting history. No alignment with the original position is required. Count ages once regardless of the number of copies. For fixed p, the single-path theorem gives arbitrarily late, arbitrarily long consecutive runs in T(p).

**Spacing.** For every fixed integer G≥1 there is a constant c≥0 and arbitrarily large p such that any two different ages in T(p) up to p−c differ by more than G. Consequently

    liminf as p→∞ of |T(p) ∩ [1,p]| / p = 0.

**One-return consequence.** If for every sufficiently large p even one k in T(p) satisfies k≤p, then for every fixed G the starts of G consecutive high ages have bounded gaps. If such choices have p−k tending to infinity, the same holds with “high” replaced by “contains every member of a fixed finite list of marked band words”, even requiring any fixed number of disjoint repetitions of the list. The gap bound may depend on the list, multiplicity and G.

### Proof

A return k in T(p) shifts every high age i≤p to a high i+k. The first i bits give equality through i whole expansions, and the translated image is a subinterval. For a marked list with marks of length at most q use k in T(p+q) to shift all visits at ages i≤p. Equality of the remaining q bits is transported to each corresponding occurrence by the column walk. Disjointness is preserved.

Group the low ages into maximal clusters with successive differences at most G. They are finite because of long high runs. Write p+1 and p+L for the first and last members of a cluster, so L counts its span including endpoints. Eventually each such cluster is preceded by G consecutive highs ending at p.

Choose arbitrarily late clusters whose span is no smaller than every earlier cluster's span after ignoring a fixed initial segment. For unbounded spans take new records and put c=0. Otherwise take the largest span occurring infinitely often and choose c past the last exceptional larger cluster. Use p large enough that all G preceding ages exist.

Every k in T(p) exceeds L. Otherwise the translated G highs ending at p+k meet a low in the cluster: the last low at or before p+k is less than G steps behind it. For k≤p−c it follows that the **whole** cluster translates back by k to low ages in [c+1,p−1]. Indeed its largest preimage p+L−k is below p, so the forward implication applies to every preimage.

Two such k differing by δ≤G give two translates of the same low set. Their union belongs to a single earlier cluster, since each gap inside a translate is at most G and corresponding points are δ apart. Its span is at least L+δ, a contradiction. This proves spacing. At most c additional ages were ignored, so the lower limit is at most 1/(G+1) for every G.

For the one-return consequence, unbounded cluster spans would permit a strict record arbitrarily late. Even a single k≤p pulls it back intact to an earlier cluster, impossible. Bounded cluster spans imply bounded gaps between starts of G consecutive highs: a stretch with no G consecutive highs has all its lows in one cluster and fewer than G extra sites at either end. For the marked variant take k at precision p+q. The slack hypothesis eventually gives k≤p. Long visit runs come from the single-path theorem. Apply the same strict-record argument to missed visits, or finish directly if there are only finitely many misses.

### Jumps of the first close pair

For fixed G let s(p) be the least k in T(p) with k+d in T(p) for some 1≤d≤G. This is finite by the consecutive runs. It tends to infinity. Otherwise nesting would give a fixed k in every T(p). Every high age would then shift by k to a high age. Starting with k consecutive highs would make the whole tail high.

In fact s(p)−s(p−1) ≥ p−O_G(1) infinitely often. We apply the [first-pair argument](../../returns/split-residues/NOTE.md#pulling-back-a-cluster). Fix a block of G highs starting at a and take arbitrarily late low clusters with first and last lows t,u and no larger preceding span after a. For bounded spans take a beyond all larger exceptional clusters. For unbounded spans take strict records.

Take the least p with s(p)>t−a−G. These p tend to infinity. Write b=s(p−1), c=s(p), so eventually b>G and p≥a+G. The high block shifted by c ends at or beyond t and cannot intersect the cluster or fit inside one of its gaps. Thus c≥u−a+1. If u−b≤p−1 then both shifts b,b+d at precision p−1 pull the entire cluster back to lows at indices at least a. Their union lies in one earlier cluster, with span increased by at least d. This contradicts the choice of cluster. Hence b≤u−p and c−b≥p−a+1.

### Control and scope

These implications by themselves do not force eventual high rank. As a binary timing test label ages low exactly at 2ʲ−1 for j≥1. Take as formal shifts all k>0 carrying highs through p to highs. For large p the least power of two k≥(p+2)/3 satisfies k<2(p+2)/3. The only possible low age between k and k+p is 2k−1, whose preimage k−1 is low. Thus even shifts with growing slack are available, despite infinitely many lows. This is a timing control only, not a K word or a model of marked expansion.

The proof adapts the [cluster argument](../../returns/split-residues/NOTE.md#pulling-back-a-cluster) to whole expansions along the chosen path. Here a single physical return of V need not give two shifts. The spacing statement tests all pairs of return ages in the chosen range, permitting any fixed gap G, and the strict-record implication needs only one return. Neither proves a return-rate estimate on K.
