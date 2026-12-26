# Counting minimal losses of recurrence from site 3

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** Count every occurrence of a word of length at most n that occurs finitely often but recurs after either end letter is deleted. If the tail from site 3 is recurrent, the count is at most one. Otherwise it is at least log₈ n − O(1). A finite lower limit after division by log n bounds disjoint failures of marked return in every expansion row.

**Status.** The gap in Section 1 is unconditional. The upper bound and row estimate in Sections 2 and 3 are conditional. Recurrence from site 3 is open.

**Disclosure.** Developed with AI research tools directed by the author. The component proofs received independent hand review.

K=122112… lists its own run lengths. Cut x follows x letters,
P(x) sums them, and C(x) lists the parities of x,P(x),P²(x),…
in that order. An interval [x,y] reads sites x+1 to y. A word
recurs if it occurs arbitrarily late in K. Include the empty
word. A placement has strong supply if, for every r≥0, its word
has arbitrarily late copies agreeing in the first r bits of the
history at its left cut.

A minimal loss is a nonempty interval whose word occurs only
finitely often, but deleting the first or the last letter
separately gives a recurrent word in both cases. Let M(n) count
**placements** of minimal losses of length at most n in all of K.
Several occurrences of one word count separately. M(n) is finite
for each n, since the words being counted have finite multiplicity.

Write H for the tail beginning at site 3. Recurrence of a sequence means that every prefix recurs. Set L = liminf M(n)/log n, using natural logarithms. Write λ(x)=P(x)−1 and ρ(x)=P(x)+1. Legality at depth q means that arbitrarily late copies match the first q history bits.

Use two results of [Three predecessors](../../structure/three-predecessors/NOTE.md). By Corollary A1(a), for a block of length d starting at site s ≥ 3, the following 7(s+d) letters determine the preceding d letters at any other occurrence having that much past. By Corollary C1, recurrence of any suffix implies recurrence of H.

## 1. The zero case

If H is recurrent then M(n) ≤ 1 for every n. Otherwise L ≥ 1/log 8. In particular L = 0 is equivalent to recurrence of H.

Indeed recurrence of H leaves only cuts 0 and 1 as possible starting cuts. The words 1 and 12 recur by alternation of the runs. For a longer loss starting at 0, deleting site 1 would leave a recurrent word beginning 22. Every late occurrence is preceded by 1 since triples are forbidden, contradicting loss. At cut 1 only the shortest nonrecurrent prefix starting there could be minimal.

Conversely if H is not recurrent, fix an integer x₀ ≥ 3 so that K₃…Kₓ is nonrecurrent for all x ≥ x₀. For each such x the interval [x,8x+7] is nonrecurrent by A1(a) with s = 3 and d = x−2. Otherwise its late copies would copy that preceding block too. Choose xⱼ₊₁ = 8xⱼ+7. The resulting intervals are site-disjoint and have lengths 7(x₀+1)8ʲ. Each contains a shortest nonrecurrent subinterval, hence a different placement counted by M once its length is admitted. This gives M(n) ≥ log n/log 8 − O(1).

## 2. An upper bound from joint supply at single sites

If every sufficiently late one-letter interval has strong supply, then M(n) = O(log n). In particular, eventual vanishing of the [exceptional parity count](../parity-trimming/NOTE.md) implies finite L, since each letter recurs. No converse is asserted.

Suppose H is not recurrent. For each cut x let U(x) be the greatest endpoint y such that [x,y] is recurrent. It exists since otherwise the suffix from site x+1 is recurrent, against C1. U is nondecreasing by restriction. A minimal loss starting at x must end at U(x)+1, and exists exactly when U(x+1) > U(x). Thus each constant stretch of U contributes at most one such start, at its last cut.

Choose Y ≥ 3 such that every site after Y has strong supply. For the finitely many integers Y ≤ a < λ(Y), let b = b(a) be the greatest endpoint for which [a,b] has strong supply. Then a+1 ≤ b ≤ U(a). We determine the last recurrent endpoint on a whole interval of starting cuts. For all large t,

    U(x) = ρᵗ(b)   whenever   λᵗ(a) ≤ x < λᵗ(a+1).

For the lower bound, pad [a,b] successively by [u,v] ↦ [P(u)−1,P(v)+1]. Its depth-t copies give ordinary recurrent copies of the t-fold pad, hence of the indicated suffixes. In one padding the parent word and its starting parity determine all colours. At P(u) the history has lost its first bit. Crossing the known left pad letter backwards preserves agreement in the remaining bits. In either direction, crossing a common letter acts bijectively at each depth. Indeed crossing e at a history ds flips d and acts on s by e successive crossings of 1+d, giving the assertion by induction on depth. The interval endpoints remain unbounded as the original copies escape.

For the upper bound set Xⱼ = λʲ(a+1)−1 and Zⱼ = ρʲ(b)+1. The interval [X₀,Z₀] = [a,b+1] lacks strong supply. At each step [Xⱼ₊₁,Zⱼ₊₁] is the pad of [Xⱼ,Zⱼ] with its left pad site removed exactly if the first parent letter is 2 and its right pad site removed exactly if the last parent letter is 2. This follows by substituting the endpoints. Both parent end runs remain complete, and each removed site is forced by the adjacent double. So an arbitrarily late copy with q bits restores the full pad with q bits by crossing. Its first and last changes give the boundaries of the complete inner runs, hence the parent letters. The first colour recovers the parent's parity, and crossing the first pad site recovers the q remaining bits. The parent copies escape since P(u) ≤ 2u. Thus recurrence of [Xₜ,Zₜ] would give legality at depth t of [a,b+1], impossible for all large t. This bounds U(Xₜ) by ρᵗ(b), and monotonicity proves the formula throughout the cell.

At age t these cells partition the integer cuts in [λᵗ(Y),λᵗ⁺¹(Y)), and those ranges partition the tail since λ is strictly increasing and λ(Y) > Y. The threshold on t can be common to the finite list of a. At the last cut of a cell the possible minimal loss has length

    ρᵗ(b) − λᵗ(a+1) + 2 ≥ ρᵗ(a+1) − λᵗ(a+1) + 2.

The difference gₜ on the right before adding 2 starts at zero and satisfies gₜ₊₁ ≥ gₜ + floor(gₜ/3) + 2 by absence of 111. Hence gₜ₊₁ ≥ (4/3)gₜ + 1. Only O(log n) ages can contribute, with a fixed number of cells each. The finitely many early cuts change the count by O(1). This proves the upper bound.

## 3. Disjoint failures in a row

**Claim.** Assume L=liminf M(n)/log n is finite (natural log).
Put N_i=Pⁱ(2) and call the sites N_i+1 through N_{i+1} row i.
In every row at most B=floor(12+7 L log 2) nonempty pairwise
site-disjoint intervals can lack strong supply.

In particular each sufficiently late row contains a block of
at least floor((N_{i+1}−N_i)/(B+1)) sites with strong supply.
This gives, for any prescribed length, arbitrarily late fixed
sources with simultaneous copies of the letters and any finite
precision at all cuts of the block. A copy may depend on the
precision. Neither the letters nor the original cut are prescribed.

### Moving a failure to all later rows

At a positive left cut, pad
[x,y] to [λ(x),ρ(y)]. Its word consists of the last letter of
run x, the complete intervening runs, and the first letter of
run y+1. The first and last changes in any copy recover the
two boundaries, so the interior run lengths recover the parent
word. The first colour recovers the parity of its left cut.

If the copy agrees in q bits at its own left cut, crossing the
first letter of the pad gives agreement in q bits at the first
boundary. There the history equals the parent history with
its first bit removed. Thus decoding gives q+1 bits. To verify
the crossing rule, crossing a common letter e at a history ds
changes the first bit d to 1−d and crosses e copies of 1+d
on the remaining list s, by reading the next run in K. Induction
on q shows preservation of agreement to q bits. Decoded cuts
tend to infinity with the starts of the copies since P(x)≤2x.

Fix a nonempty interval [x,y] lacking strong supply with x ≥ 2.
Since the first x letters include the 2 at site 2, P(x) ≥ x+1.
Thus λ(x) ≥ x ≥ 2, and every iterate of the pad is defined.
All intervals in the rows under consideration have x ≥ N₀ = 2.
Some finite precision r leaves only finitely many witnesses. For every t≥r, its t-fold
pad therefore has only finitely many ordinary occurrences.
Otherwise t decodings give escaping witnesses at precision r.
Each such pad contains a minimal loss, by taking a shortest
nonempty subinterval with finitely many copies.

### Accumulating charges without counting a placement twice

Fix row i and a family of k disjoint nonempty intervals in it
lacking strong supply. Discard those meeting the first or last
six sites, at most twelve intervals. From the remainder keep
the first, eighth, fifteenth, and so on in order. The m retained
intervals satisfy k≤7m+12. Margins and gaps are at least six
sites. Their pads lie in the next row with the same minimum
margins and gaps. Indeed any gap of g≥6 gains at least floor(g/3)
under P since every triple contains a 2. Padding costs two
sites in a gap and one at a row boundary.

Suppose m>0. Take the maximum R of the m precisions of failure.
Let D be the greatest initial width plus two. The width after
t steps is at most D·2^t since one step takes width w to at
most 2w+2. For each integer t from R to floor(log₂(n/D))
inclusive every retained pad contributes at least one placement
to M(n). These are distinct even across ages, since at different
ages they belong to different rows. Thus for large n

    M(n) ≥ m (floor(log₂(n/D)) − R + 1).

The constants R,D may depend on the original family. Keeping
that family fixed and taking the lower limit gives m≤L log 2.
This holds also when m=0. Hence k≤B as claimed.

The row lengths tend to infinity. They equal the number of 2s
through N_i, and N_i tends to infinity. Partition any sufficiently
late row into B+1 consecutive pieces as equal as possible. At
least one has strong supply. Taking subintervals preserves that
property by crossing the common letters, which also matches
all the interior histories at the requested precision. □

## What the test leaves open

By Theorem D of [Three predecessors](../../structure/three-predecessors/NOTE.md), L = 0 is equivalent to the disjunction of Dekking’s conjecture and a later exact match to the history at cut 2. The row bound, like the [bound from counts at a single length](../row-counts/NOTE.md), leaves the source of the returned block unspecified. It does not establish L = 0 or force a return at a prescribed cut.
