# A test for marked returns using two-sided extension counts

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** Suppose each sufficiently late cut has another match at every finite precision. Excluding a specified pattern in two-by-two tables at finitely many reference cuts then gives a fixed cut with arbitrarily late matches at every precision. The tables count copies throughout K. No uniform bound on multiplicity is needed.

**Status.** Conditional tests. No eventual matching or table hypothesis is assumed to be known for K.

**Disclosure.** Developed with AI research tools directed by the author. The component proofs received independent hand review.

Let K=122112… be its own list of run lengths, with sites numbered
from 1. P(x) sums the first x letters. The mark C(x) at cut x≥0
lists the parities of x,P(x),P²(x),… . A marked word of length k
at x consists of C(x) and the letters from x+1 to x+k, in order.
A copy has the identical full mark and word. Count the original.

At a cut x≥1 take the marked word of length zero or one. For each
copy at y≥1 enter one tally in a two by two table. The row is
the preceding letter K_y. The column is the following letter
K_{y+k+1}. Call the table forbidden if its total is finite,
both rows are used and in one row the two counts, in either order,
are **one and a positive even number**.

**Claim.** Suppose for some N≥3 that

1. at every cut x≥N and every finite precision r there is another
   cut matching the first r bits of C(x), possibly earlier, and
2. neither table is forbidden at any cut in [1,P²(N)].

Then some fixed z≥3 has arbitrarily late matches at every finite
precision. There are arbitrarily large such z. The test has finitely
many reference cuts, but each table counts copies in all of K.

## Full marks under failure

Suppose no such z exists. Every mark has finite multiplicity,
since otherwise any late occurrence would do. For each x≥3 some
precision leaves only finitely many matches, so a greater precision
leaves exactly the full matches. By 1 every cut from N on has
a second full match. The marks of 0 and 1 are unique. Each is a
constant list, and any repetition at u≥2 would repeat along the
escaping iterates of P at u, since P(u)>u for u≥2.

Crossing a fixed letter e carries a mark with first bit b to
the mark with that bit flipped and with e crossings of 1+b on
the remaining list. The run after P(x) through P(x+1) proves
this formula. Induction from zero bits proves bijectivity at
each precision. Thus agreement of marks is preserved in both
directions along any common word.

## Short words

Every marked letter starting at x≥P(N) occurs at least twice.
Its site is first or last in a run i≥N+1. In the first case
repeat C(i−1) and delete the first bit to match the starting
mark at P(i−1). The common parity supplies the letter. In the
last case use C(i) to match the ending mark at P(i), then
cross back. The other run is positive since C(0) is unique.

Every marked word of length two or three starting at x≥P²(N)
also occurs at least twice.

* If it contains a double, this is a whole run i with K_i=2.
  The parent letter starts at i−1≥P(N) and has another marked
  copy. Expand both. The double and either required neighbour
  agree by the alternating colours, and crossing matches the
  marks. There is a preceding neighbour since the other parent
  cannot start at 0.
* Two different letters meet at P(i). Repeating C(i) gives both
  letters and their marks. Three alternating letters enclose a
  complete singleton run i. Repeat the marked parent letter 1
  starting at i−1 and take its expansion with both neighbours.
  Again the required parent cuts are at least P(N).

## An odd row

View K as a walk on full marks, with each directed edge specified
by the source and next letter. Its weight counts traversals.
There are infinitely many edges of odd weight. Indeed for the
finite set of marks seen through cut n the walk starts inside
and eventually stays outside. Outgoing minus incoming boundary
traversals total one. Each fixed edge eventually has both ends
inside, proving the assertion as n increases.

Take an odd edge with every occurrence starting at or after P(N).
There are only finitely many edges to exclude. Its weight is at
least three. Among marked words beginning with that edge, take
one of greatest length with odd weight at least three. This
length is finite. Otherwise some two of the finitely many starts
would have identical infinite tails. K is not eventually periodic.
Indeed for a least eventual period p both letters must occur.
The number of cyclic changes gives a smaller positive period for
the list of run lengths, unless the tail alternates, which would
give a constant run-length tail. Both cases contradict self-reading.

The two right extension counts of this maximal word sum to an
odd number. The odd count must be one by maximality. The other
is positive and even.

Remove the first letter, carrying the mark along. If the remaining
marked suffix has only one preceding letter, all its copies come
from copies before the removal, by inverse crossing. No such
suffix starts at 0 or 1 since it has at least three copies. Hence
the two right counts persist and all starts remain late. Continue
while possible. If we get down to length zero with the counts
preserved, a marked single letter starting at or after P(N) has
only one copy, impossible. Thus at some removal the remaining
marked centre has two preceding letters. The row of the removed
letter retains exactly the two indicated counts. We have the
forbidden table, possibly at a long centre.

## Carrying the table back

For a centre of length at least two with both preceding and both
following letters possible, the first two letters differ, as
do the last two. Otherwise one of the exterior choices gives
a triple. Thus the first and last internal changes are at P(i)
and P(j), with i≤j, and the centre starts at P(i)−1 and ends
at P(j)+1. Read back the marked word at i through j, possibly
empty. Its letters are the complete intervening run lengths.
Its first mark is recovered by crossing the first letter,
then prepending the parity of i given by that letter's colour.

This is a bijection of occurrences. Each parent copy expands to
the centre by adding the last site of the preceding run and the
first site of the next. The mark follows by deletion and reverse
crossing. The parent mark has at least three occurrences, so no
parent start is 0 or 1. Immediately outside either end, the letter
equals the adjacent inside letter precisely when the corresponding
exterior parent letter is 2. Otherwise it is opposite. Thus the
table is preserved up to permutations of rows and columns.

The shorter centre again has the forbidden table. Descend until
its length is zero or one. At the occurrence y counted by the
singleton cell, the centre together with both exterior letters is
a marked word of length two or three starting at y−1 with a unique
copy. Indeed any other copy would cross into that same cell.
By the short-word step y−1<P²(N). This contradicts 2.

Finally the matches at a fixed z give matches at P(z) by deleting
one bit, and iteration yields arbitrarily large choices. □

## What recurrence of H supplies

Write H = K₃K₄… and use [u,v] for the word on sites u+1 through v, allowing u=v. A pad sends this interval to [λ(u),ρ(v)] with λ(u)=P(u)−1 and ρ(v)=P(v)+1. For starts u ≥ 2 the padded start is again at least 2. We have λ(2)=2 and λ(u)>u for u>2 since the first three letters include two 2s.

**The count at depth r.** Fix a root [x,x+k] with x ≥ 2 and k ≥ 0. At each positive depth r the ordinary two-sided extension table of its r-fold pad, counting occurrences with both exterior letters throughout K, equals the table for copies of the root word at starts y ≥ 2 matching the first r bits of C(x), up to fixed row and column permutations.

To see one step, the pad includes the final site of run x, the complete runs x+1 through x+k, and the first site of run x+k+1. Its first two letters differ and so do its last two. For k=0 these changes coincide. In an occurrence [a,c] with a ≥ 1, the two changes uniquely identify boundaries P(u)=a+1 and P(v)=c−1. Thus u ≥ 2, and the complete intervening run lengths recover the root word. The first letter gives the parity of u, equal to that of x. Conversely, any copy at u ≥ 2 with this parity produces the given pad because the run colours alternate.

Matching s bits at this padded start a is equivalent to matching s+1 bits of the parent mark once the common parity is included. Indeed crossing the common first letter sends C(a) to C(P(u)), which is C(u) with its first bit deleted. Crossing is bijective at precision s, including s=0. The left exterior letter of the pad equals the first letter precisely when Kᵤ=2, and otherwise is opposite. The right exterior letter equals the last precisely when the next parent letter is 2, and otherwise is opposite. These are fixed permutations on the two sides. Iterate from s=0 to obtain the claimed bijection and table identity. Each decoded start is at least 2, so there is room for the exterior letters at every step. A root start of 1 would give λ(1)=0 and lacks the required left exterior letter after padding.

If H is recurrent, every fixed iterated pad from x ≥ 2 recurs arbitrarily late, since it is a factor of H and hence lies inside a recurring prefix. Decoding r times gives copies of the root word with r matching bits at unbounded starts, since bounded parent starts have bounded images under λ iterated r times. In particular take k=0. This supplies hypothesis 1 of the first test and its conclusion at every x ≥ 3. It gives no common late start for all precisions by this argument. Corollary C1 of [Reading the Kolakoski sequence from right to left](../../structure/three-predecessors/NOTE.md#1-results) says that recurrence of any whole suffix of K would imply recurrence of H. The first test supplies no such suffix. No converse or strict separation follows here.

**Exact return at cut 2.** Suppose C(M)=C(2) for M>2. Pad the empty intervals at 2 and M repeatedly. Equal marks and equal words give equal padded words by the alternating run colours, and equal padded marks by deleting the first bit and crossing back over the common first letter. The left starts are 2 and λ iterated on M, the latter escaping. Each pad increases the width by at least two. Every fixed marked factor beginning at cut 2 or later therefore occurs arbitrarily late with its full mark, by crossing along the common prefix to its starting offset.

Both hypotheses of the first test now hold. In particular a forbidden table needs at least four distinct starts and hence includes a start at least 2. That marked word would have infinitely many copies, contradicting finite total. Thus if H is recurrent and a forbidden table exists, Theorem D of [Reading the Kolakoski sequence from right to left](../../structure/three-predecessors/NOTE.md#1-results) forces K to contain every smooth word. No exclusion of forbidden exact tables from recurrence of H alone has been shown.

## Ordinary tables in place of hypothesis 2

Keep hypothesis 1 for N ≥ 3. For each x in [3,P²(N)] and k in {0,1}, it suffices that at arbitrarily large depths the ordinary two-sided extension table of the iterated pad of [x,x+k] fails the forbidden pattern. The depths may depend on x and k. Recurrence of H gives this condition since all these tables then have infinite total.

Indeed, under failure of the conclusion, the first test under hypothesis 1 forces some forbidden exact table with reference cut in [1,P²(N)]. The mark of 1 is unique, since another occurrence of this constant column would propagate along the escaping P iterates. A return at 2 is excluded by the preceding argument, and cuts 0 and 1 cannot equal cut 2 in mark because C(2) begins with 0,1. Thus the reference cut x is at least 3. Some precision leaves only finitely many matches at x, or x itself gives the conclusion. Increasing precision discards every inexact match from this finite list. At all greater depths the root table therefore counts exactly the full marked copies. Omitting cut 1 loses none. The depth-r correspondence now forces the forbidden ordinary pattern at every sufficiently large depth, since the definition is unchanged by either permutation. This contradicts the proposed condition.

The tables still count throughout K. The argument does not establish the additional condition unconditionally, force an anchor at 3 from the test, or prove Dekking's conjecture.

## Comparison with bounded multiplicity

The [multiplicity test](../history-multiplicities/NOTE.md#a-restriction-on-the-range-of-sizes) gives the same conclusion under hypothesis 1 if all sufficiently late full marks have at most four occurrences. In particular it covers the cap of three. The extension tables here impose no uniform cap. A forbidden table can have as few as four entries counted with multiplicity. These criteria do not identify the strongly supplied cut as cut 3.
