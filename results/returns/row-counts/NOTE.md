# Counting disjoint failures of marked returns

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** If L is the finite lower limit of the number of finitely occurring length-n words divided by n, deleting at most 56L+19 sites per row leaves stretches with joint later returns at every precision. Counting words occurring once gives the same bound for returns on either side. Along overlapping maximal intervals a short defect eventually determines the exact endpoint of ordinary later returns.

**Status.** The numerical bounds are conditional on finite lower limits. No upper bound on either word count is assumed in the divergence test or proved here.

**Disclosure.** Developed with AI research tools directed by the author. The counting and maximal interval arguments received separate independent hand reviews.

K is one-based, beginning 122112. Its nth run has length K_n
and colour 1 for odd n, 2 for even n. Set P(x)=Σ_{i≤x}K_i,
λ=P−1, ρ=P+1, C(x)=(Pⁱ(x) mod 2) from i=0, N_i=Pⁱ(2),
I_i=(N_i,N_{i+1}]. Powers mean iteration.

A marked copy of (x,z] at r bits is the same word at a different
cut y≥0 with the first r bits of C(y) equal to those of C(x).
Supply means that for every finite r such a copy exists with y>x.
The witness may vary. Use two versions of the test.

| Count of distinct length-n words occurring in K | Failure on a nonempty interval |
|---|---|
| F(n), positive finite multiplicity | No supply |
| U(n), exactly one occurrence | At some precision no marked copy on **either** side |

Write H for the chosen count and B_i for the largest number of
pairwise site-disjoint failing intervals contained in I_i. Their
lengths may differ arbitrarily. Put L=liminf H(n)/n.

**Claim.** If L is finite, B_i≤7(8L+1)+12 for every i. In each row
one can then delete at most this many sites so that every remaining
contiguous interval passes the chosen test. In the F version each
remaining stretch has joint supply at its original location. In the U version a copy may
be earlier. If no site from 5 on has supply, both ratios tend to
infinity. No bound on L is assumed in this last implication.

The bound counts disjoint failures. Overlapping failures can be more numerous. In the F test, one later copy per precision suffices, even when the same copy works at every precision. The proof does not give this numerical bound for the stronger requirement of arbitrarily late copies in [Four missing sites](../signed-gaps/NOTE.md).

## Copies and order

For x≥3 the padded image of (x,z] is (λ(x),ρ(z)]. It includes
the last site of run x and first site of run z+1. After t steps,
any ordinary copy of (λᵗ(x),ρᵗ(z)] decodes to a marked copy
at t bits of (x,z], on the same side. Indeed the first and last
changes identify the two boundary cuts and the complete runs
between them give the parent word. The first colour gives the
parity of the parent cut. Each decoded cut is positive, and λ
preserves order. For clarity, the parity tests at all successive
starts recover the bits at x because at level j the centres Pʲ(x)
and Pʲ(y) have equal offsets from the starts. This follows by
induction, summing equal letters up to the centres and adding
one for the left pad. Moving equal distances through equal words
preserves equality of parity at each level. Hence a failing interval
has padded images with no later copy (respectively no other copy)
at every sufficiently large height. The threshold is per interval.

## Stop each expansion by its own length

Fix i and a disjoint family of B_i failures. Discard any meeting
the first or last six sites of I_i. At most twelve are lost. From
the remainder take the first and every seventh thereafter, in
spatial order. If m are selected then B_i≤7m+12. Selected
intervals have gaps of at least six and margins of at least six.
At a common depth t their padded images are disjoint within I_{i+t}
because v−u≥6 gives λ(v)−ρ(u)=P(v)−P(u)−2≥6 by absence of 111.
At different depths they are disjoint by row membership.

Hold this finite list fixed. For each interval stop at the first t
at which its padded length is at least n/8. The length grows by
at least two and at most doubles plus two at each step. Thus as
n grows each stopping height tends to infinity, and for all
sufficiently large n all selected images have lengths in
[n/8,n/4+2] and the requisite absence of copies.

Order the images by actual location, skipping the leftmost.
For an image starting after a use length-n intervals starting
after a−k, 0≤k<⌊n/8⌋. They fit on the left because a preceding
image has length at least n/8. They contain the image and
the sets of starting cuts are disjoint across images. A later
copy of any such interval would repeat its enclosed image later,
and likewise for earlier copies. In the F version these are
distinct words since each displayed occurrence is its last.
In the U version each is its only occurrence. Therefore

    H(n) ≥ (m−1)⌊n/8⌋

for every sufficiently large n. This gives the bound. To delete
sites, take the earliest right endpoint of a failure, remove that
site and discard the failures hit. Repeat. The chosen failures
are disjoint because each surviving failure starts strictly
after the removed site. This proves the deletion assertion.

## When every site from 5 onward lacks supply

In that case every x≥3 lacks supply as an empty cut. Otherwise
the changing pair on (P(x)−1,P(x)+1] has supply by spending one
bit on its colours. Indeed C(P(x)) drops the first bit of C(x)
and moving back one known letter preserves agreement through
the remaining bits. Across letter a a history bq goes to (1−b)
followed by T_{1+b}^a(q), where T denotes the same crossing
on shorter histories. This acts bijectively by induction.

Earlier competitors at a fixed x are finite in number. An exact
tie with y≥3 contradicts the conclusion at y. A tie with 2
gives one at 3 by applying P, and a tie with 0 or 1 gives
C(x)=C(P(x)) since their histories are constant. Thus for each
x≥3 some precision excludes every other cut. Every one-letter
interval in sufficiently late rows therefore fails even in the U
version. The row lengths tend to infinity since N_i increases and
N_{i+1}−N_i counts the 2s among the first N_i letters. This
contradicts a finite L in either version. □

## How far a later copy extends

Use the F test with finite L. Suppose some finite prefix of C(3) has no later match. The following describes the boundary of ordinary returns along a chain of overlapping or touching maximal intervals.

List the inclusion-maximal intervals with later supply at starting cuts at least 4 in order as [aᵢ,bᵢ], allowing a bare supplied cut. Brackets here name the two cuts, so the sites are (aᵢ,bᵢ]. For a consecutive pair with aᵢ₊₁≤bᵢ, follow both intervals by repeated padding. **At all sufficiently large depths along this pair**, reusing the indices for the descendant pair, the longest word after any cut c with aᵢ≤c<aᵢ₊₁ that occurs later ends exactly at site bᵢ.

To see why the list construction applies, use [the maximal interval argument](../signed-gaps/NOTE.md#maximal-intervals-and-signed-gaps) with later supply. At a fixed start, unbounded supplied lengths would copy arbitrarily deep pads of cut 3 later, excluded by decoding. This gives maximal covers. Subintervals inherit supply, and the transport of a pad and either exterior test preserves the order of witnesses because λ is strictly increasing. Maximal intervals pad to maximal intervals. A maximal word of length at least two must start and end at changes, since a double forces the opposite exterior letter. The opening pair at cut 4 is already a change and a parent at cut 3 is excluded. Thus every such interval has a unique maximal parent. The disjoint-family bound proved above supplies the row estimate for [finiteness of the roots](../signed-gaps/NOTE.md#finitely-many-roots-under-the-count-hypothesis).

For a touching or overlapping pair the sites from aᵢ₊₁ through bᵢ+1 form a minimal failure. A supplied cover would extend past bᵢ while starting before aᵢ₊₁, contradicting adjacency. The gap decreases by at least two at each padding. An intervening entry would have length at least four and a parent between the originals. Thus the pair stays consecutive. By [descent of adjacent pairs](../signed-gaps/NOTE.md#failures-and-adjacent-pairs) each such chain comes from a unique minimal failure of length two or three.

At that failure a finite precision excludes every later copy of the middle with both exterior letters. A copy of the descendant failure decodes the padded middle. On each side equality of the exterior letter to its adjacent pad letter tells exactly whether the parent exterior run has length two. Decoding through enough levels therefore excludes even an ordinary later copy of the whole descendant failure. For each stated c, supply gives a later copy through bᵢ. Extending by a single letter would copy that failure, which proves the assertion.
