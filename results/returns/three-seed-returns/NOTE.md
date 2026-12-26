# Three return tests from the parity history at cut 9

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** Three marked intervals can be tested together by following descendants of a single history. The first test allows a different witness at each precision. The second uses the fraction of successful continuations of a finite history. This fraction tends to zero or a negative power of two. Its limit is positive exactly when some interval [x,P(x)−1], x ≥ 2, has a strictly later copy with the same entire starting history.

**Status.** The tests are proved. Whether any of the three intervals returns at every precision, and whether the limit is positive, remain open. The finite calculations use [two independent implementations](code/) with recorded outputs. Run [check.sh](check.sh) with Bash and Python 3.

**Disclosure.** Developed with AI research tools directed by the author. Independent readers checked both arguments, the limit and the strip reduction. The finite checks were independently replayed.

## A test at each finite precision

K = 122112… lists its own run lengths. Write P(x) for the sum through x,
λ=P−1, ρ=P+1 and C(x) for the parities of x,P(x),… . A copy of [a,b]
matches sites a+1 through b and a prescribed number of initial bits at
cut a. Allow exact ties. J complements every bit.

Start at C(9). A child of a history br is one of

    T_(2−b)^−1(r),  r,  T_(1+b)(r),

where crossing a letter e acts by T_e(bs)=(1−b) T_(1+b)^e(s).
Indeed at x these children are exactly the histories at λ(x), P(x), ρ(x)
by the colours on the two sides of a run boundary. The same formulas
act on finite prefixes, losing one bit per generation. Each T is a
permutation by induction on precision.

**The following are equivalent.**

1. One fixed member of [9,9], [10,11], [11,12] has a strictly later
   copy at every precision.
2. At every precision a positive generation hits a prefix of a member of

       D = { C(9), C(8), 0 C(11), 1 C(11) }

   or of JD. Juxtaposition prepends a bit.
3. At each precision arbitrarily high generations hit D itself.
4. One fixed member in (1) has arbitrarily late copies at every precision.

## Transport and small exceptions

The pad of [a,b] is [λ(a),ρ(b)]. It consists of the last site of
run a, the complete intervening runs, then the first site of run b+1.
This also works for a=b. An ordinary copy matching j bits at the start
gives a copy of the j-fold pad. A reversed copy ending at cut y with
C(y) matching JC(a) for j bits gives a reversed j-fold pad. Each step
uses the prescribed initial colour (opposite parity at the reflected
end), alternation, and the remaining bits at P(a). The two changes
beside the pads, coincident for an empty middle, give the converse by
reading whole runs. Hence either copy at height j has cuts
λ^j(u),ρ^j(u+w) for the base occurrence starting at u, width w=b−a.
In the reflected case y=u+w. Indeed T_e J = J T_e^−1 by induction. Thus crossing back through the reflected end pad restores the complemented tail, and its colour restores the missing bit.

For each seed below put l_i=λ^i(a), r_i=ρ^i(a+w). The table gives
l_j,r_j and l_(j+1). [pure.py](code/pure.py) also checks that for a<y≤l_j
the first **12** bits at y equal neither those at a nor their complement.

    a  w   j   l_j  r_j  l_(j+1)
    8  0   4    33   50     48
    9  0  12   994 1490   1488
   10  1   3    29   43     42
   11  1   4    48   72     71

Since r_j≥l_(j+1)+w, the same inequality persists by monotonicity and
the two extra pad sites. Thus every interval of width w starting at or
after l_j lies inside some pad of age t≥j. For a later forward or
reflected occurrence at precision ≥12 the table ensures this containment
(use the start for forward, the end for reflected).

Consequently a seed with later witnesses at every precision in one
fixed orientation has arbitrarily late **forward** matches. Indeed the
height h copy in that orientation lies inside the actual pad of age
h+t by nesting. Place that entire pad in a later copy in the same
orientation using a fresh witness of precision at least max(12,h+t).
The resulting forward height h copy starts at or beyond l_(h+t+j).
Decode it at any fixed h at least the requested
precision. More explicitly, if the decoded start is v then
λ^h(v)≥l_(h+t+j), so v≥l_(t+j). To make the decoded start arbitrarily
late, repeat the nesting in pairs of placements, increasing the outer
age by at least 2j at each pair while the inner height stays fixed.

## The four implications

The preceding argument proves (1) ⇒ (4). For (4) ⇒ (3), the cuts at
generation i fill [λ^i(9),ρ^i(9)] since consecutive P values differ by
at most two. The table gives coverage of the entire late tail. At a
late copy involving a 2 next to the mark C(11), transport across the 2
if needed to locate that mark at y. For a change, y=P(x), giving either
prepended bit. For a double 22, y=P(x)−1 with x even, so at x we get
0 followed by T_2 C(11)=C(12), hence C(8). Precision can be taken
arbitrarily high. These parent cuts also tend to infinity.

(3) ⇒ (2) is immediate. For (2) ⇒ (1) take a fixed target and sign on
an unbounded subsequence. Positive generations start at 13 or later.
C(9) gives the bare seed. C(8) gives the pad [11,13], hence [11,12].
A prepended bit at x gives a change at P(x), with 2 on the left for
bit 0 and on the right for bit 1. This supplies [10,11] or [11,12].
For complemented histories these are reflected matches, since
T_e J = J T_e^−1 by induction, and the side of the 2 reverses.
The two placements above restore forward orientation.

## A finite consequence and a failed relaxation

Starting from **any** cut x≥13, some descendant in generations 0 through
14 gives a forward D hit at nine bits, hence a later one of the three
copies at eight bits (possibly one extra padding for the site). To check
this, start with all nine-bit words outside D. Replace the set A by all
one-bit extensions of members whose three children all lie in A. This
keeps exactly the prefixes avoiding D through the next generation, since
one extension fixes all child prefixes simultaneously. After 14 steps
the set is empty. With D and JD at eight bits it empties after nine steps.
But at eight bits every word outside D and JD admits a next bit keeping
all three children outside. Choosing independently again at the children
therefore permits eternal avoidance in this relaxed test. Those choices
need not arise from a single history.

This uses the ray method of [the zero-one law, §10](../../structure/dekking-zero-one/NOTE.md). Recurrence of K from site 3 implies the finite-precision test by copying the pads. Strict separation is unknown.

## What fraction of continuations succeeds?

Put E = D ∪ JD. Start with the **true first n bits** of C(9). Append n independent fair
bits. Let p_n be the fraction of these completions from which **at least
one** path of length j, 1≤j≤n, reaches the first n bits of any member
of E. Use the same continuation for all paths. A step on br, with
first bit b and remainder r, is one of

    L(br)=T_(2−b)^−1(r),  S(br)=r,  R(br)=T_(1+b)(r),

where crossing letter e acts by T_e(bs)=(1−b) T_(1+b)^e(s).
On actual histories the steps go to cuts λ(x), P(x), ρ(x).

**Claim.** The following are equivalent.

1. limsup p_n > 0.
2. Some **fixed** positive path sends C(9) to a member of E exactly,
   as an infinite history.
3. One fixed seed [9,9], [10,11] or [11,12] has arbitrarily late
   **exact forward copies** in K.

Here [a,b] denotes sites a+1 through b with history at cut a. An exact
copy matches the word and the entire history. In (1) the uniform fraction
concerns artificial tails. It is not asserted for K. The first test asks for one
true path per precision with no bound on its length. This lemma does not
let one replace that question by (1).

### A common completion gives just one value per cut

Put I_j=[l_j,r_j]=[λ^j(9),ρ^j(9)]. Consecutive P values differ by at
most two, so the images of the cuts in I_j under the three steps fill
I_(j+1). Label every path by its actual integer destination, computed
before changing the tail.

At depth j≤n each destination gets one well-defined history of length
2n−j, regardless of the path. At adjacent destinations y−1,y the two
histories differ by crossing K_y. This holds initially on the singleton.
Suppose it holds at j<n. The first bit of each history is still the
actual parity since j steps consume only j bits of the common input for
this purpose plus the next bit. Deletion at neighboring cuts therefore
gives histories related by crossing the complete intervening run, by
the formula for T. The left and right children extend from each such
boundary by crossing its last run letter backwards and the next run
letter forwards. For a run of length one both extensions reach the
opposite boundaries. For length two they meet at the same middle cut.
This proves both assertions by induction.

For a **fixed path** of length j, after its first j input bits are fixed,
its output is a prefix-preserving permutation of the remaining bits at
each finite length. Indeed T_e and its inverse are such permutations by
induction. Each step reads a first bit, then permutes the rest. With the
first j input bits known all those first bits are determined, and the
remaining suffix passes through permutations on the corresponding
prefix fibres. Thus, given the actual n-bit start, the first n−j output
bits are fixed, and a specified n-bit target fixes at most one choice
of the next j input bits.

### Extracting a fixed path

Let w_j=r_j−l_j. Since K has no three consecutive 2s,

    w_(j+1) ≤ (5/3)w_j + 3.

Indeed a length w block has at least floor(w/3) ones, and the two pads
add two sites. Starting at w_0=0, this gives w_j+1 ≤ 10(5/3)^j.
The fraction of completions successful at any depth above m and at most
n is at most

    ∑_(m<j≤n) 8(w_j+1) 2^(−j) ≤ 80 ∑_(j>m) (5/6)^j.

The sum is over **cuts**, not over the 3^j addresses. No independence
between hit events is used. If (1) holds, choose m making this bound
smaller than half a positive subsequential lower bound. A fixed path
of length j≤m and fixed target must succeed for unbounded n. Even
before completing the input this forces agreement on the first n−j
bits from the true C(9), proving (2). Conversely a depth j exact hit
succeeds whenever the next j bits are also true, so p_n≥2^(−j) for
all n≥j.

### Returning to K

An exact hit at x≥13 gives a forward or reflected exact seed match as
in the first test. The C(8) case uses one pad. A bit before C(11) gives a 2 on
one side of the change at P(x). Reflection means reversed word and
complementary history at the ending cut.

For clarity, the nesting argument preserves **exactness** here. The
table and small exclusions above place the matched interval inside
a positive pad of its own seed. Transport to a pad loses just one bit
and preserves an infinite match. Every subinterval inherits the match
by crossing its intervening letters, also under reflection since
T_e J=J T_e^−1. Thus we have an exact embedding of the seed inside a
positive pad of age t. Padding it i times gives an embedding of the age i
pad in the age i+t pad, with the same orientation. Compose these
embeddings an even number of times. The resulting forward copies are
inside pads whose left endpoints tend to infinity. This proves (3).

Conversely, in (3) a match at 9 gives a D hit directly. For either
marked letter, at the corresponding cut y with C(y)=C(11), a change
gives a prepended bit at the parent. A double 22 gives C(8) at the
parent of its last site since 0 T_2 C(11)=C(8). The cuts obtained tend
to infinity, and the intervals I_j cover the late tail by the contact table. This
gives (2). □

## The limit and a single exact strip

**The fraction has a limit.** Let h be the least positive depth of an exact hit of E, with h=∞ if absent. Then

    lim p_n = 2^(−h),     2^(−∞) = 0.

Fix m. For all sufficiently large n every nonexact path-target pair of depth at most m fails already in the forced prefix. For an exact pair of depth j the successful completions are precisely those with the next j bits true, by bijectivity on the remaining bits. These cylinders are nested. Their union has mass 2^(−h) if h≤m and zero otherwise. The uniform tail bound above tends to zero as m increases.

**One exact strip suffices.** Positive limiting mass is equivalent to a single strictly later exact copy of [x,λ(x)] for some x≥2. It then gives arbitrarily late exact copies of [x,P(x)+L] for unbounded x, for each fixed L≥0. Indeed the seed's successive pads eventually overlap by the contact table, with surplus growing by at least two per step. Take x at their left endpoints and restrict the exact copies. Also, for each fixed width, every sufficiently late interval of that width fits inside one of the pads because the overlaps grow. Each therefore has arbitrarily late exact copies, with the threshold for its start depending on the width.

Conversely suppose [x,λ(x)] has a strictly later exact copy for some x ≥ 2. Reduce the two copies together as follows.

1. **Decoding.** At each step denote the current interval by [x,y], initially y=λ(x). For width at least two choose u,v by
   λ(u) ≤ x < λ(u+1) and ρ(v−1) < y ≤ ρ(v). Here u ≤ v since
   ρ(u−1) ≤ λ(u)+1 < y. A strict left miss forces x=P(u) with run
   u+1 double, and a right miss forces y=P(v) with run v double.
   Each such double forces the adjacent letter in both occurrences, including
   the case of one double at both ends. Moving the mark backwards uses
   the inverse crossing on the same letter. On the full pad the first
   change identifies P(u) and its translate P(u′), with u′ > u.
   The colour before that change gives the same parity at u and u′.
   Crossing that letter gives identical full marks at P(u), P(u′).
   Prepending the common parity therefore gives exact parent equality.
   The complete runs between the boundary changes give the same parent
   word, empty if the changes coincide. We have u ≥ 2 since λ(2)=2.
   Width decreases, since the pad adds two sites and if both extensions
   were needed a complete interior double also contributes an extra site.
   Iterating yields a later exact copy of [a,b] of width zero or one.
   Returning to the original x after j steps, containment gives λ^j(a) ≤ x and λ(x) ≤ ρ^j(b), hence
   λ^(j+1)(a) ≤ ρ^j(b). This includes j=0, in particular x=2.

2. **Geometric exclusions.** Write d=b−a and
   g_i=λ^(i+1)(a)−ρ^i(b). A single index with g_j ≤ 0 is needed.
   For a ≥ 6, g_0 is the count of twos through a minus (1+d) and is
   positive. While positive, the next gap is the current one plus its
   count of twos minus two. At width at least six the absence of 111
   ensures at least two twos, so that gap can never close. The seventh and eighth
   twos are at 12 and 15. This leaves a ≤ 11 for d=0 and a ≤ 14 for
   d=1. The following rows list the gap words with their left cuts after @. Compute them by alternating expansion
   from 1 at even left cuts and 2 at odd cuts, trimming both ends.

       [10,10]  2211@10 → 1221@16 → 2211@25 → 2112@38
                          → 1212@58 → 2212@88 → 12212
       [11,11]  21121@11 → 21211@18 → 12112@28 → 22121
       [12,13]  12112@13 → 11212@21 → 12212
       [13,14]  21122

   For the longer row P(25)=37, P(37)=55 and run 26 gives K₃₈=2.
   The even runs through 38 contribute 8+7+8+6 twos through site 57.
   Site 58 starts run 39 with 1, giving P(58)=87. Each row has only
   positive gaps and ends at width five with three twos, giving six next.
   For [14,15] the comparison is in the required direction at every i,

       λ^(i+1)(14) − ρ^i(15) ≥ λ^(i+2)(10) − ρ^(i+1)(10) > 0,

   since λ(10)=14 and ρ(10)=16. This uses interval geometry alone.
   It does not require extending a copy of [14,15] to [14,16].
   We keep [6,7] and [9,10] since the seed need not be maximal.

3. **All surviving starts.** For a ≥ 6 the possibilities are
   widths 0 and 1 at each of 6,7,8,9 and width 1 at 10,11. At starts
   2 through 9 restrict first to the left cut. The first two pads at 2
   are [2,4] and [2,7]. The pads at 3 and 4 are [4,6] and [5,7].
   Hence starts 2 through 4 all reach 5. The pad at 5 is [6,8]. The pads
   at 6 and 7 are [8,10] and [9,11], both containing cut 9. The pad
   at 8 is [11,13], containing [11,12]. Start 9 already works, and
   [10,11] and [11,12] are themselves seeds. Each restriction preserves
   a positive shift and exactness by crossing an identical prefix.
   Padding preserves strict order by strict increase of λ. Thus there
   is one strictly later exact forward seed copy. The contact table
   places it in a positive pad of that seed. Padding the embedding and
   composing gives exact forward copies inside pads of unbounded age,
   whose left endpoints escape. The completion test now gives positive mass.

## What a zero limit implies

By [Three predecessors, Theorem D](../../structure/three-predecessors/NOTE.md) the tail starting at site 3 is recurrent exactly when every smooth word occurs in K or C(2) has a later exact match. Since λ(2)=2, such a match already supplies an exact strip. Thus when the limiting fraction is zero, recurrence of this tail is equivalent to occurrence of all smooth words. No implication in either direction between positive limiting fraction and tail recurrence is established here.

If the finite-precision test holds but the limiting fraction is zero, the successful seed has later copies whose first disagreement heights are finite and unbounded. An exact copy would give positive mass by nesting. Padding through the first disagreement height t gives equal words with opposite starting parities, since each pad consumes exactly one matched bit. For large t the pad contains [l_t,P(l_t)] by the growing overlaps. This gives later copies of such strips with unequal histories for unbounded starting cuts.
