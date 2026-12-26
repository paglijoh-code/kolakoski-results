# Counting recurrent words whose copies move apart

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** Let s(n) count recurrent length-n words whose consecutive occurrence distances tend to infinity. Under the strong row bound, if even one recurrent marked word lacks arbitrarily deep copies in supplied intervals, then s(n)/n tends to infinity. An ordinary word with a designated gap witnesses the same obstruction.

**Status.** Conditional estimates. The required count assumptions are open.

**Disclosure.** Developed with AI research tools directed by the author. The component proofs received independent hand review.

K = 122112… lists its own run lengths. Sites start at 1. Cut x
follows site x, P sums through x, and C(x) lists the parities
of x,P(x),P²(x),… . Put λ=P−1 and ρ=P+1. A record specifies a
finite word just after a cut and finitely many initial history
bits at the cut. Allow either to be empty. Recurrent means
occurring arbitrarily late. Strong supply of an interval means
its word recurs with each prescribed finite number of true
history bits at the cut just before it.

Assume the **strong row bound**. The number of pairwise disjoint
nonempty intervals lacking strong supply inside (Pⁱ(2),Pⁱ⁺¹(2)]
is bounded independently of i. A deep copy of a record at
radius R occurs farther than R from the gaps below. Its word
together with R sites on both sides must have strong supply at
this placement. Without gaps the distance is infinite.

Let s(n) count distinct n-letter words occurring infinitely
often whose consecutive occurrence distances tend to infinity.
Words occurring finitely often contribute nothing.

**Claim.** If liminf s(n)/n is finite, every recurrent record
has arbitrarily late deep copies at every radius. Equivalently,
if one recurrent record fails this placement test then s(n)/n
tends to infinity. Neither bound is asserted unconditionally.

## Inputs and an ordinary marker

Use [the gap-centre criterion](../gap-centres/NOTE.md)
under the row bound. We need the following two conclusions.

* All sufficiently late failed sites lie in chains of gaps of
  four failed sites. Distances between distinct late gaps tend
  to infinity. A gap with cuts u,u+4 moves to cuts ρ(u),λ(u+4).
  Every other gap in a chain reads D = 1221. Its central cut x
  has parity a = u mod 2. The next gap reads X = 2211 for a=0
  and Y = 1122 for a=1. Its central cut b=P(x) has parity a.
  Then D returns with central cut z=P(b)−1 for X and P(b)+1
  for Y. Call this two-step motion x to z.
* If any recurrent record fails the placement test, some
  recurrent finite bit prefix m forces **every sufficiently
  late** cut beginning with m to be the centre of a true D gap.

Suppose there is such a failure. Call a finite word with a
designated internal cut a marker if it recurs and every late
occurrence places that cut at a true D centre. Here and below
“every late” means beyond a threshold for that word.

There is a marker in ordinary letters. Extend m to a recurrent
string of even length q ≥ max(4,|m|) by pigeonhole. Pad
the empty cut q times, where a cut interval [i,j] represents
sites i+1 through j and padding takes it to [λ(i),ρ(j)].
A pad starts with the last letter of run i and ends with the
first of run j+1, with the intervening runs complete. Its first
and last changes, possibly the same, recover the two boundaries
P(i),P(j). They recover the parent word and the first colour
recovers the parity of i. A mark can be moved across the first
letter to P(i), where C(i) has lost its first bit.

Indeed crossing letter e at a cut with history hs, first
bit h, acts by T_e(hs)=(1−h) T_(1+h)^e(s). This follows from
the e letters of colour 1+h in the corresponding run. It is a
permutation at each finite precision by induction. Consequently
the chosen string determines the whole q-fold pad, and every
late occurrence decodes to a late cut carrying this string.
Follow its true centre through the q steps. The common bits
and pad words determine the same offsets by the displayed
motion and transport. Each P step increases both margins by
at least one, and a λ or ρ step decreases neither, since P
increases distances weakly. The resulting D centre has margins
at least q/2, so the pad with this designation is a marker.

Conversely, a recurrent ordinary word with a designated 1221 that always occupies a true gap at late copies has no deep copies. Thus the obstruction can be stated entirely in ordinary letters. In particular, for every recurrent word with a designated 1221 it would suffice to find arbitrarily late copies with at least one of those four sites strongly supplied.

## Move a marker forward

At any true D centre x the next D centre z has the following
three **complete** runs around its middle double, with the bar
at z. The formulas follow by reading X or Y as lengths with
the stated parity at b.

    X     11 2|2 1        P(b) = z+1
    Y      1 2|2 11       P(b) = z−1

These alternatives can be read with a fixed finite margin.
At any occurrence of the same neighbourhood the indicated
change is P(b') for a unique b'. The recovered lengths on its
two sides are respectively 2,1 or 1,2. Hence b' itself is a
change, P(x') for a unique x'. The colours determine the
parities of b' and x'. A sufficiently wide finite window
recovers any requested radius about x' by these two readings.
Indeed each run has length at most two, and each reading loses
at most the two incomplete end runs. Thus the entire two-sided
word at z determines the preceding two-sided word at x and
the parity a, whenever these are limits along actual centres.

In particular if x carries a given marker, a fixed large enough
window at z decodes that marker at x. Every late occurrence
of this window decodes to a late true D centre carrying it.
Its parity forces the same choice of X or Y, hence the original
designated cut in the window is the next true D centre.
Whenever this window recurs it is itself a marker.

## Count and return

Let L consist of all two-sided limits of K at cuts tending to
infinity whose central window of some finite radius is a marker.
Only ordinary letters and the position of the cut are retained.
These limits exist by successive finite choices, and L is nonempty.
Choose M distinct members. Take one radius R sufficient both to
exhibit their markers and distinguish their centred windows.
For each member take its length-n word with the centre after t
letters, for all R ≤ t ≤ n−R. Each word recurs and its late
occurrences force the designated centre. Its occurrence spacings
therefore tend to infinity. Two choices with the same t distinguish
the members. If one word appeared for two different t, every late
copy would force two distinct true centres at fixed distance,
impossible. Hence

    s(n) ≥ M (n−2R+1)       for every n ≥ 2R.

If L were infinite this inequality for every fixed M would give s(n)/n → ∞. Thus under the finite lower limit hypothesis L is finite.

On L draw an edge U to V if some sequence of late true centres
x tending to infinity has limits U at x and V at its next D
centre z. Each U has an outgoing edge. Take a realizing sequence
and extract a convergent subsequence at z. The preceding marker
argument puts that limit in L. Each V has at most one incoming
edge, and the parity of the source is determined by V, by
the two readings above. Thus every vertex has precisely one
outgoing and one incoming edge. This graph consists of cycles.

Choose one common radius exhibiting the markers and separating
the finitely many members. Label any actual cut carrying one
of these windows by its unique member U. All sufficiently late
labelled cuts are true D centres. Beyond a further common
threshold every such cut has the parity on U's outgoing edge
and the next D centre has the prescribed label. Otherwise
take infinitely many exceptions with one label. Extract joint
limits at source and target. The source belongs to L by its
marker and equals U by the radius choice. The target belongs
to L by forward transfer. Its incoming reading forces the
correct parity, and convergence forces the correct finite
target window, contradicting the exceptions.

Fix one actual labelled cut beyond the thresholds. The motion
increases late cuts, so all future labels follow the cycle.
At each step the source history starts with aa. The target
history is the remaining history transported by one letter
backward for X or forward for Y. That letter is 2 in both
cases. Therefore the parity a and r target bits determine
r+2 source bits. Two visits to the same label have identical
future parities, so have identical entire histories by applying
this observation for arbitrarily many steps.

The fixed source thus has arbitrarily late copies of its
central 1221 with the same whole centre history. Transport
across the common letters gives strong supply at each of
its four sites. This contradicts a true gap and proves the
claim.

This test applies to records that already recur. To use it for a fixed history such as C(3), one would first need recurrence of each of its finite prefixes. Also, the designated 1 in the [five-letter test](../../structure/five-cycle-gaps/NOTE.md) lies outside the candidate 1221. Its supply alone does not settle the ordinary marker condition.
