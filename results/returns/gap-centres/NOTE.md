# When a recurrent parity pattern is confined to gap centres

**Author:** Johnny Paglino

*Version 3.*

**Abstract.** Under the strong row bound, some recurrent marked word fails to have copies arbitrarily deep inside supplied intervals exactly when some recurrent parity pattern can occur late only between the two 2s of a failing 1221. The pattern also gives a recurrent ordinary word occurring at most once in each two-sided limit.

**Status.** Conditional results. Neither the row bound nor the existence of arbitrarily late failures is established. The tests do not settle recurrence of the Kolakoski sequence.

**Disclosure.** Developed with AI research tools directed by the author. The arguments received independent blind review. The finite cases are checked by hand.

K=122112… lists its own run lengths. Let P sum through a cut, λ=P−1 and ρ=P+1. Write C(x) for the sequence of parities of x,P(x),… . An interval (a,b] has strong supply if its word has arbitrarily late copies matching the initial bits of C(a) at the starting cut, at every finite precision. Padding sends (a,b] to (λ(a),ρ(b)]. This operation includes the two framing letters needed to decode the runs, even for a bare cut.

Assume a uniform bound on the number of pairwise site-disjoint nonempty intervals lacking strong supply in any row (Pⁱ(2),Pⁱ⁺¹(2)]. By [the gap classification](../signed-gaps/NOTE.md) the late sites lacking supply occur in persistent four-site gaps, if any. The left cut moves by ρ and the right cut by λ.

## A test using parity alone

A **record** at a cut x specifies a fixed finite word immediately after
x and a fixed number of initial bits of C(x). Either part may be empty.
Recurrent means there are arbitrarily late occurrences. Say it has
deep copies if for every R there are arbitrarily late occurrences
at distance greater than R from every gap, with the word and R sites
on both sides **jointly** strongly supplied. Use only the late gaps
of four unsupplied sites. If there are none the distance is infinite.

Under this row bound, the following are equivalent.

1. Some recurrent record has no deep copies.
2. Some recurrent finite bit string m has the following property.
   Every sufficiently late x with C(x) beginning with m is exactly the
   central cut of a gap D=1221, between the two 2s.
3. Some recurrent finite bit string has no deep copies as a bare record.

In particular, **if there is no such restriction to D centres, every
recurrent record has actual copies arbitrarily far inside supplied
intervals and arbitrarily far from gaps**. Given any marked limit
along late cuts, one can realize its successively larger finite windows
and longer initial marks this way, moving the mark by the common letters.
This says nothing about an original fixed site's precision prefixes
which may fail to recur. No interchange of those quantifiers is made.

For m in 2, neither 0m nor 1m is recurrent. Otherwise P would give
late m occurrences at changes. Also the ordinary word given by padding
the empty cut through |m| steps using m is recurrent, but each two-sided
limit of translates at late K positions contains it at most once.
Indeed its occurrences decode to m cuts by the first and last changes,
as in [Transport](../signed-gaps/NOTE.md#transport). Distinct late gap centres separate without bound
by growth of the intervening maximal intervals. Applying λ a fixed
number of times does not reduce separation. Thus two occurrences at a
fixed positive distance cannot persist arbitrarily late.

## From shallow copies to intersection

Use [the strong form of signed descent](../signed-gaps/NOTE.md).
Every sufficiently late interval of any fixed positive width avoiding
the gaps is jointly strongly supplied. Indeed if cut 3 is strongly
supplied, successive pads cover the late tail with increasing overlaps.
Otherwise the adjacent pairs of maximal intervals form finitely many
chains. A pair eventually has a positive four-site gap or an overlap
increasing by at least two per step. For a fixed width take the furthest
end covering the starting cut. If too short, the next interval must
start strictly later than that cut, ruling out a sufficiently large
overlap. Crossing a positive gap would meet a failing site.

Consequently in 1 all sufficiently late occurrences are within some
fixed distance of a gap. In fact if the record is nonempty they must
intersect a gap. For an empty word one can take a nonempty recurrent
extension by one letter first. To see the intersection statement,
write w for the word length. Enlarge D₀ so every sufficiently late
starting cut lies within D₀ of a gap left cut whenever it carries this
record. Suppose a disjoint occurrence is arbitrarily late. Both ends
are within D₀+w+4 of the adjacent gap boundary on its side.
Take A=2D₀+2w+12 in [the changed-flank test](../changed-flanks/NOTE.md). The adjacent maximal interval grows
without bound, so copy its exterior of length max(L(A),D₀+w+4).
Use enough precision to preserve the record and force the change
at the gap. That test gives a joint window at the copy with more than
D₀+4 to spare on both sides of the word. A gap starting within D₀ of
the copied starting cut would lie inside this window, impossible.
Only the bounded-distance conclusion will be needed.

## Following the middle

Choose arbitrarily late occurrences as in 1 at one fixed signed offset
from the centre of a gap, on one chain and at one phase, D or intermediate.
Use [the paired itinerary](../even-double/NOTE.md). Fix j large with the parity
that puts the ancestor j steps earlier at D. We can do this for any
sufficiently large j of this parity, always taking occurrences far out.
Starting from the earlier D centre, the steps to the chosen centre are

    P at D, then λ at X=2211 or ρ at Y=1122, then repeat.

Indeed the first two letter sums are respectively 3, 4 and 2, and
the left cut of the gap advances by ρ. At D the centre parity a equals
the left parity, and a=0 chooses X, a=1 chooses Y.

Pad the empty starting cut j times. Distances from the tracked cut
to the two pad ends cannot decrease. Each increases by at least one
at each P step. Thus the pad includes the entire record for large j.
If its precision is t, choose one common string m of j+t starting bits
along an unbounded subsequence of these earlier D centres. It recurs.
Every late occurrence of m gives the same j steps and the same record
at the prescribed offset. Each pad consumes one bit, with transport
to any point of the pad by the crossing permutations. In particular
the resulting tracked cut must lie within a fixed distance B of a gap
left cut, independently of j.

## Pull back that gap

Follow the latter gap backwards j steps, possible for sufficiently
late occurrences at fixed j. Let r be the offset of the tracked cut
from the left cut of this second gap at each stage. With d=0,−1,1
for P,λ,ρ, respectively, the update is

    r' = S(r) + d − 1,

where S(r) is the signed sum from the gap left cut to offset r.
For r≤0 the offset cannot increase and drops at each P. For r≥4
it cannot decrease and rises at each P since S(4)=6. So, apart from
a terminal number of steps bounded in terms of B, r stays in 1,2,3.

If the phases agree, at the first P the D offsets 1,2,3 go to 0,2,4.
Only 2 is possible. This is exactly the conclusion in 2.

If the phases differ, a P step at the second gap sees X or Y.
At X, offsets 1,2 go to 1,3 and 3 exits. At Y, offsets 2,3 go to
1,3 and 1 exits. At the following D, offset 1 needs ρ to remain
inside and stays 1. Offset 3 needs λ and stays 3. At the next P,
1 therefore requires X and 3 requires Y. The same choice then repeats.
So all the prescribed intermediate steps throughout this long prefix
are identical. That would require an arbitrarily long constant run
of the original D digits. These runs are uniformly bounded by the
nonrecurrence argument in [the changed-flank test](../changed-flanks/NOTE.md). Explicitly, let M bound the constant runs. Choose j of the prescribed parity at least 2(M+1)+2(B+1), also large enough to cover the record, before choosing m. An exit in the first 2(M+1) steps would leave at least B+1 further P steps, impossible. Opposite phases would therefore force M+1 identical intermediate steps. This contradicts the bound M.

We have proved 1 implies 2. Condition 2 implies 3 because no such late occurrence escapes the gaps. Condition 3 is a special case of 1.
The argument gives no assertion that case 1 actually occurs. Recurrence
of H from site 3 would supply every interval starting at cut ≥2 and
preclude the gaps. No converse is claimed.

## A match away from the prescribed offset

Keep the same row bound and definition of deep copies. The following test uses only the parities at the three interior cuts, without specifying a word at the matching position.

A D stage is a true gap (u,u+4] with word 1221. Its interior
cuts are u+r for r=1,2,3. Successive D stages on one chain
are two expansion steps apart. Fix **any** h≥1.

**Test.** Every recurrent record has deep copies if and only
if the following holds for every finite precision p. In every
sufficiently late block of h consecutive D stages on one chain,
at least one of the 3h interior cuts u+r has a strictly later
p-bit match y which is **not** at offset r in a D gap.
No letter, margin or further mark bit is required at y.
For example a different turn suffices, since the three turns
are fixed at 12, 22 and 21 respectively.

If the test fails, there is one fixed precision and an
arbitrarily late family of such blocks with a fixed array of
3h prefixes. Every sufficiently late occurrence of **each**
prefix forces the corresponding offset in a real D gap.
Within each stage any one of the three prefixes recovers the
other two at the same precision by walking along the forced
1221. This statement does not require the prefixes of distinct
stages to be different.

The forward implication uses only finitely many p-bit prefixes.
Eventually each one seen recurs and therefore has deep copies.
The case with no arbitrarily late D gaps is vacuous on the test
side and follows from the parity test above on the record side.

### Pulling back a marked centre

Suppose a recurrent record has no deep copies. By the parity test above some
recurrent prefix m forces all its sufficiently late occurrences
to be at offset 2 of D. Pick arbitrarily late occurrences and
follow their actual gap chains backwards. Write b for the
parity of u at a D. The intervening gap is X=2211 for b=0
and Y=1122 for b=1. The left cut advances by ρ at every step.

By the [bounded constant runs argument](../changed-flanks/NOTE.md), take B such that every B consecutive late D digits on a
persistent chain include both values. Go back N=h+B D stages.
Pass to one subsequence fixing the intervening digits and the
prefixes of length p=|m|+2N at each interior cut of these
finitely many stages. All retained positions tend to infinity.

A prescribed step P,λ,ρ carries agreement through s≥1 bits
to agreement through s−1. P deletes the first bit. For λ or ρ
cross the adjacent letter backwards or forwards, its colour
fixed by that bit. Crossing letter e at initial bit a flips a
and crosses 1+a on the tail e times. This gives a permutation
at each finite precision.

At a step with displacement d from P, an offset r from the
left gap cut becomes S(r)+d−1, with S the signed sum from
that cut to offset r. No offset ≤0 or ≥4 can enter the
interior, since S(4)=6. From a D centre follow P, then λ
for X or ρ for Y. This takes the centre to the next D centre.
Thus at a D k stages before the terminal one, the centre
prefix of length |m|+2k forces offset 2 at every sufficiently
late occurrence. Indeed the prescribed forward walk reaches m.
Pull the **actual terminal gap** back 2k steps along its chain.
The first gap is D regardless of the digits of this second
chain. To end inside, the initial P step must stay inside,
and its outputs from 1,2,3 are 0,2,4. For k=0 use m itself.

### The two other cuts

For a pair of steps from D to D, the entries below are the
outputs from offsets 1,2,3, with a dash for an exterior or
boundary cut. They follow from the same signed sums.

| steps | b=0 | b=1 |
|---|---|---|
| ρ then ρ | 2,–,– | 1,–,– |
| λ then λ | –,–,3 | –,–,2 |

Start at any of the **first h** D stages of our block.
From offset 1 iterate ρ twice per D step through the first
digit 0 inclusive. It reaches a centre already certified above.
The initial p bits suffice since the precision spent is exactly
two per D step and the length needed at the centre drops by
two per step. Any sufficiently late copy of the initial prefix
therefore lands at a real D centre. Pull its gap back as above.
Only offset 1 could have entered the interior after the first
pair of steps, for either digit. From offset 3 use λ twice
through the first digit 1. Both terminating digits occur before
we run out of stages. This proves the simultaneous assertion
and the contrapositive.

### Scope

The earlier criterion localizes one recurrent prefix to the centre. It does not
by itself pin either adjacent mark, since a bare match can
change the letter used in walking back to the centre. The
two same-direction steps above bypass that missing letter.
For a shortest recurrent ordinary word without deep copies,
deleting the first or last letter gives a word with deep copies.
In sufficiently late copies of either shorter word with sufficiently
large jointly strongly supplied margins, the adjacent letter on the
deleted side must differ from the omitted one. Otherwise a sequence
of unchanged extensions with margins tending to infinity would
give deep copies of the full word, since those margins also avoid
all failing sites. The shorter copies need not carry the p bits
in this test. The argument does not force even one of the 3h matches outside its designated offset.
