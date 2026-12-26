# Periodic split heights and jumps in the first pair of occupied ages

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** In a single chain, an exact seed return makes the finite first disagreements eventually periodic. Under transitivity and omission of a smooth word, either sufficiently precise placements are exact or the first pair of nearby occupied ages makes arbitrarily large jumps.

**Status.** Conditional results. Neither a positive exact age nor transitivity is established here.

**Disclosure.** Developed with AI research tools directed by the author. The component proofs received independent hand review.

## Setting

Let K=122112… be its own sequence of run lengths. Write P for the prefix sum through a cut and C(x) for the parities of x,P(x),P²(x),… . An interval [x,y] carries sites x+1 through y. Supply means that at every finite precision there is a later copy matching that many initial bits of C(x). Assume some finite prefix of C(3) has no later match and the maximal supplied intervals starting at cuts ≥4 form [one of the eleven chains](../one-defect/NOTE.md#eleven-necessary-alternatives).

The seed J=[a,a+e] has length e=0 or 1. Its bands U_i are obtained from U₀=J by repeatedly padding [x,y] to [P(x)−1,P(y)+1]. Successive overlaps tend to infinity since after contact each padding gains at least two shared sites. The seed has [arbitrarily late marked copies](../meeting-defects/NOTE.md#two-conventions-for-marked-returns). The set S_p consists of ages i≥0 with a copy of the seed word in U_i matching C(a) through p bits. Exact placements match all bits. A split at t means a later copy matching exactly t bits, starting with bit zero.

In the arguments using omission, assume K omits a smooth word. By [Corollary 0.3 and Lemma 2.1](../../structure/omission-markers/NOTE.md#2-two-return-rank-and-the-cap), two-return rank is bounded. Mixed words have rank at least zero. Rank passes to containing words. Two pairs of equal factors of rank at least r with independent intervening letter counts modulo two give rank at least r+1. The pairs may repeat different factors.

## An exact return and the residues of split heights

Transitivity is unnecessary in this part. Assume one positive age k contains an exact seed placement. The
sets S_p modulo k decrease and stabilize. Let d be the gcd of k
and the stable residues. Use L_r for the words inside bands with
ages congruent to r modulo d. Indices of these languages are cyclic. The divisor d uses finite matches at arbitrarily high precision. It need not be assumed equal to the greatest common divisor of exact ages.

**There is a set B modulo d with the following properties.**

* The seed split heights are exactly the nonnegative integers with
  residues in B, apart from possibly finitely many **extra** heights.
* r lies in B exactly when L_{r+1} is closed under exchange of 1
  and 2.
* For every occurrence of any subinterval in U_j, including empty
  cuts, and every t≥0 with j+t in B modulo d, there are arbitrarily
  late copies splitting at t. No early exceptions are needed here.
  In particular if d=2 and B is nonempty then each occurrence inside
  U_j ∩ U_{j+1} has **every** finite split height.
* If K omits a smooth word, B has no two cyclically consecutive
  residues, including a self-adjacency when d=1. Thus unbounded
  finite seed disagreements alongside an exact placement require
  d≥2 under omission.

The hypotheses do not assert that B is nonempty. In the unique
isolated case of [the sparse reversal theorem](../sparse-reversal/NOTE.md#hypotheses-and-conclusion) it is empty.

## Availability within a class

The stable residues form an additive subgroup. To add two, at any
large precision p first take an inner placement in U_i at precision
p. Use the other residue at precision p+i to translate U_i,
retaining p bits. This gives the sum in S_p modulo k. Use finiteness
and 0 to conclude the subgroup assertion. Thus all multiples of d
modulo k occur at every precision. At all sufficiently large
precisions every member of S_p is divisible by d.

A fixed marked occurrence in U_j therefore transfers, retaining
any specified finite precision, to **every sufficiently large**
U_m with m congruent to j modulo d. Choose one shift in each
necessary residue modulo k at precision above j plus the requested
precision, then add the exact shift k repeatedly. Finite lists in
one class can be placed together, without requiring the same shift.
This uses [transport and placement](../occupied-ages/NOTE.md#placement-and-residues).

## Exchange and decoding

Define B by the residues of seed splits occurring at unbounded
heights. For r in B choose arbitrarily large such t. A witness
lies in a band U_i since the uncovered possible seed starts form
a finite set and each start has at most one finite split height.
Take t large so i is divisible by d. Padding the witness t times
gives U_t with opposite starting parity. Padding once more thus
gives the exchange of U_{t+1} in U_{i+t+1}. Every word of L_{r+1}
lies in U_{t+1} for all sufficiently large such t. This proves
exchange closure.

Conversely suppose L_{r+1} has exchange closure. Let j,t≥0 with
j+t congruent to r. The exchanged U_{j+t+1} occurs arbitrarily
late in that same class. Strip one pair of pads. The complete
interior runs recover U_{j+t}, with starting parity opposite
to its original one by the exchanged pad color. This also works
when the interior is empty. Stripping t further times gives
a copy of U_j with agreement through exactly t bits. At each
step a common pad restores one bit, and moving to the cut after
the pad by the bijective letter walk preserves the previous exact
agreement length. Every corresponding cut inside U_j inherits
that same first disagreement. Decoding a fixed number of times
preserves arbitrarily late starts. Taking j=0 proves the first
two claims, and using general j gives the third.

## Restriction under omission

In each residue the ranks of U_i eventually attain the maximum
for that class by availability.
Suppose r and r+1 both lie in B. Choose a large t in residue r
with U_t of maximal class rank. Seed splits at t and t+1 give two
copies of U_t by padding t times. Their bands are in the same
class as U_t since the witnesses can be taken late and their
ages are divisible by d. The first copy differs from the original
by an odd displacement. The second has even displacement with odd
difference of prefix sums. Place all three together preserving
two bits. The two difference vectors (u,v) map to letter counts
(v,u+v) modulo two, so they increase rank inside the same class,
a contradiction.

## When the recurrent hull is transitive

Now assume positive-shift transitivity of the two-sided hull of words occurring arbitrarily late in K, together with omission of a smooth word. We allow either possibility for the existence of an exact placement at positive age. By [the transitivity test](../occupied-ages/NOTE.md#transitivity-for-positive-shifts) each S_p contains consecutive ages, and any finite list of marked band factors can be placed together with any specified finite precision.

## Alternatives

Either a positive-age exact seed placement exists and **every**
sufficiently precise placement is exact, or no positive-age exact
placement exists and finite splits are unbounded. In the second
case let

    m(p) = min {k>0 : k in S_p},
    s_G(p) = min {k>0 : k,k+d in S_p for some 1≤d≤G}.

Here S_p is the set of ages whose U_k contains a seed placement
through p bits. For every fixed positive integer G there are
arbitrarily large p with

    s_G(p) − s_G(p−1) ≥ p − O_G(1).

Each such strict increase requires a split at p−1. This concerns
two occupied ages. No such jump for m alone is asserted. But if
m(p)/p tends to finite α, then for every fixed β>0 with αβ<1
there are arbitrarily large p with

    #{m(j) : p≤j≤(1+β)p} = o(p)

along a subsequence. Thus a regular linear first-age law would still
need long stretches with very few distinct first ages.

## The same offset at every split

Take the maximum R of the two-return ranks of U_i. This is finite
by the rank cap above.
Call ages attaining R high and others low. Rank starts at zero on
mixed words. Two pairs of equal factors of rank at least r with
independent intervening letter counts mod 2 give rank at least r+1.

Across *all* band placements of repeated rank R factors, differences
of the first two mark bits lie on one line over the two-element field.
Indeed move any two pairs into a common band retaining two bits by
the transitivity test. The difference (u,v) of cut and prefix-sum parities
gives count vector (v,u+v), an invertible transformation. Two
independent differences would increase the rank, even if the two
pairs repeat different words.

At a sufficiently late split t, the witness lies in some band (only
finitely many possible starts are uncovered). Expanding t times
gives a translated U_t inside another band with odd displacement.
Expanding t−1 times instead gives a translated U_{t−1} with first
mark difference (0,1). The central disagreement moves to the
starting cuts by the bijective column walk. If the common line is
vertical, t is low at every such split. Otherwise t−1 is low at
every such split. When there are no nonzero high differences choose
either line. This argument uses the whole bands, without requiring
a witness in an intersection.

There are arbitrarily late arbitrarily long consecutive high runs.
From any finite run of high ages, two consecutive occupied shifts
at precision exceeding its right end shift that run both ways,
lengthening it by one. Such pairs can be taken positive by taking
the precision large and translating the pair once more into later
bands, retaining the required precision. Start from one high age.
A positive exact placement at age k would repeat a run of k highs
to cover the tail. Hence it excludes unbounded splits. Conversely
bounded splits force exact placements by arbitrarily late marked
supply. This proves the alternatives.

## Pulling back a cluster

Now splits are unbounded, so lows occur infinitely and m(p) tends
to infinity by finiteness of each band. Fix G. In this argument a denotes a block start and d a distance between shifts. Group successive
low ages into clusters by allowing differences at most G. All
clusters are finite by arbitrarily long high runs. Choose a fixed
block of G highs starting at a and arbitrarily late clusters with
first and last lows t,u such that no earlier cluster after a has
larger span. If spans are unbounded use new records. Otherwise
choose a after all exceptional larger spans and take the largest
recurring span.

Take p least with s_G(p)>t−a−G, and put b=s_G(p−1), c=s_G(p).
These thresholds tend to infinity, so take b>G. The high block
shifts by c, with its last index at least t. Its first index must
exceed u since a block of G highs cannot pass any low or fit between
two members of the cluster. Thus c≥u−a+1.

Take the two shifts b,b+d at precision p−1 with 1≤d≤G. If
u−b≤p−1, every cluster member pulls back by both shifts to a low,
since a high there would shift forward to a low. The earliest index
is at least a by choice of threshold. These two translated sets
belong to one cluster since corresponding terms differ by d.
It starts before t, hence belongs to an earlier cluster (it cannot
cross the separating high run). Its span is at least u−t+d, a
contradiction. Hence b≤u−p and c−b≥p−a+1.

Finally if m(p)/p tends to α, along these jumps every first age in
the indicated interval is below s_G(p) for large p, since

    m(⌊(1+β)p⌋)−m(p−1) = αβp+o(p) < p−a+1.

Different values must be more than G apart, being members of S_p
below its first close pair. Let G grow along a diagonal subsequence.

Here two different visits may supply the shifts. Neither unbounded
splits nor transitivity has been proved for an actual surviving seed.
