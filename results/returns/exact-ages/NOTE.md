# The first positive age of a unique exact placement

**Author:** Johnny Paglino

*Version 2.*

**Abstract.** Exactly fourteen empty or one-letter seeds starting at cuts ≥4 have growing band overlaps. None admits an exact placement at ages 1 through 10. With at most one exact placement per band, the positive ages, if any, are precisely the positive multiples of their smallest member.

**Status.** Finite checks and conditional results. Existence of a positive exact age is open.

**Disclosure.** Developed with AI research tools directed by the author. The component proofs received independent hand review. The finite tables were independently replayed.

Use K=122112…, P its prefix sum and C(x) the sequence of parities
of Pⁱ(x), i≥0. A p-match to a cut means agreement of these first p
bits, with **no** neighbouring letter test. Write [i,j] for the
word of sites i+1 through j. A marked interval has supply if at
each precision a later copy matches its starting mark.

## Earlier-cut test

For 4≤a≤11 suppose y>a is a p-match to a with p≥15. Suppose any
cut z within ten of P(y) is a **14-bit** match to a. Then

* z<P(y), P(y)−z=P(a)−a and K(z,P(y)]=K(a,P(a)].
* z matches a through p−1 bits.
* y−1 is a p-match to a−1, and K_y=K_a.

If y first disagrees at t≥15 then z and y−1 first disagree at
t−1 and t respectively. The conclusion works also for exact ties
with exact agreement in the conclusion.

Indeed C(P(y)) matches C(P(a)) through p−1. Use the finite check
below in either order. The true word follows, and walking over it
backwards transfers the match to z. The word has at least two
letters, and its last two tell whether run y has length one or two.
This recovers K_y=K_a. Walk left once from y. All these walks are
bijective at every finite precision, so preserve first disagreement.

Thus in each [single-chain case](../one-defect/NOTE.md#eleven-necessary-alternatives) under failure of supply at cut 3 **every sufficiently
deep later match to a has no 14-bit match to a anywhere in the
21 cuts about its image**. Otherwise the earlier cut has supply,
contrary to the first left endpoint a (or failure at cut 3 if a=4). This does not
prove that the second visit exists.

## Short check

Run [check.sh](check.sh) to compare [the program](code/bridges.py) with the [expected tables](expected/bridges.out). For each ordered pair (i,j), a bridge is a
binary word on 1,2 with no triple whose walk takes the specified
prefix of C(i) to that of C(j). In every row the bridges through
the radius are precisely K(i,j] when 0≤j−i≤radius, and none otherwise.

| Bits | Radius | Pairs, both orders | Count | Bridges |
|---|---|---|---:|---:|
| 17 | 10 | all cuts 0 through 40 | 1681 | 396 |
| 17 | 12 | endpoints of the eleven candidate failures | 22 | 11 |
| 14 | 10 | a and P(a), 4≤a≤11 | 16 | 8 |

The code computes the marks by actual prefix sums,
checks one-letter moves along K, then tests all 463 or 1217 words
including the empty one. For a letter d the walk flips the first
bit b and acts on the tail by crossing 1+b exactly d times. Indeed
these are the d sites of the corresponding run. This recursion
proves bijectivity by induction on precision. See also [transport](../signed-gaps/NOTE.md#transport). The second row uses
the [eleven failures](../one-defect/NOTE.md#eleven-necessary-alternatives) only for the finite list of endpoints.

## At an actual short failure

For any checked pair i<j within radius, joint supply is equivalent
to arbitrarily precise later matches to i with a match to j within
the radius at just the fixed table precision. The second cut is
forced to be exactly j−i later and is upgraded to full tested
precision by walking. The converse uses an actual joint witness.
One can equally start at the right cut and walk backwards.

In particular take one of the eleven candidate failures [i,j]
and assume it indeed lacks supply. The arms [i,j−1] and [i+1,j]
have positive lengths at most two. Pad each n times, sending
[l,r] to [P(l)−1,P(r)+1]. For all sufficiently large n, take
any ordinary later copy of each padded arm. Then the copies
are disjoint, with at least

    8 + (4/3)^n

intervening sites. One copy may even stay at its original position
if the other is later.

To see this, strip the pads and read complete runs n times. This
recovers copies of the arms in their original order of sites with
n bits at both ends by the walk, strictly later for any translated
copy. See [placement and residues](../occupied-ages/NOTE.md#placement-and-residues) for the decoding. Let y
be the recovered left arm's start cut and z the right arm's end
cut. If |y−z|≤12 the true bridge forces a common translation,
necessarily later, giving the prohibited joint match as soon as
n reaches 17 and the rejection precision. Hence |y−z|≥13. Even
subtracting both arm lengths leaves a gap g≥9. Padding takes it
to at least g+floor(g/3)−2 by absence of 111. Subtract eight to
obtain growth by a factor at least 4/3. The copies need not be
in the same relative order as the originals.

This gives a separation for **different** arm words, not a
bound on the number of returns of either word by itself.

## Unique exact placements realize their greatest common divisor

Let K list its own run lengths, P be prefix sum, C(x) the successive
parities starting with x, and [x,z] the sites x+1 through z. Fix
J=[a,a+d] with a≥4, d=0 or 1. Its bands U_i=[l_i,r_i] start
with U₀=J and iterate the padding rule [x,z]↦[P(x)−1,P(z)+1].
Assume r_i−l_{i+1} tends to infinity.

Write E for all ages i≥0 with a copy of the seed word in U_i
at a cut y_i having C(y_i)=C(a) in full. Suppose E contains
positive ages, with gcd g, and every such placement is unique
within its band.

**Then E consists of exactly the nonnegative multiples of g.**
No isolation threshold, reversal or omission is required.
For every seed under these hypotheses **g≥11**, as shown below.

## Exact translations

For h in E, padding the occurrence at y_h moves U_i inside U_{i+h}
by the translation

    D_i(h) = Pⁱ(y_h)−Pⁱ(a).

All marks agree throughout this copy. Indeed the run lengths and
colors and both pads agree at every step. At the central cuts the
unused mark bits agree. Walk across the identical letters by the
bijective column rule above. Prefix summation
from the centers gives, for every cut v of U_i,

    P(v+D_i(h)) = P(v)+D_{i+1}(h).

In particular E is additive and y_{i+h}=y_i+D_i(h) for i,h in E
by uniqueness. All sufficiently large multiples of g are in E.
Indeed a finite subset realizes the gcd. Divide by g and reduce
modulo one positive generator. The residues attained by sums form
a subgroup of the finite cyclic group, hence all residues. Add
copies of the generator to representatives of these residues.

## Filling the missing age

For large n divisible by g both margins y_n−l_n and r_n−y_n
tend to infinity. If g>1 this follows since neither adjacent
band contains the placement and the overlaps grow. If g=1 a
placement shared by two adjacent bands h,h+1 would give identical
translations D_i at those two shifts for every i. Hence
y_{i+h}=y_{i+h+1} for all sufficiently large i. The starts
would be eventually constant while l_i diverges. So again the
placement cannot lie in either adjacent band.

The difference P^g(y_n)−y_{n+g} is constant for all sufficiently
large multiples n of g. Indeed adding any h in E translates both
terms by D_{n+g}(h), using the displayed identity g times for the
first term and uniqueness for the second. Any two such n can be
moved to a common age by sufficiently large multiples of g.

It follows that **both margins increase** from n to n+g for large
multiples n. A segment of width w gains at least floor(w/3) sites
on expansion since 111 is absent, and subsequent expansions never
shrink it. Apply this to both margins about P^g(y_n) with padding
at the exterior ends. Moving the center to y_{n+g} costs at most
the fixed absolute difference.

Translate U_n and U_{n+g} into a common later band using two large
exact shifts. They send y_n and y_{n+g} to the same cut by uniqueness.
The margin comparison now places the entire U_n inside the translated
U_{n+g}, so U_n occurs inside U_{n+g}. This holds for arbitrarily
large n divisible by g, without assuming g in E.

Decode the copy n times. Each step uses the changes at both pads
to read the interior complete runs and the parent cut parity. The
parent lies in the containing parent band and a matched precision
gains one bit by moving the mark to the first change. For the
padded empty parent there is just one change. Thus J has placements
in U_g through arbitrarily many bits. This one finite band must
contain an exact placement. Additivity finishes the proof.

## All seeds with growing overlaps

This calculation, new in version 2, uses no supply or uniqueness assumption. Write q_i=l_{i+1}−r_i for the signed gap. Then

    q_{i+1} = P(l_{i+1}) − P(r_i) − 2.

If q_i≤0 then q_{i+1}≤q_i−2 and the overlaps tend to infinity. If q_i≥6, absence of 111 gives q_{i+1}≥q_i+⌊q_i/3⌋−2≥6, precluding contact forever. At age zero the gap is the number of twos through a minus 1+d. There are eight twos through site 15, so a≥15 is excluded.

For 4≤a≤14 the [finite check](code/overlaps.py) follows both lengths until the first exit from gaps 1 through 5. The [trace](expected/overlaps.out) gives the age and the two endpoint cuts at exit. The largest endpoint used for these exits is 994. The complete list with growing overlaps is

| Seed length d | Starting cuts a |
|---|---|
| 0 | 4 through 9 |
| 1 | 4 through 11 |

These fourteen seeds concern overlap alone. The [eleven maximal-chain candidates](../one-defect/NOTE.md#eleven-necessary-alternatives) have additional requirements.

## Excluding the first ten positive ages

All fourteen seeds have a+d≤12. Iterating the increasing map P+1 from 12 bounds their first ten right endpoints by

    20, 31, 47, 72, 109, 165, 249, 374, 563, 847.

The left cut strictly advances. For each a from 4 through 11 the same check compares its first 17 mark bits with every later cut through 995. No comparison agrees. Thus even a 17-bit placement at ages 1 through 10 is impossible. Run [check.sh](check.sh) to reproduce both computations.

Under the uniqueness and existence assumptions the first positive age equals g, so g≥11. If the additional hypotheses and reversal closure of [the sparse reversal theorem](../sparse-reversal/NOTE.md#hypotheses-and-conclusion) hold, g is even and therefore at least 12. Neither bound is asserted to be sharp.
