# Paired parity steps at arbitrary cuts

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** Under a uniform bound on disjoint failures per row, a finite forbidden list describing the recurrent sign sequences forces every sufficiently late site to have arbitrarily late marked copies at each precision. Independently, arbitrarily long strings of zero signs imply recurrence from site 3.

**Status.** Both implications are conditional. Independent AI readers checked the paired-step argument and the zero case by hand. The count comparison follows directly from the linked results.

**Disclosure.** Developed with AI research tools directed by the author. The component proofs received independent hand review.

K=122112… is its own list of run lengths. Cut x follows x sites.
Let P(x) be their letter sum, λ(x)=P(x)−1 and ρ(x)=P(x)+1.
The history C(x) lists the parities of x,P(x),P²(x),… .
An interval [x,y] represents sites x+1 to y. Strong supply means
arbitrarily late copies of its letters and its first r history
bits at x jointly, for every finite r. Allow x=y, testing just
the history. The copies can depend on r.

At an arbitrary cut x≥2 allow the following step only when
x and P(x) have the same parity a, with even coded 0. Record a
and move to

    P²(x)−1   for a=0,     P²(x)+1   for a=1.

Let B consist of the infinite binary sequences for which every
finite prefix is read by these steps at arbitrarily late starting
cuts in K. Witnesses to a finite prefix need take only those
steps. There is no test on the starting word, the location relative
to a gap, or any further continuation. The definition makes B
closed and invariant under dropping a first sign, since the moved
cut escapes with the original one.

**Claim.** Suppose both of the following.

1. The number of pairwise site-disjoint nonempty intervals
   lacking strong supply inside any one row (Pⁱ(2),Pⁱ⁺¹(2)]
   is bounded independently of i.
2. There is a finite list of nonempty binary words such that
   an infinite binary sequence belongs to B exactly when it
   avoids every listed word at all positions. The list may be
   empty.

Then every sufficiently late single site has strong supply.
These are assumptions. No finite list has been obtained for K.

## Information carried by a step

Crossing e=1 or 2 at a cut with history ds flips its first digit
d and applies e crossings of 1+d to the remaining list s,
since the next run has that colour and length e. By induction
from precision zero a crossing acts bijectively on strings of
each finite length. The flipped bit recovers d and then one
can undo the crossings at the shorter precision.

Set b=P(x) for a permitted step. Immediately before and after b
the letters are 2−a and 1+a by the colours of runs x and x+1.
Thus if a=0, run b has length two and colour 2. If a=1, run b+1
has length two and colour 2. In either case moving from P(b) to
the cut specified in the step crosses the letter 2 in a known
direction. The history at P(b) is C(x) with its first two digits
aa removed. Consequently the sign a and q bits at the moved
cut determine q+2 bits at the starting cut, even at witnesses
selected with no letter test. By induction, r common signs give
2r common bits.

## A true failing gap

Use the strong version of the [gap classification](../signed-gaps/NOTE.md)
and the [paired itinerary](../even-double/NOTE.md)
under assumption 1. The precise input is this. If arbitrarily
late sites fail strong supply, there is an infinite chain of
intervals [u,u+4] of four failing sites, with successive left
cuts ρ(u). Start at D=1221. Alternate stages are D. If u at
a D stage is even, the next word is X=2211 with even left cut.
If u is odd, it is Y=1122 with odd left cut. Either is followed
by D.

At the central cut x=u+2 of D, b=P(x)=P(u)+3 is the next central
cut, so x and b have the same parity a. In X the initial pair
has sum four. Thus P(b) lies three sites after the next D left
cut and subtracting one gives its centre. In Y the analogous
sum is two, giving offset one, and adding one gives the centre.
The successive D centres therefore follow the permitted steps
forever, and they tend to infinity.

Every finite block occurring infinitely often on this sign path
begins some member of B. Take the suffixes at those occurrences,
and by successive pigeonhole choices take a limit agreeing on
each given number of initial signs infinitely often. These
agreements are at actual centres going to infinity, as required
in B. Hence each word forbidden by assumption 2 occurs only
finitely often on the path. Past the last such occurrence,
the entire remaining sign sequence is in B.

Fix the actual D centre x at this suffix. For every r the first
r signs now have arbitrarily late matches at arbitrary cuts.
The preceding calculation gives strong supply of the bare cut
x. But its image b=P(x) is inside the next four-site gap.
A match to C(x) with q+1 bits gives a match to C(b) with q
bits by dropping the first bit. It also matches the letter
just after b since this is 1+a. These copies are arbitrarily
late and q is arbitrary. That supplies the third site of the
next gap, a contradiction. □

## Long strings of zeros

**If the all-zero sequence belongs to B, then the tail H = K₃K₄… is recurrent.** This observation uses neither the row bound nor finite type. It is enough that arbitrarily long finite strings of zero signs be readable somewhere at cuts ≥2.

At a zero step from x, let b=P(x) and z=P(b)−1. Both x and b are even. Run x ends at b in colour 2, so K_b=2. Run b thus spells 22, with a 1 on either side. The moved cut z is the centre of an ordinary 1221. This holds without a letter assumption on x.

Now take r+1 consecutive zero steps, discarding the first to start at a centre x of 1221. Put s=x+2. At each of the remaining r steps the last two letters of 1221 give P(s)=b+3, hence λ(s)=b+2. Run x+1 has length 2 and colour 1, so K_{b+1}K_{b+2}=11. Hence

    λ²(s) = P(b+2)−1 = P(b)+1 = z+2.

Thus s and λ(s) are both even and λ²(s) is the next right endpoint. Iteration gives s≥3 with the first 2r terms of s,λ(s),λ²(s),… even. By [Three predecessors, §6.3, Step 1](../../structure/three-predecessors/NOTE.md), this implies recurrence of H. Equivalently, Lemma 9 there grows a prefix of H of length P^{2r}(2)−2 after λ^{2r}(s), which escapes with r.

## Consequences for the count of minimal losses

Use the [count M(n) of placements of minimal losses](../minimal-losses/NOTE.md). If the finite forbidden list exists, a finite lower limit of M(n)/log n gives the row bound by Section 3 of that note. The first implication above supplies all sufficiently late single sites, so Section 2 gives M(n) = O(log n).

The zero condition gives the stronger M(n) ≤ 1 by Section 1 of the same note. A finite forbidden list alone need not admit the all-zero sequence. Neither argument decides recurrence from site 3 for K.
