# Marked returns at the starts and turns of even-site paths

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** Under the strong row bound, all paths acquire marked returns after a uniformly bounded delay. Testing only the second site of 11221 when it belongs to the path domain suffices for eventual returns at all sites. The fourth site of 12211 gives a separate test. A turn through 11 also recovers an earlier cut.

**Status.** Conditional results. Neither the row bound nor the existence of arbitrarily late failures is established. The tests do not settle recurrence of the Kolakoski sequence.

**Disclosure.** Developed with AI research tools directed by the author. The arguments received independent blind review. The finite cases are checked by hand.

K = 122112… lists its own run lengths. Run x has colour 1 for odd x
and 2 for even x. P sums through x, λ=P−1 and ρ=P+1. The history C(x)
at cut x lists parities of x,P(x),… . Strong supply of [a,b] means
arbitrarily late copies of the letters at sites a+1 through b matching
the first p bits at the starting cut, for each p. Strong supply of a
site e refers to [e−1,e].

**Row hypothesis.** There is a uniform bound on the number of pairwise
site-disjoint nonempty intervals failing strong supply in any one row
(P^i(2),P^(i+1)(2)]. This is an open premise. Finite liminf F(n)/n
suffices, with F counting words of positive finite multiplicity.

Let E consist of even sites e with K_e=1 and P(e) odd. There is exactly
one site G(e) in E among P(e)−1 and P(e)+1. Call the choice L and R
respectively. Indeed run e is a singleton 2. Its two neighbours are
even sites carrying 1. Their P values differ by 2+1, hence exactly
one is odd.

**Claims under the row hypothesis.**

* For every sufficiently late e in E, opposite choices at e and G(e)
  force strong supply of the site G²(e).
* There is a fixed h such that G^j(e) has strong supply for every e
  in E and every j≥h. In particular take e=10. The path starts
  10,14,22,32,46. The threshold is not given. Applying the first
  assertion at 10 would require knowing it is in range.
* Independently of the signs, the centre of every sufficiently late
  22122 has strong supply as a single letter. The whole five-letter
  word is not claimed to have marked supply.

## Actual gaps

Use the gap input of [the paired itinerary](../even-double/NOTE.md)
and [the signed gap classification](../signed-gaps/NOTE.md).
Every sufficiently late unsupplied site lies in a gap (u,v] of four
sites between maximal strongly supplied intervals. Its successor gap
is (ρ(u),λ(v)]. The words alternate between D=1221 and either X=2211
with u even or Y=1122 with u odd. We may take late gaps to have a
preceding gap, by the finite chains of the signed gap argument.
At both ends of a gap the adjacent exterior site is a pad. In
particular it differs from the next site farther outside. In the
successor, the last two sites up to ρ(u) and the first two sites
after λ(v) have strong supply as parts of the padded flanks. Indeed
even a supplied bare cut gives both pad sites. This uses ordinary
pad transport, as in [Transport](../signed-gaps/NOTE.md#transport).

An E site inside the gap must be the first or last, by inspection
including the indicated parities for X and Y. If first, P(e)=ρ(u).
Only R can stay unsupplied, and then G(e) is first in the successor.
If last, P(e)=P(v). Only L can stay unsupplied, and then G(e) is
last in the successor. Strong supply at e always passes to G(e)
because both choices are in the pad of [e−1,e]. Thus if G²(e) lacks
strong supply, all three sites lack it and both steps take the same
side. This proves the first claim.

A singleton 1 inside a gap can only be at an edge of D. Its neighbour
outside the gap is then a singleton 2 by the pad property. This rules
out the centre of 22122 and proves the third claim.

## A uniform delay

By [A change of direction and Dekking’s conjecture, §2](../../structure/stopped-runs/NOTE.md), arbitrarily long runs of one choice on these paths imply recurrence of H, the tail of K beginning at site 3. This implication uses no row bound. With H recurrent, late ordinary copies of every fixed iterated pad decode to the required marked copies, since λ(2)=2.

Otherwise runs have a common finite bound. Since G(e)>e, every path reaches the late range in uniformly bounded time. The next turn then supplies a site within a bounded number of further steps. Supply passes to each successive site. This proves the second claim, leaving the initial segment of each path open.

## Two tests at path starts

The following are equivalent under the strong row bound.

1. Every sufficiently late site has strong supply.
2. In every sufficiently late 11221 whose **second** site belongs to E, that site has strong supply.
3. In every sufficiently late 12211 whose **fourth** site belongs to E, that site has strong supply.

In particular the shorter tests at the last 1 of 1122 or the first 1 of 2211, respectively, also work.

**Proof.** A site y in E has a G-predecessor precisely when an adjacent 2 is a singleton. In one direction this is the run emitted by its predecessor. In the other direction, if the singleton is run r then r is even, Kᵣ=1 and P(r)=y±1 is odd. Since y lies in E, G(r)=y. There cannot be two such neighbours, as that would give 12121, with three consecutive complete singleton runs. Neither specified site in 2 or 3 has a G-predecessor.

Suppose there are arbitrarily late failing sites. Use a persistent true gap chain (uᵢ,vᵢ] with four unsupplied sites. Its words alternate between D=1221 and X=2211 or Y=1122. Set bᵢ=uᵢ mod 2. The step from D preserves b and produces X for 0 or Y for 1. Thus a switch can occur only in a step into D.

Both directions of switch occur infinitely often. In fact constant stretches have bounded length. If they were unbounded, even right endpoints following λ would give arbitrarily long H prefixes or odd left endpoints following ρ would give reversed ones. For the first assertion write E₁ for alternating expansion beginning in colour 1, use H=2 E₁(H) and read forward from the last site of an even run. For the second read backward from the first site of the run after an odd cut. Each step changes length n to one plus the sum of H's first n letters. Start at zero. Reversed prefixes at late sites give the forward ones too by enclosing a reversed copy in a longer H prefix and reversing the longer prefix at a late site. Hence H would be recurrent. Recurrence supplies every site ≥3 by taking late copies of its iterated pads and decoding, as λ(2)=2. This contradicts the failing chain.

* A switch 0 to 1 comes from X. The expansion is 11 22 1 2. Removing the two outside sites leaves D at an odd left cut u. Its first 1 is the second site of 11221, including the left pad. This site e=u+1 is even and P(e)=ρ(u) is odd since the next gap after D keeps its bit.
* A switch 1 to 0 comes from Y. The expansion is 2 1 22 11. Removing the outside sites leaves D at an even left cut u. Its last 1 is the fourth site of 12211, including the right pad. This site e=v is even and P(e)=λ(v)+1 is odd by the same paired-bit rule.

These unsupplied sites contradict 2 and 3 separately. The forward implications are immediate. This proves the equivalences.

**Every other sufficiently late E site with no G-predecessor has strong supply.** Indeed, take the threshold past the initial gaps of the finitely many chains, by the finite chain property. In D the only possible E site is the last if b=0 or the first if b=1. If the incoming step did not switch, X emitted an exterior singleton 2 on the right or Y emitted one on the left, respectively. In X only the last site can be in E, and in Y only the first. Their incoming expansions of D are 1 22 11 2 and 2 11 22 1, respectively, again putting a singleton 2 next to the candidate. Thus an unsupplied E site with no predecessor must come from one of the two switches above.

## What can be recovered at a turn?

Put y=G(e). A turn means opposite choices at e and y. For every sufficiently
late e in E the following hold.

1. At a turn with y in a double 11, the site y has strong supply.
   For L then R this also gives strong supply at **bare cut e−1**.
   For R then L it gives strong supply at **bare cut e**.
2. At any turn where y lacks strong supply, y is a singleton in D=1221.
   For L then R the outside [y,y+2] carrying 21 has strong supply.
   For R then L the outside [y−3,y−1] carrying 12 has strong supply.
   Such failures occur arbitrarily late if and only if arbitrarily
   late sites lack strong supply.

These conclusions concern actual marked copies. In particular the
copies of y in (1) pad to the whole 121 centred at P(y), with G(y)
on the correct side. The initial turn e=10, y=14, G(y)=22 has type
L then R through 11. We do not know that it is in range.

### The middle site

Use finiteness of the maximal
width-one roots under the premise, by [the finite-root argument](../signed-gaps/NOTE.md#finitely-many-roots-under-the-count-hypothesis).
If cut 3 has strong supply, its pads cover the late tail with growing
overlaps and give all the late conclusions directly. Otherwise the
cited finite-root case applies. A maximal supplied interval of width
one cannot be a pad since even an empty middle pads to width two.

Suppose y fails. Then e fails, and by the edge argument above the step stays first
in successive gaps for R or last for L. The gaps are (u,u+4] and
the next left cut is ρ(u). They alternate between D and X=2211
with even left cut or Y=1122 with odd left cut, chosen by the parity
at D. Each word has sum six.

In an X gap a last site in E has odd P value. Thus the following
D has even left cut, and the next X has even left cut too. The last
site of that D has odd P value, so the step from X to D stays last
by L. In Y a first site in E has odd P value equal to the next left
cut. The following D and Y both have odd left cuts, so the first
site of D is in E and the step stays first by R. Hence y cannot
be in X or Y at a turn.

It follows that y is last in D for L then R, first for R then L.
The exterior neighbouring letter is the singleton 2 centred at P(e).
It and the next exterior 1 lie together in a supplied pad of the
previous endpoint. The inside neighbour in D is 2. This proves the
singleton and outside claims, hence also supply for a turn through 11.

### The earlier cut

In the L case y=P(e)−1=P(e−1) is the last 1 of 11 followed by
2. Either marked two-site extension gives the right-hand 12 across y.
Indeed the left-hand 11 forces the following 2. A 12 change recovers
the odd parent cut e−1 by reading the run boundary, retaining the
chosen precision by prepending the odd bit. For R, y=P(e)+1 is the
first 1 of 11 preceded by 2. Either extension gives the left-hand
21 across y−1, recovering the even parent e. We transport marks across
matching letters by the crossing permutations of [Transport](../signed-gaps/NOTE.md#transport).
The new parent positions still tend to infinity.

If neither extension has strong supply, the supplied site is itself
maximal, since strong supply passes to subintervals. This happens
only finitely often as noted above. This proves (1).

**At 14, without the row premise.** Given strong supply at site 14,
failure at bare cut 9 is equivalent to [13,14] itself being maximal.
Indeed a supplied extension gives cut 9 as just proved, and cut 9
pads to [13,15]. In that failure, every sufficiently accurate late
marked copy of the 1 is preceded by 2 and followed by 1, so is the
first 1 of 2112. At a copy ending at t, t−1=P(w) ends an even run,
and the following run has length 2. Thus we obtain arbitrarily late
copies of the history 0C(13) followed by the letter 2. A 1 after
this same history at every precision would supply C(9), since crossing
1 gives 1C(14)=C(9). We have not forced this other exit.

### The singleton exception really detects a persistent gap

If arbitrarily late sites lack strong supply, take one persistent gap
chain. Let a_i be the left parity at successive D stages. The full
left itinerary under ρ repeats each digit twice. It cannot be eventually
periodic. Indeed equal infinite itineraries determine equal histories
by undoing the crossings along ρ, one bit at a time. Periodicity would
give arbitrarily late exact copies at a D left cut with next letter 1,
contradicting the unsupplied first site.

Consequently 001 or 110 occurs arbitrarily late among the a_i.
Otherwise eventually an equal pair forces constancy, and if none
occurs the sequence alternates. For 001 take e last in the X between
the two even D stages. It belongs to E, and G(e) is last in the
second D, also in E. The last site of the next X is not in E because
it leads to the odd D. Thus L then R is a turn and y is unsupplied.
For 110 take e first in the Y between the two odd D stages. It is
in E and G(e) is first in the second D, whereas the first site of
the next Y is not in E since it leads to the even D. This gives
R then L. This proves (2). □
