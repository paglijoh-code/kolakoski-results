# Consecutive returns to a band meet every large distance scale

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** Assume the history at cut 3 has a later exact match and is determined among later cuts by finitely many bits. Either every band has bounded return gaps and K has finitely many histories, or the recurrent gaps of every sufficiently deep band meet all large multiplicative intervals of a fixed ratio.

**Status.** The proof was independently checked by hand. The hypotheses and consequences are stated separately.

**Disclosure.** These results were discovered with AI research tools, directed by the author.

---

K starts 122112… and lists its own run lengths. Write P(x) for the
sum through site x, λ=P−1, ρ=P+1 and C(x) for the parity list of
x,P(x),P²(x),… . A band W_s has cuts [A_s,B_s]=[λˢ(3),ρˢ(3)]
and letters K(A_s,B_s], on sites A_s+1 through B_s. Use s≥1
for occurrences of this ordinary word. Count a start by the cut
immediately before the word.

Suppose some y>3 has C(y)=C(3), and for some h≥1 every cut after 3
matching the first h bits of C(3) has this same whole history.

Take two consecutive starts u<v of W_s in K, allowing overlap.
Their distance v−u belongs to G_s if the word from cut u through
the end of the second occurrence recurs arbitrarily late in K.
This forces the corresponding two starts to be consecutive there
too, since any intervening start could be read inside that word.

**Claim.** Every W_s recurs arbitrarily late. Exactly one of these
two cases holds.

1. Every W_s has bounded distances between consecutive starts,
   with a bound allowed to depend on s. Then K has only finitely
   many histories.
2. For every s≥h the distances are unbounded. There is one constant
   C>1 independent of s such that for every s≥h and every sufficiently
   large integer n depending on s, G_s meets [n,Cn).

In particular the second case holds if any one band has unbounded
distances, or if K has infinitely many histories. There is no
assumption about the number of types which can return to a given
type. The hypothesis gives no decision between the two cases.

## Which returns recur?

The padded image of [u,v] is [λ(u),ρ(v)]. It has the complete
runs numbered u+1 through v between two single letters, the last
of run u and the first of run v+1. A copy with the same full
starting history gives a copy of the padded word and its histories.
Indeed the first bit fixes the colours and the history at P(u)
drops this bit. Across a common letter e, a history with first bit i
flips that bit and its tail crosses 1+i exactly e times. This follows
from the run rule and is bijective at every precision by induction.
Thus histories can also be moved back across the left pad.

Call an age occupied if its band contains a cut marked C(3).
If m is occupied then W_{s+m} contains a copy of W_s with all
its histories, by padding this cut s times. In particular occupied
ages add. Since A₁=4, B₁=6=A₃, monotonicity gives B_j≥A_{j+2}
for j≥1. Also A_j tends to infinity since λ(x)>x for x≥3.
The bands therefore cover every later cut and every sufficiently
late cut is in two consecutive bands. Our y gives a positive occupied
age, hence arbitrarily large ones by addition. The corresponding
cuts escape, so two consecutive positive ages k,k+1 contain the
same cut marked C(3). All sufficiently large ages are occupied by
taking sums of k and k+1. This proves recurrence of each W_s.

Fix s. Pad that shared marked cut j−k times. W_j and W_{j+1}
share a copy of W_{j−k}, hence a copy of W_s for all large j.
If a start u of W_s satisfies A_j≤u<A_{j+1}, the shared copy
gives a start strictly after u ending by B_j. The immediate
successor of u in the list of starts, meaning the first start
greater than u, also ends by B_j. Thus the whole return including
both words is inside W_j and recurs arbitrarily late. Only finitely
many pairs at this fixed s can fail the test for G_s.

## The first distance reaching a threshold

At every start x>A_s of W_s the whole starting history equals
C(A_s) if s≥h. Indeed the outer changes in a padded word recover
the two boundary runs, possibly with the changes coincident.
The first colour recovers the parent cut parity. Crossing the
first pad moves any matched bits to the first boundary, where
prepending that parity gains a bit of precision. Reading the
complete runs recovers the parent word. The recovered start stays
strictly later by strict increase of λ. After s such steps, we
have a cut after 3 agreeing through s bits. By hypothesis this
is exact, so padding back gives all histories as asserted.

Suppose for one s≥h the distances are bounded. Since the history
at every late start is fixed, every late cut has one of finitely
many histories, by crossing a bounded number of letters. Further,
each r-fold padded image of such a start is a start of W_{s+r}.
The map x↦λʳ(x) increases and multiplies distances by at most 2ʳ.
Thus every higher band has bounded distances. Every lower band
is a subword of some such higher band by eventual occupancy, so
also has bounded distances.

Otherwise fix s≥h. Fix once and for all a positive occupied age m
independent of s. Select one copy of W_s in W_{s+m}, with offset
δ_s from its left cut. On starts x>A_s the map

    f(x)=λᵐ(x)+δ_s

gives another start, by exact padding. It is strictly increasing,
f(x)>x and f(v)−f(u)≤2ᵐ(v−u). It need not preserve consecutiveness.

Take the first consecutive pair c,c′ of starts with c′−c≥n.
As n tends to infinity, c tends to infinity since each fixed gap
is finite. For all large n the distance belongs to G_s by the
first part and c is beyond the first value of f. Choose successive
starts u,v with f(u)≤c<f(v). Then u<c, so v−u<n by the choice
of c. As f(v) is a start, c′≤f(v). Consequently

    n ≤ c′−c ≤ f(v)−f(u) ≤ 2ᵐ(v−u) < 2ᵐn.

This gives case 2 with C=2ᵐ. □
