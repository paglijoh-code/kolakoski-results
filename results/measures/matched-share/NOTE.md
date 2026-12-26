# Matching expanded tiles and unique ergodicity of the smooth shift

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** In long smooth words over {1,2}, match equal ancestor letters when their expanded tiles are related by exchange of 1 and 2, optionally followed by reflection. Minimise the matched share of bottom sites over the words and take word length to infinity first, then expansion height. This limit is positive exactly when the smooth shift is uniquely ergodic, in which case the limiting share at each fixed height is 1. We also give a sufficient condition involving the sum of the finite-length shares divided by height. Whether these shares meet the criterion is open.

**Status.** Proofs by hand. An independent AI reader rebuilt the source proofs. We make no priority claim.

**Disclosure.** These results were discovered with AI research tools, directed by the author.

Use the two-sided smooth shift over {1,2}. Let C complement the letters,
R reflect about the origin and T shift. Write TV for total variation
distance with maximum 1. For a probability law ν set

    O(ν) = 1 − TV(ν,Cν),        ν* = (ν + Rν)/2.

Here and below a transformation applied to a law means pushforward.
This note concerns the limit in **word length first**, then height.

## The dichotomy

A two-sided row is smooth if its sequence of run lengths can be taken indefinitely over {1,2}. Start with a block of letters in any such row and expand it t times, choosing the first colour of each expansion, then alternating colours so the letters of the previous row become run lengths. An ancestor letter and the list of expansion colours at the left ends of its descendants specify its tile type. At fixed integer height t ≥ 1, pair disjoint tiles of the same ancestor letter whose colour lists differ only in the last entry. This exchanges the bottom letters. The second version also allows types related by reversing the expanded tile and then exchanging the letters. In both versions the share is the length of the paired tiles divided by the total bottom length. In each block, omit the first and last four ancestor letters from the matching. These margins cost a vanishing proportion at fixed t.

Let c_t(∞) be the limit as N grows of the least attainable share after optimal matching among blocks of at least N ancestor letters in the first version. Define d_t(∞) by allowing reversal. Then

    lim_t c_t(∞) = inf_μ O(μ),
    lim_t d_t(∞) = inf_μ O(μ*),

over shift-invariant smooth laws μ. In each line there are only two
possibilities.

* For c, if every ergodic μ satisfies Cμ=μ, then **c_t(∞)=1 at every
  height**. Otherwise the limit is zero.
* For d the same assertion holds with the alternative for each ergodic
  μ that **Cμ=μ or Cμ=Rμ**. The choice can depend on μ.

Thus even one strict deficit at a fixed height in this infinite-word
limit forces eventual decay to zero. A deficit in a finite word does
not do that. A uniform positive lower bound at unbounded heights would
force complement symmetry of all factor frequencies (for d, after
adding each factor to its reversal). Both imply uniform balance.
Both positive alternatives in fact imply unique ergodicity, as proved
below. The reverse implication from balance alone is not proved here.

## The observable at a bottom site

For fixed t, split the bottom row into runs, take their lengths and
repeat t times. No arbitrary origin in a higher row is needed. Record
the ancestor letter a covering site 0, the t colours z at its successive
left boundaries in expansion order, and the offset i of 0 in its final
tile. Denote this finite observable by P_t=(a,z,i). Runs are bounded
and recognizable from their neighbours, so P_t is local for each fixed
t. The tile word and length L(a,z) are determined by a,z.

Complementing the bottom row acts by J on z and leaves a,i unchanged.
Reflecting acts by reversing the tile, hence sends z to the list of last colours
at each expansion and i to L−1−i. Reflection reverses the list of run lengths at every level. These actions commute.
For an invariant μ every offset of a given type has the same mass
m(a,z), the mass of a tile start of this type. This follows by shifting
its start to the specified offset. In particular Σ L(a,z)m(a,z)=1.

Let p_t be the law of P_t and set

    F_t(μ) = 1 − TV(p_t,Jp_t)
           = Σ_{a,z} L(a,z) min(m(a,z),m(a,Jz)).

The sum counts both participants. It is precisely the length share of
the optimal matching at these frequencies. For the version with
reversal use F_t(μ*). Indeed, group types into orbits of tile reversal.
If J exchanges two orbits, every cross-pair is allowed, and symmetrizing
counts first gives twice the smaller total. If J preserves an orbit,
every pair within it is allowed. In a finite sample one unmatched
occurrence may remain per such orbit, negligible at fixed t. No
independence or ergodicity was used.

## Taking the two limits

At fixed t, c_t(∞)=inf_μ F_t(μ), and d_t(∞)=inf_μ F_t(μ*).
For the lower bound, expand the entire two-sided row with the prescribed colours at the block's left cut. Its bottom row is smooth because its first t derivatives are the rows used in the construction. Empirical laws along the whole bottom image
have invariant subsequential limits. Locality gives convergence of type
and offset frequencies. Removing four ancestor letters at each end
costs a vanishing fraction at fixed t, as does the rounding above.
For the upper bound take an ergodic μ, use a typical long bottom
interval and trim it to whole tiles. These give admissible ancestor
words of unbounded length. Ergodic laws suffice for each infimum by
concavity of F_t and linearity of symmetrization under ergodic
decomposition.

For a fixed μ, F_t(μ) decreases to O(μ). Indeed P_{t+1} determines P_t
by splitting its tile and locating the offset. The overlap is at least
O(μ) by projection. Conversely for fixed r the word on [−r,r] is
readable from P_t except within r sites of tile ends. The error has
probability at most 2r times the density of tile starts, at most
2r(3/4)^t. Indeed every long ancestor interval has at least a third
of its letters 2 up to rounding (no 111), so each expansion multiplies
length by at least 4/3 up to rounding. Take interval length to infinity
for fixed t. A minimum over individual tile lengths would be wrong
since a 1 can stay a singleton. Use one extra symbol for unreadable
windows. Under both μ and Cμ the same bound holds. Hence

    O(μ) ≤ F_t(μ) ≤ 1 − TV(μ_{[−r,r]},(Cμ)_{[−r,r]}) + 4r(3/4)^t.

Let t and then r tend to infinity. The finite-window distances increase
to full TV since cylinders generate the Borel sets (approximate in
μ+Cμ measure). This proves the claimed limit. The infima over t and μ
commute. Finally C and R preserve ergodicity, and distinct invariant
ergodic laws are mutually singular by their typical block frequencies.
Thus μ* and Cμ* for ergodic μ are either identical or mutually singular.
Ergodic decomposition proves the dichotomy.

## Both positive alternatives are equivalent to unique ergodicity

In fact the condition with reversal already implies that the whole
smooth shift has just one invariant probability law. Here is the
upgrade. Let Dμ be the stationary row of run lengths as seen at a run
start, that is, condition on a run start at the origin and list the
lengths with this run indexed zero. This induced return map preserves
the conditioned probability (the run towers partition the row space).
If μ is ergodic then so is Dμ, since an invariant event for the induced
map extends to one for the shift by taking the corresponding towers.
Moreover

    D(Cμ) = Dμ,       D(Rμ) = R(Dμ).

For the second identity reflection selects run ends in place of starts.
Sliding each selected start to the end of its own run preserves the
conditioned counts, one start per end, and reverses the list under
reflection. This works for arbitrary stationary laws.

If η is C-invariant, then conditional on the **entire** list of lengths
at a run start the starting colour is exactly fair. Complementation
exchanges the colours and fixes the list. Consequently η can be
recovered from Dη by expanding with an independent fair initial colour,
then weighting each expansion by its run length and choosing a uniform
offset. Indeed summing over all offsets counts every site once.

There is at most one law η for which all D^jη, j≥0, are C-invariant.
To see this, a specified t-tile start of type (a,z) has mass

    (2/3)^t · 2^(−t) · (1/2).

At each descent, restricting to the start of the specified run costs
the normalizing factor 1/mean length = 2/3, since the upper law is
balanced. Its prescribed colour costs 1/2 even conditional on the
whole upper row, including the event of an upper tile start. The
ancestor letter has probability 1/2. Hence the law of every P_t agrees
for any two such laws. The window estimate above proves equality of
the laws.

Now suppose the positive alternative for d holds. Every reflection-
invariant stationary law is C-invariant, since all μ* are. All its
derivatives are reflection-invariant too. Thus there is a unique
reflection-invariant law ν (existence follows by symmetrization).
If some ergodic μ differs from Cμ, the dichotomy gives Cμ=Rμ.
Then ν=(μ+Rμ)/2 is nonergodic, whereas Dμ is ergodic and is reflection-
invariant by the two identities above. This contradicts uniqueness
of ν. So all ergodic laws and hence all stationary laws are C-invariant.
Apply the preceding uniqueness argument to all of them.

Conversely uniqueness gives C-invariance and both shares equal to
one at every fixed height. In particular, if uniqueness fails, there
is a **single ergodic law** whose reversed matching share tends to
zero. This argument gives no rate for that law.

## Relation to other tests

By [Conditional criteria, Theorem 8 and Corollary 9](../keane-criteria/NOTE.md), uniqueness is also equivalent to a uniform sublinear difference between the counts of every fixed word and its reversal in long smooth words. It follows that a strict limiting matching deficit at even one fixed height forces a fixed word and a positive constant ε for which that count difference in absolute value exceeds ε times the length on arbitrarily long smooth words.

The [whole-tile matching problem](../../structure/whole-tile-matching/NOTE.md) concerns a different restriction. It uses earliest representatives at opposite parities in selected prefixes of K. The shares here use all eligible tiles and take the worst case over the smooth shift.

## A slowly vanishing finite-window bound would already imply uniqueness

Fix any B>1. For each t choose an integer n_t between 4 and B^t
(omit initial heights as needed). Let q_t be the **minimum at exactly
n_t ancestor letters** of the optimal matched bottom-length share over all smooth rows and expansion colours, with reversal allowed and the four-letter margins. If the shift is not uniquely ergodic, then

    Σ_j max { q_t : 2^j ≤ t < 2^(j+1) } < ∞.                 (1)

In particular Σ_t q_t/t = ∞ suffices for unique ergodicity. For example,
a bound q_t ≥ c/log t eventually with c>0 would suffice. This includes n_t=2^t. There is no assumption
on how fast fixed-height frequencies converge.

**Proof.** For a real observable f of radius r with |f|≤1, odd under C
and even under R, let A(K) be the supremum absolute average of f on
intervals of at least K sites in two-sided smooth rows. Set

    K_t = (6/5)^t,      M_t = (4B)^t.

In a full block of n_t ancestor letters the final length L satisfies

    L ≥ 2 + (4/3)^t (n_t−2).

Indeed a word of length m has at least (m−2)/3 letters 2. Iterate.
Thus n_t/L ≤ 2(3/4)^t. Matched tiles cancel f exactly at all sites
at distance at least r from their ends, since their words are
complements with optional reflection. Charge at most 2r sites per
tile for end errors. Charge at most K_t sites per tile for unmatched
short tiles. Each remaining unmatched tile has absolute sum bounded
by its length times A(K_t). In a bottom interval of length at least
M_t, group the ancestor letters into consecutive blocks of n_t.
The two incomplete blocks at the ends, including any cut tiles, occupy at most 2 n_t 2^t sites.
Consequently

    A(M_t) ≤ (1−q_t) A(K_t) + 2(2r+K_t)(3/4)^t + 2^(1−t).

If uniqueness fails, by the preceding result some μ* differs from Cμ*.
Choose a cylinder indicator distinguishing them, take its even part
under R and then its odd part under C. This gives f with absolute
integral a>0 under μ*. The observable is reflection-even, so its integral under μ is the same. Invariance then gives A(K)≥a for all K. Then

    a q_t ≤ A(K_t) − A(M_t) + summable errors.

Choose one maximizing t per dyadic bin. Split the bins by index
modulo a fixed h large enough that (6/5)^(2^(h−1)) ≥ 4B. In each
class successive selected intervals [K_t,M_t] have disjoint interiors.
The differences telescope to at most 1 in each class by monotonicity
of A. This proves (1).

In particular one can take the **best choice of length** in [4,B^t]
at each height. The result identifies the strength of a
proposed matching estimate. It supplies no such lower bound.
