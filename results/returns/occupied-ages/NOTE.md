# Counting orbit closures and testing transitivity by the ages of marked copies

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** For a seed with arbitrarily late marked returns and growing band overlaps, differences between occupied ages determine the minimum number of two-sided shift orbits needed for a dense union. Under the single-chain hypotheses, positive-shift transitivity holds exactly when every precision admits two consecutive occupied ages.

**Status.** Conditional theorems. The existence of a fixed positive difference at every precision remains open.

**Disclosure.** Developed with AI research tools directed by the author. The component proofs received independent hand review.

## Counting full orbit closures

Let K start 122112 and equal its run lengths. At a cut x let P be the sum through x, λ=P−1, ρ=P+1, and C(x) the parities of x,P(x),… . Put X_K equal to the two-sided subshift whose language consists of the factors occurring arbitrarily late in K. This is the usual two-sided accumulation space, by taking larger and larger margins. An orbit here uses **all integer shifts**. The second part treats positive shifts under additional assumptions.

### Exact inputs

Take a marked seed [a,b] with a≥4 and b−a zero or one. Its word is K(a,b]. Let U_i be the cut interval [λⁱa,ρⁱb] or its word. Assume

1. For every precision p, arbitrarily large y start copies of the seed word with C(y) agreeing through p bits with C(a).
2. The overlap lengths ρⁱb−λⁱ⁺¹a tend to +∞.

These are the strong return and eventual overlap inputs from the one-root cases. The proof does not need a complexity bound or the exclusion at cut 3. By [pad decoding](../signed-gaps/NOTE.md#transport), each U_i occurs arbitrarily late. Every fixed length sufficiently far out fits a band, even with any fixed extra margins by the second hypothesis. Consequently the recurrent language is exactly the union of the factor sets of the U_i.

Let S_p consist of the ages k≥0 for which some [y,y+b−a] contained in U_k has the seed word and agrees at y through p bits. Include k=0 as the identity shift. Positive k automatically give y>a.

**Full-orbit theorem.** The least number of individual orbit closures covering X_K if finite, or the least number whose union is dense in general, is given as follows.

* If no positive d belongs to S_p−S_p for every p, the dense-union count is countably infinite.
* Otherwise fix any such d. The residue sets of S_p modulo d eventually stabilize to a subgroup. Write it as the multiples of g modulo d, with g dividing d and g=d for the trivial subgroup. The count is exactly g. In fact the g maximal full orbit closures are canonically indexed by residues modulo g, and reading run lengths permutes them cyclically.

### Placement and residues

For k in S_p, any i≤p permits placement of U_i inside U_{k+i}, preserving any marks through p−i bits anywhere inside. Expand the witness with pads i times. The first i bits determine the successive colours. The remaining bits agree at the two expanded centres, and crossing equal letters in either direction preserves agreement. Monotonicity of both endpoints gives containment.

Conversely any ordinary occurrence of U_i in U_j for j≥i yields j−i in S_i. Unpad i times. The two outside changes recover the complete intervening runs and parent cuts even for an empty last interior. At each step, comparison with the padded endpoints of the containing band retains containment of the decoded occurrence. This is exactly the earlier pad test. A smaller-index band cannot contain U_i since lengths increase strictly.

Without a persistent d, fix m. At some p every difference 1,…,m is absent simultaneously by monotonicity. No two of U_p,…,U_{p+m} occur on a common point of X_K. A word containing both would lie in one band and give an excluded difference. Orbit closures containing each marker must therefore be distinct. This rules out a finite dense union, while a countable dense set always exists.

Now fix d as in the second case. The residues stabilize since the sets decrease. They include zero and are closed under addition. At any sufficiently large p take k∈S_p for the first residue and l∈S_{p+k} for the second. The marked k witness transfers via placement of U_k into U_{l+k}, giving l+k∈S_p. Thus the stable set is a subgroup. Choose p₀≥1 beyond stabilization. All shifts in S_p for p≥p₀ are multiples of g.

Any finite list of U_i with i≥p₀ in a single residue modulo g fits into one common band of that residue, meaning each word occurs there. First move each height separately to the same residue modulo d. The required differences modulo d are available in S_p at precision above all current heights. The resulting heights may be far apart. In each subsequent round choose two shifts in S_p differing by d, again with p larger than the current maximum. Apply the larger shift only to heights below that maximum. This reduces the spread by d until it vanishes and keeps the residue modulo g. The placements need not be disjoint.

### Full orbits and run lengths

For residue r modulo g take the language L_r of factors of U_i for i≥p₀ in residue r. Each U_i recurs arbitrarily late, hence can be placed with arbitrarily large margins in arbitrarily high bands by the overlap hypothesis. All such containing bands have residue r by decoding. Thus L_r is precisely the language of the two-sided subshift Y_r defined by it. The Y_r cover X_K. Indeed, among arbitrarily long centered windows of a point use a subsequence with one fixed containing residue. No U_i with i≥p₀ occurs in Y_r for i outside that residue.

By the common placement above, any two words of L_r occur together in one word of L_r. The union of the integer translates of each nonempty word cylinder is therefore open dense in Y_r. Baire’s theorem gives one point containing every word, hence a dense full orbit. Distinct Y_r cannot contain one another by their U_i markers. Every individual orbit closure is contained in at least one Y_r since these are closed invariant sets forming a finite cover. This proves maximality, the count and its independence of d.

For clarity, reading run lengths of a subshift means taking all integer shifts of all complete two-sided run lists. This operation sends Y_{r+1} onto Y_r. Every finite segment of a run list can be framed by one site on each side, located inside a high U_{i+1} of residue r+1 and read in its parent U_i, since the outside pads cannot be among the framed complete runs. Conversely take longer and longer centered blocks of a point of Y_r in high U_i of residue r. Expand the corresponding runs inside U_{i+1} and take a two-sided limit centered at the start of the designated run. This gives a point of Y_{r+1} realizing the desired run list. □

## Transitivity for positive shifts

Here d denotes the seed length. We use D for a persistent positive difference.

Assume A (cut 3 has no later matches at some finite precision) and
one of the [eleven single chains](../one-defect/NOTE.md#eleven-necessary-alternatives).
We use only the following inputs. The seed J=[a,a+d], d=0 or 1,
has arbitrarily late marked copies at every finite precision.
The maximal supplied intervals of cuts from cut 4 on are exactly

    U_i = [l_i,r_i] = [λⁱ(a),ρⁱ(a+d)],  i≥0.

Every supplied interval starting there lies in one of them.
The endpoints increase strictly to infinity and r_i−l_{i+1} tends
to infinity. Here [x,y] represents sites x+1 through y. P sums K,
λ=P−1 and ρ=P+1. The mark C(x) lists parities of x,P(x),… .
Supply asks for a later occurrence matching the starting mark at
each finite precision. For arbitrarily late copies see [the return comparison](../meeting-defects/NOTE.md#two-conventions-for-marked-returns).

Let S_p be the nonnegative ages k for which U_k contains a copy of
**the seed word** with its first p mark bits, including 0 by identity.
Use X_K for the two-sided hull. Its language consists of the ordinary
words occurring arbitrarily late in K, by centering and compactness.

**The following are equivalent.**

1. X_K is topologically transitive, with positive shifts allowed.
   Equivalently any two words of its language can occur in the
   prescribed order without overlap in a word of that language.
2. For every p≥1 some recurrent word contains both U_p and U_{p+1}
   as ordinary factors, in either order, overlap allowed.
3. Every S_p contains two consecutive integers. Different witnesses
   at those ages are allowed.
4. Some fixed positive difference occurs in S_p−S_p at every p,
   and gcd S_p=1 at every p.

In fact (3) gives ordered placement of any finite list of intervals
from the bands with arbitrarily many prescribed initial mark bits
retained, in a single band. A is needed below in the isolated case.
This says nothing about transitivity of the language of **all**
one-sided factors of K.

### Reading and moving the bands

The recurrent language is exactly the union of the band languages.
Each U_i has arbitrarily late copies by padding the seed. Every fixed
length word occurring arbitrarily late fits a late band since overlaps
grow. An occurrence of U_p in U_j (necessarily j≥p) gives a seed
placement at precision p in U_{j−p}. Indeed both outside letters
of a padded image are pads next to changes. The interior consists of
complete runs, and reading their lengths recovers the parent inside
the parent band. For an empty parent use just the change. The left
pad colour gives the parent cut parity. Iterating recovers the p
bits by transporting marks across the identical words at each level
using the bijective [column walk](../signed-gaps/NOTE.md#transport).

Conversely a placement at cut y in U_k through i+q bits moves U_i
into U_{i+k} by translation Pⁱ(y)−Pⁱ(a), retaining q bits at every
internal cut including the ends. The alternating expansions and
pads agree and the unused bits agree at the central cuts, so use
the same walk. In particular (1) implies (2), which implies (3).

### Aligning heights

Clearly (3) implies (4). For the converse let D be the fixed
difference. Take finitely many marked occurrences in bands, at
possibly different heights. One may change each height i by a
chosen member of S_p whenever p≥i plus the desired retained precision.
Modulo D the nested residue sets stabilize. Their stable set contains
zero and generates the group by the gcd hypothesis. Thus by finitely
many additions move each height to residue zero, choosing the needed
residue at sufficiently high precision afresh each time.

Now choose a pair of shifts differing by D at precision above all
current heights plus retained precision. Give the larger shift to
all heights strictly below the maximum and the smaller to the rest.
The spread drops by D until all agree. Applying this to U_p and
U_{p+1} gives (2). In particular (3) itself allows simultaneous
placement.

### Obtaining two separated copies

We show under (3) that for any h, one band contains two seed
placements through h bits at cuts separated by at least eight.
If finite first disagreements with the seed mark among later copies
of the seed word are unbounded, take nine different such disagreement
indices ≥h. The copies can all be chosen inside bands by taking the
indices large, since finitely many positions realize only finitely
many finite disagreements. Place the nine together retaining one
more bit than the largest index. Their marks distinguish them.

Otherwise all matches above some precision are exact. Let E be the
ages of exact placements. It contains consecutive integers by (3)
and is closed under addition by translation. Hence it contains every
sufficiently large integer. If any band contains exact starts y<z,
move a common exact start in U_n via both of them into the same band
at age increased by n. Their distance Pⁿ(z)−Pⁿ(y) tends to infinity.
It starts even and positive and length two can stall only at 11,
which expands to unlike letters. From length three use absence of 111.

It remains to rule out at most one exact start per band. Denote the
unique late starts by y_n. No exact placement belongs to two adjacent
bands. Otherwise translating y_n by this shared placement at k,k+1
gives y_{n+k}=y_{n+k+1} for every large n, impossible as l_i grows.
Thus y_n has clearance tending to infinity on both sides in U_n by
the overlap widths (allowing d sites at its right).

For any h in E fix an exact witness w in U_h. Uniqueness gives

    y_{n+h} = y_n + Pⁿ(w)−Pⁿ(a).

The translation preserves the mark, the surrounding word in U_n
and the expanded positions within U_{n+1}. In particular

    P(y_{n+h})−y_{n+1+h} = P(y_n)−y_{n+1}.

Indeed the displacement of P(y_n) is Pⁿ⁺¹(w)−Pⁿ⁺¹(a) by summing
the identical letters between y_n and Pⁿ(a). Since E is cofinite,
the displayed offset, the parity of y_n and every fixed window about
y_n stabilize by moving any two sufficiently late indices to a common
one. Thus for each integer z, P(y_n+z)−y_{n+1} stabilizes to F(z).
The increments of F(z)−z are zeros and ones with at least one 1
per three increments. Hence it takes the value zero at some z.
The cuts y_n+z then form a P-orbit of constant parity for all late n.

This contradicts A. To see it, at each step the right tail expands
with the same first colour. For colour 1 the tail after two steps
starts 12 and repeated expansion converges on prefixes to K. For
colour 2 it starts 22 after two steps and converges to K from site 2.
Indeed those tails of K are fixed with the respective colours, and
the common prefix grows without bound by absence of 111. Thus the
orbit gives arbitrarily late copies of arbitrarily long beginnings
of K from site 2. Alternatively, at such a cut the mark is exactly
C(0) or C(1), respectively. Cross the common letters to cut 3 to
obtain the prohibited match. This finishes the isolated case.

Finally, place two requested marked words together in U_h without
regard to order, taking q retained bits. Use the separated seed
placements just proved at precision h+q. The two translated U_h
are disjoint and in the same later band. The initial clearance is
at least seven, preserved since g+floor(g/3)−2≥g for g≥6. Take the
first word from the left copy and the second from the right copy.
Iterate with the whole containing band for any finite ordered list.
This proves (1).

### What failure costs

If (3) fails at p, no recurrent word contains both U_p and U_{p+1}.
Moreover all occurrences of U_p inside sufficiently late bands have
a unique containing age, and these occupied ages are nonadjacent by
descent. Every sufficiently late occurrence lies in a band. The
containing ages are nondecreasing with the starts by endpoint order.
Take consecutive starts x<y of U_p across a change from age i.
Then x<l_{i+1} and y>r_{i+1}−|U_p| since U_{i+1} is unoccupied.
As r_{i+1}≥l_{i+2} eventually, y≥4x/3−O(1). There are infinitely
many such changes. In fact the complete first
return from x through the second word is unique for all sufficiently
late changes. It contains the overlap [l_{i+1},r_i] and one site
outside each end. The first contact overlap with these flanks is
unsupplied by maximality. Each next overlap is its predecessor's
padded image. A later copy with both outer flanks reads back a later
copy of the predecessor with both flanks, gaining one bit of mark
precision each step. The extra site next to each pad says whether
its run has length one or two, recovering the parent flank. Thus
after enough steps there is no later copy. Nor is an earlier copy
possible for long enough words of this kind. For every late starting
cut take the last band containing that cut. Either the word stays
inside and has arbitrarily late copies, or it crosses this band's
right end and contains the corresponding flanked overlap, so has
no later copy. The finitely many early starts have bounded lengths
with later copies since each sufficiently long extension contains
a fixed such flanked overlap. An earlier copy of a long word with
no later copy would therefore itself have arbitrarily late copies,
a contradiction.

By (4), in the nontransitive case either the least positive distance
between occupied seed ages tends to infinity with precision, or
some fixed divisor ≥2 divides all sufficiently precise ages.
These are necessary alternatives, not an assertion of either on K.
