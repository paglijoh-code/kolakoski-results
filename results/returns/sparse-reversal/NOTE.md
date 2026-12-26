# Reversing a seed with at most one exact placement per band

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** Under a missing return at cut 3, growing overlaps and sparse exact placements, a single finite inclusion tests reversal closure of the recurrent language. Closure forces an even greatest common divisor g of positive forward ages and puts exact reverse placements at all sufficiently large ages congruent to g/2 modulo g.

**Status.** Conditional theorem. The seed and its placement properties are hypotheses.

**Disclosure.** Developed with AI research tools directed by the author. The component proofs received independent hand review.

K starts 122112 and is its own sequence of run lengths. Write P for
its prefix sum, λ(x)=P(x)−1 and ρ(x)=P(x)+1. The mark C(x) is the list
of parities of x,P(x),P²(x),… . The cut interval [x,y] contains sites
x+1 through y. Use a seed [a,b] with a≥4 and d=b−a either 0 or 1.
Put U_i=[λⁱ(a),ρⁱ(b)]. Use the same letters for intervals and words.

A forward placement is [x,x+d] spelling the seed, with C(x) matching
C(a) through the specified number of bits. For a reverse placement
[y−d,y] the word is read backwards and **C(y)** must agree with
the bitwise complement of C(a). Exact means agreement forever in
the specified orientation. The word condition is empty when d=0.

## Hypotheses and conclusion

Suppose all the following hold.

1. Some finite prefix of C(3) has no later occurrence.
2. The overlaps ρⁱ(b)−λⁱ⁺¹(a) tend to +∞.
3. Every forward placement with x>a at some fixed precision p₀≥1
   is exact. At least one U_k with k>0 contains an exact forward
   placement. Each U_k contains at most one.

Let E be the set of ages k≥0 with an exact forward placement in
U_k, and let g be the gcd of its positive elements. A word is
recurrent if it occurs arbitrarily late in K.

**Theorem.** Exactly one of the following holds.

* The precision of reverse placements with y−d>a is bounded.
  Equivalently, the reversal of some recurrent word is not recurrent.
* The recurrent language is closed under reversal. Then g is even.
  Every sufficiently precise reverse placement with y−d>a is exact.
  In a band U_k any such placement requires k≡g/2 modulo g, and
  there is at most one. Every sufficiently large age in that residue
  has one exact reverse placement.

In particular odd g excludes arbitrarily deep reverse matches with y−d>a.
No choice of g or existence of a seed as above is asserted.

## Moving a placement

The padded expansion of [x,z] is [λ(x),ρ(z)]. Its pads are the
last site of run x and the first site of run z+1. Every interior
run is complete. The first and last changes locate its parents,
even when the two changes coincide for an empty parent. In a
containing padded band they are changes between consecutive runs
from the band and its two pads. Hence a contained copy decodes
inside the parent band. Two different starts stay different since
λ is strictly increasing.

For a forward copy the first parent bit picks the same run colour,
and the remaining bits are the mark at P(x). For a reversed copy
the first run of the original is compared with the last run on
the copy side, with the same colour exactly for opposite cut
parities. This is also the correct test for the two pads by
alternation. At the next level compare the left starting cut
P(a)−1 with the right cut P(y)+1. The equal outside pad letters
are crossed backwards on the first side and forwards on the other.
These operations preserve complementary marks in both directions.

Indeed crossing letter e takes a mark iu, with first bit i, to
(1−i) followed by T_{1+i}^e(u), where T is the same crossing on
shorter marks. This follows by reading the e letters of run x+1.
Crossing is a permutation at any fixed precision by induction.
If J complements bits, T_e J = J T_e⁻¹. To see it on iu, both
sides have first bit i, and the tails agree by the corresponding
identity for e successive crossings of 2−i on the shorter mark.

Iteration now gives the following rules.

* A forward placement through t bits in U_k yields a copy of U_t
  in U_{k+t}. An exact placement transports all marks of U_t
  exactly, including marks of interior cuts, by the crossing rule.
* A reverse placement through t bits yields a reversed copy of U_t.
  If the placement lies in U_k the copy lies in U_{k+t}.
* Conversely an ordinary copy of U_t or its reversal in U_j, j≥t,
  decodes in U_{j−t} with the corresponding t bits. The same
  decoding works for sufficiently late copies anywhere in K.

The first rule gives E+E⊆E, since we can move an exact placement
inside a band. Thus E contains all sufficiently large multiples
of g. Indeed a finite subset already has that gcd. Divide by g,
and modulo one positive generator the nonnegative sums form the
entire finite group. Add copies of that generator to fixed
representatives of each residue.

## One distinguished orbit per residue

Let X be the set of doubly infinite words all of whose finite
factors recur in K. Limits of words centred arbitrarily late in K
belong to X, and every recurrent word occurs in such a limit by
compactness. Its language is precisely the union of the factors
of the U_i. Indeed every U_i occurs in U_{i+k} for arbitrarily
large k in E. Conversely any fixed length at all sufficiently
late positions fits inside some U_i by the growing overlaps.

For i≥p₀ each U_j contains at most one U_i. A copy requires j≥i
since the lengths strictly increase. It decodes to an exact placement
in U_{j−i} by rule three and the hypotheses, including the identity
case j=i. Thus j≡i modulo g. Also a point of X cannot contain two
copies of U_i, since the segment containing both would fit in one
band.

In X all occurrences of U_i have the same context of every finite
size. In fact two contexts would each occur in a band of index
congruent to i. Move the bands into one sufficiently large common
band of the same residue using E. The two markers have to coincide
there. Thus prescribing U_i at the origin singles out one isolated
point. For two high indices in the same residue the resulting points
belong to the same full shift orbit by embedding both bands in one
larger band. For different residues these markers cannot coexist
even on a single point.

Call the orbits O_r, r modulo g. Their union is dense in X, because
every band embeds in an arbitrarily large band. Hence these are all
the isolated points. Reading maximal run lengths takes O_{r+1} to
O_r. Indeed run reading is well-defined on shift orbits, and it
maps X into X since every finite list of complete runs, with a
framing site on each side, occurs arbitrarily late in K. The two
pads of U_{i+1} frame its complete interior runs with list U_i.
Taking i large with residue r proves the assertion.

## Reversal

If arbitrarily precise reverse placements exist with y−d>a then
the reverse of each U_j occurs arbitrarily late. More explicitly,
choose arbitrarily large t=j+k with k in E and take a reverse
placement through t bits. It gives the reversed U_t after cut
λᵗ(y−d)≥λᵗ(a), which tends to infinity. It contains the reversed
U_j. This proves reversal closure. Conversely reversal closure
gives arbitrarily late reversed U_t for every t, hence reverse
placements through t bits by decoding.

In this situation reversal is an involutive homeomorphism of X.
It permutes the isolated orbits and commutes with reading run
lengths on orbits. The permutation therefore has the form
r ↦ r+h with 2h≡0 modulo g.

If h=0, a point on an isolated orbit is its own reversal up to
shift, so it is a palindrome about a site or a cut. Its central
run is preserved by reflection. Thus the next run list is a
palindrome about a site, as are all later lists. A run centred
at a site has odd length, necessarily one. From the second
reading on the central letter is therefore 1 and the right half
from that site starts 12. Between all these successive rows one
recovers the preceding such half by expanding from colour 1.
Iterating from 12 gives prefixes of K of unbounded length. The
second run list is in X, so every prefix of K recurs. In particular
every padded empty cut at 3, of every height, occurs later. Its
decoding supplies cut 3 at every precision, a contradiction.

Thus g is even and h=g/2. A reverse placement through i≥p₀ in U_k
places the reversed U_i inside U_{k+i}. It belongs to the orbit
of residue i+h, so k≡h. Also there is at most one such placement
in each band. Two different placements would give two different
reversed U_i copies in a recurrent word, and reversal would give
two U_i copies in a recurrent word.

Fix i=p₀. All reverse placements through i inside bands have the
same full right mark. For two placements, the containing indices
are congruent modulo g, so move both bands forward into a common
band using E, preserving the marks. Uniqueness forces coincidence.
Since arbitrarily precise reverse placements occur arbitrarily
late by decoding, this common mark is the exact complementary
mark. The finitely many possible starts after a outside the bands
either agree forever or fail at a bounded precision. Finally one
exact reverse placement in a band propagates to all sufficiently
large bands of the same residue by E. □

## A single finite witness

Under the same hypotheses, the recurrent language is closed under reversal **if and only if** for some integer k>0,

    the reversal of U_{k+p₀} occurs inside U_{2k+p₀}.

There is no bound on the required k here. In the forward direction take an exact reverse placement in a positive-age band U_k and pad k+p₀ times.

Conversely decode the inclusion k+p₀ times to a reverse seed B=[y−d,y] in U_k matching through k+p₀ bits. Suppose this same placement matches through t≥k+p₀ bits. Pad it k times. This reflects U_k into U_{2k} by a map f on cuts, with complementary marks through t−k bits at every paired cut by the crossing rule.

The image of B under f spells the forward seed starting at z=f(y)≥λ²ᵏ(a)>a. Through t−k bits, C(z) agrees with the complement of C(y), hence with C(a). As t−k≥p₀ the forward hypothesis gives C(z)=C(a) exactly. Thus C(z) and C(y) are complementary through all t bits. Transport this agreement along the same reflected letters to the paired ends and undo the k pads. Each decoded pad restores one bit. The original B therefore matches through t+k bits. Iteration gives exactness, and the theorem gives reversal closure. The argument includes d=0, when B is just the reflected cut. □
