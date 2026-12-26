# Testing one more parity bit at cut 5 using paths between matches

**Author:** Johnny Paglino

*Version 1.1.*

**Abstract.** Two sufficient tests use only the letters and the first h history bits of actual paths between matches. A separate calculation shows what the first letter disagreement can force. The required paths are not known to exist.

**Status.** An independent blind AI reader checked both tests and the four exit cases by hand. A separate blind check verified the short-distance exclusion. No return at every precision is claimed.

**Disclosure.** Developed with AI research tools directed by the author. The component proofs received independent hand review.

Use one-based K = 122112…, equal to its own list of run lengths, with
P(n)=K₁+⋯+K_n and C(n) the parities of Pⁱ(n), i starting at
zero. The target is one later agreement with C(5) in h+1 bits,
given arbitrarily late agreements through h≥2.

An h-hit is a cut whose first h history bits agree with C(5). A path from x to y, with x<y, crosses the letters at sites x+1 through y in order. We work over the field with two elements.

## Test using only the first h bits and letters

Set p=h−2. Take any collection of finite paths in K whose two
end cuts both match C(5) through h. An edge records just the
p-bit column prefix and the next letter. For each edge expand
the letter p times using the indicated successive starting
parities (even starts with 1). Write L and M for length and
letter sum of the resulting word, modulo two.

Record the vector V of edge counts modulo two, and the bit

    A = Σ_{i<j} L_i M_j mod 2,

with indices in path order. Both ΣL and ΣM are zero by the
endpoints, so V and A both add on concatenating paths at a hit.

* If all endpoints are strictly later than 5, and some finite
  collection has total V zero and total A one, there is a
  desired hit among its endpoints.
* Include instead one initial path from 5 to a later hit and
  otherwise only paths between later hits. If the augmented
  vector (V,A) of that initial path belongs to the binary span
  of the later paths' augmented vectors, there is again a
  desired hit among the later endpoints.

In the second test no particular individual path need be
replayed. Consecutive hit gaps suffice to generate the span.
Neither test asks for the bit being sought as input.

## Check

For each p-edge let c be the sum parity after one further expansion
using initial colour 1. The three bits at indices p,p+1,p+2
change under that edge according to

    (u,v,w) ↦ (u+L, v+M, w+c+u M).

Indeed the length after that further expansion has parity M,
so exchanging its colours changes its sum parity by M.
Summing gives total last-bit change c·V+A since ΣM=0.
Under failure this equals zero for all later paths but one
for the initial path, which proves both tests. Here c is the
whole vector of edge constants. The action is the usual
three-bit crossing action.

For example compare two later paths made of the same list of
return words to the p prefix, in different orders. Their V
vectors agree. Each adjacent interchange of blocks changes A
by the determinant of their two (ΣL,ΣM) vectors. Odd total
change suffices. No intermediate interchange has to occur in K.

## Limit

Only an actual dependency with the stated bit would work.
Recurrence of separate edges does not give it. If both tests
fail, a linear functional on (V,A) can distinguish the initial
path from all later paths, and A on later paths is linear in V.
The true c would do both jobs if the desired bit never recurs.
No assumption of arbitrary concatenation of return words is justified.

More precisely, if both tests fail then (0,1) and the initial vector are both outside the later span. In the quotient they are either equal or independent. A functional can take value one on both, and its lift has the form (c′,1). This c′ need not be the actual vector c. Failure of the tests therefore does not rule out a hit.

## First exit from a common word

Let λ(x)=P(x)−1 and ρ(x)=P(x)+1. A turn i⎮j means the adjacent letters on the left and right of a cut. Crossing a letter a to the right acts on the history by a permutation Tₐ at each precision. It flips the first bit d and acts on the remaining bits by crossing the letter 1+d a times, so invertibility follows by induction from the empty history. The permutation preserves the exact first disagreement of two histories by compatibility with truncation.

Assume every later h-bit hit at C(5) differs in the next bit.
Take two cuts larger than 6 agreeing at h bits and differing in the
next bit. When the same letters occur on corresponding sides they
can be crossed simultaneously, retaining the same split. While both cuts remain strictly after cut 5, neither
interval so traversed can contain an h-hit since the other would
give the desired bit. Test the best case at first exit. An h-hit
y lies just one letter beyond one endpoint b. Let e be the paired
endpoint. Keep all these cuts larger than 6. Write a for the
letter between b and y. The corresponding letter at e must be
the other letter. Otherwise the two h-hits would differ in the
next bit.

Write Tₐ for crossing a to the right. The column at e matches
Tₐ⁻¹ C(5) if y=b+1 or Tₐ C(5) if y=b−1, through h+1 bits.
Indeed the mismatch at y with respect to 5 and the mismatch
between b and e cancel under the permutation on prefixes.
The four resulting actual placements are below. In the last
column the mark is matched through h bits.

| y | a | mark at e | consequence |
|---|---|---|---|
| b+1 | 1 | C(4) | λe matches 5 with 211 following |
| b+1 | 2 | T₂⁻¹ C(5) | ρe matches 6 with turn 1⎮2 |
| b−1 | 1 | T₁ C(5) | Pe matches 8 with turn 2⎮1 |
| b−1 | 2 | C(6) | λe matches 8 with turn 1⎮2 |

In every row e is even. In row two the next run has length one,
so ρe lies between 1 and 2. Crossing a hypothetical 2 from e
would match 5, taking the run boundary across two 1s to
the mark of P(5)=7 in the hypothetical walk. Thus after just
one 1 we get the mark at 6, since site 7 is 1.
In row three the hypothetical crossing of 1 at cut 5 would take
the run boundary 7 across a single 2 to 8. The other rows follow
from λ4=5 and λ6=8.

The table does not require any exit to occur. Even in row one
the displaced h-hit is followed by 211. The [nearby boundary test](../last-crossing/NOTE.md#at-the-first-boundary) would need 212. No row supplies an extra matched bit at cut 5.

## Opposite turns cannot be close

Suppose two cuts both match the first four bits of X=C(5), with turns 1⎮2 and 2⎮1 in either order. Their distance exceeds four.

Indeed the distance is positive and even. The word between the cuts starts and ends with the same letter. Since X begins with two odd bits, the first two expansions start in colour 2. Matching the four bits requires even distances at each of the first three images under P.

At distance two, 11 expands to 21 of odd sum. The other possibility 22 expands to 2211 and then to 221121 of odd sum. At distance four the sum must be even, so absence of triples leaves 1221 and 2112. Their expansions are 211221 and 221211, both of sum nine.

Consequently, if P(z) has turn 2⎮1 and the first four bits of X, no cut w within three cuts of z matches the first five bits of C(3). Otherwise w is odd and P(w) has turn 1⎮2 with those same four bits, since P(3)=5. The images would have positive even distance at most five by absence of 222. That leaves only two or four, both excluded above. This local argument places no restriction on distant matches.
