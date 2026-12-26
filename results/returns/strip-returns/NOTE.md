# Exact returns at cuts 3 and 5 and branching in expansion strips

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** An exact history match at cut 3 or 5 puts growing marked copies in every sufficiently late expansion strip. Separately, if arbitrarily late whole strips repeat with different starting histories, the number of recurrent parity prefixes with two continuations tends to infinity with depth.

**Status.** Conditional results. Neither type of return is established here.

**Disclosure.** Developed with AI research tools directed by the author. The component proofs received independent hand review.

## Exact returns at 3 or 5

K=122112… equals its own list of run lengths. Let P sum through a
cut, λ=P−1, ρ=P+1. Powers denote iteration. The mark C(x) is the
parity list of x,P(x),P²(x),… . Write [x,y] for a cut interval,
carrying sites x+1 through y and the marks at **all** its cuts
including both ends. A marked copy preserves the letters and these
whole marks. Let N_n=Pⁿ(2). Fix a=3 or 5 and write

    U_i=[l_i,r_i]=[λⁱ(a),ρⁱ(a)].

**Assume some y>a has C(y)=C(a).** There is no isolation assumption.

1. Some fixed integer D works for every sufficiently large x.
   If N_n≤x<N_{n+1}, then [x,P(x)] contains a marked copy of U_{n−D}.
2. There exists ε>0 such that for every fixed i, every sufficiently
   large [x,P(x)] contains at least x^ε pairwise disjoint marked copies
   of U_i. The same holds for any fixed finite list of intervals
   contained individually in bands, with all copies disjoint.
3. If K has infinitely many marks, then for each fixed height t≥0
   and word length L≥1, every sufficiently large strip [x,P(x)]
   contains at least x^ε pairs of length-L words, all disjoint.
   Within each pair the words agree and their starting marks first
   differ at bit t (counting from zero). The same pair of marks
   and the same word work in every such strip for fixed t,L.

In particular any attained finite split against an external fixed
mark can be witnessed throughout the late strips if its witness is
in a band. No existence of an exact match or of unbounded finite
splits against the mark of cut 3 is asserted.

## Exact translations

The padded expansion of [u,v] is [λ(u),ρ(v)]. It includes the last
site of run u and the first of run v+1 around the complete interior
runs. A marked copy gives another marked copy under padding.
Indeed the parent cut parities fix the colours. The marks at P(u)
and the corresponding cut on the copy agree by deleting one bit.
Moving across matching letters in either direction preserves mark
equality, since crossing letter e flips the first bit b and crosses
1+b exactly e times on the tail by the run rule. These operations
are bijective on every finite precision by induction.

Call k occupied if U_k contains a cut y with C(y)=C(a). Then for all
i, U_i translates inside U_{i+k} by

    D_i(y)=Pⁱ(y)−Pⁱ(a).

Indeed pad the matched empty cut i times and use that padding
preserves inclusions. The displacement is measured at the indicated
interior cuts. Hence occupied ages are additive.

If two cuts differ by at least six then applying λ to the larger
and ρ to the smaller preserves that much separation, since each
six letters include at least two twos. Once two bands overlap,
padding extends their overlap by at least two sites each time.

Every cut after a belongs to a positive band. In fact l₁=a+1 and
r₁≥l₂ for both seeds, which persists. Moreover r_i≥l_{i+2}
eventually. For 3 this holds at i=1. For 5 the gap from 5 to
λ²(5)=8 closes by direct expansion and deletion of the first and last sites, with successive words
212, 212, 121, 11 and then the empty word. Thus every sufficiently
late cut lies in two consecutive bands. The assumed match gives
a positive occupied age, whence unboundedly many by addition.
As l_i tends to infinity this supplies arbitrarily late equal marks.
Consequently two consecutive positive ages are occupied, and every
large age is occupied by taking sums.

Pick a cut z in both U_i and U_{i+1} with mark C(a), and such a cut
y in both U_k and U_{k+1} with y−a≥18. Translating the two instances
of z by D_i(y) and D_{i+1}(y) puts both in U_{i+k+1}. Their distance
is the number of twos between Pⁱ(a) and Pⁱ(y), at least six.
Fix this age m=i+k+1. Thus **every** U_{h+m} contains two marked
copies of U_h separated by at least six, by padding the two cuts.
Iteration gives 2^b disjoint copies of U_h in U_{h+bm}.

## Copies on two ordered sequences of cuts

All the bands have bounded endpoint ratio. Choose c with
λᶜ(a)≥a+6. Then r_i≤l_{i+c}≤2ᶜl_i by the separation bound.
Take a sufficiently late U_{bm} with 2^b separated matches. Among
them we can fix y,z with

    y+6≤z,       z+6≤λ(y).

Otherwise each next match after y would exceed λ(y)−6, which
is at least 7y/6 for all large y because the first y letters
contain at least floor(y/3) twos. This would contradict the
bounded ratio for large b.

Order the padded images of these two cuts as

    [λʰ(y),ρʰ(y)],  [λʰ(z),ρʰ(z)],  [λʰ⁺¹(y),ρʰ⁺¹(y)], …

starting at h=0. They are separated by at least six by the two
inequalities and persistence. For large x take the first interval
whose left cut is ≥x. Its right cut is at most P of the preceding
left cut, since

    ρʰ(z) ≤ λʰ⁺¹(y),      ρʰ⁺¹(y) ≤ λʰ⁺¹(z).

Thus the entire chosen interval fits inside [x,P(x)] and is a
marked copy of U_j for its own age j. Fix b₀ with z≤N_{b₀}.
Then N_n≤x≤Pʲ(z)≤N_{b₀+j}, so j≥n−b₀. Choose D large enough
that every age ≥D−b₀ is occupied. Translation from U_{n−D}
into U_j proves part 1.

## Disjoint copies

For a fixed i, inside U_{n−D} take 2^b copies of U_{n−D−bm}
with n−D−bm−i between a fixed occupancy threshold and that
threshold plus m−1. Each contains U_i with its marks. This gives
at least a constant times 2^{n/m} copies. For a finite list, put
each item separately inside a common U_i by increasing i using
the occupancy threshold, then allocate different copies to the
items. Since x<N_{n+1}≤2^{n+2}, ε=1/(2m) works eventually.

If there are infinitely many marks, among cuts arbitrarily far
out there are two distinct marks with the same first t bits and
the same next L letters, by finite pigeonhole. Let their first
difference be s≥t. Expand the common letters s−t times without
padding. At each step the starting parity agrees and the length
does not decrease. At the final starts the marks first differ at t.
Keep L letters. Both starts may be taken sufficiently far out for
their intervals to be contained individually in bands, since the
overlaps tend to infinity. Apply part 2 to these two intervals. □

## A different condition on a whole strip

We now allow the starting cut to vary. We require a later copy of the entire strip with a different history. This hypothesis is separate from the fixed exact match used above. Here a denotes a variable cut and b can denote the right endpoint of a strip or a requested tree depth.

Let V_k consist of length-k mark prefixes at arbitrarily late cuts
of K. Write v(k)=|V_k| and B_k={s of length k with s0,s1 in V_{k+1}}.
Then v(k+1)−v(k)=|B_k|, since every member of V_k has an extension.

**Claim.** Suppose for arbitrarily large x the word K(x,P(x)]
has a later copy beginning at a cut y>x with C(y)≠C(x).
No bound on the finite disagreement height is required. Then

    v(k+1)−v(k) → ∞.

In fact for each depth b≥1 there is H such that for every k≥H
the first H bits of members of B_k support a full binary tree
of depth b. This means that at each branching we fix a common
prefix and extend by either bit, then branch within both children.
Bits may be skipped and branches can use different positions.

Consequently if the differences have bounded liminf, every later
copy of K(x,P(x)] for all sufficiently large x has exactly the
same full starting mark. There need be no such copy. We do not
prove the hypothesis of the claim for K.

## Transport to an arbitrary fixed height

Across identical letters the exact split height is preserved.
Crossing a letter e flips the first bit i of a mark and acts on
the tail by crossing 1+i exactly e times, since the run has length
e and colour 1+i. This is a permutation at every finite precision
by induction, so the assertion holds also for crossing backwards.

Fix k. We first produce **arbitrarily late** pairs at split height
exactly k copying intervals [a,b] with

    b ≥ P(a)−10.                                             (1)

Here and below a later copy always has positive displacement.
Take a witness in the hypothesis with x arbitrarily large and
let its finite split height be t.

If t≥k, expand t−k times into complete runs. A positive agreement
depth gives matching colours. Starting cuts move by P and the
split height drops by one since P drops the first mark bit. P
is strictly increasing and sends a full [x,P(x)] to a full
[P(x),P²(x)], so (1) holds with no loss.

If t<k, remove k−t levels. We detail one step from [a,b] with
(1). Take λ=P−1, ρ=P+1 and choose u,v by

    λ(u) ≤ a < λ(u+1),       ρ(v−1) < b ≤ ρ(v).

For a large, the word has length at least two. If a≠λ(u) the
word starts with a double since a=P(u) and run u+1 has length
two. Its preceding letter is forced at both occurrences. Likewise
b≠ρ(v) means a final double forces the next letter. Hence we have
a copy of [λ(u),ρ(v)] at the same shift with the same split height.
As in [the padding rule](../signed-gaps/NOTE.md#transport), the first and last changes delimit
the complete interior runs. They give a later copy of [u,v] with
matching first parity bit by the first colour. At the first change
the original cut is P(u), so crossing the pad and restoring the
parent bit raises the split height by one.

The new start has P(u)≤a+1 and the new end P(v)≥b−1≥P(a)−11.
When v<a, absence of 111 gives

    4(a−v)/3−2/3 ≤ P(a)−P(v) ≤ 11,

so a−v≤9. In either order v≥P(u)−10. Thus (1) persists. The
new start is at least a/2, and there are at most k such removals.
This proves the assertion with k fixed before the initial x
escapes. It also shows that K has infinitely many marks, since
a finite set admits only bounded finite split heights.

## Recurrent branching prefixes

For fixed k, discard finitely many cuts so that every length-(k+1)
prefix seen thereafter belongs to V_{k+1}. Use a pair just produced
past this cutoff. For every cut in [a,b] the corresponding cut
in the copy splits from it at exactly k by crossing the common
letters. Thus **every** k-prefix on [a,P(a)−10] belongs to B_k.

Apply [the ordered tree theorem](../../structure/late-strip-splits/NOTE.md#ordered-copies-and-full-binary-trees)
with length 1, initial depth 0, requested tree depth b and eleven
colours. Its hypothesis of infinitely many marks was just verified.
It gives H such that in every sufficiently late [a,P(a)] the first
H bits at starting cuts of one colour support a full binary tree of
depth b. Give the last ten possible one-letter starts separate
colours and all other starts the remaining colour. A lone start
cannot supply a positive-depth tree. Hence the tree is on cuts in
[a,P(a)−10]. The threshold and H do not depend on k.

For each k≥H take the pair sufficiently late for both requirements.
The tree is then on prefixes from B_k, giving |B_k|≥2ᵇ. Since b
is arbitrary this proves the claim. □

The tree concerns all recurrent branching prefixes together. It need not contain a prescribed prefix at cut 3. Likewise, the first test applied at 5 propagates copies of its own bands and does not give a return at 3.
