# Returns at cut 3, short defects and the count of finitely occurring words

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** Every finite parity prefix at cut 3 occurs later exactly when there are no two- or three-site defects in its padded intervals and the number F(n) of finitely occurring length-n words satisfies liminf F(n)/n < ∞. In that case F(n) ≤ ⌈(9n+19)/7⌉ for n≥3.

**Status.** Computer-assisted equivalence. Whether cut 3 has these returns remains open.

**Disclosure.** Developed with AI research tools directed by the author. The component arguments received separate independent reviews. The finite exclusion was rerun with two implementations. The shorter one is included.

## Statement

K begins 122112 and lists its own run lengths. Run i has colour 1 for odd i and 2 for even i. P(x) sums the letters through site x. Put λ=P−1, ρ=P+1 and C(x)=(x,P(x),P²(x),…) modulo two. Powers denote iteration. A cut x precedes site x+1. An interval (x,z] has **supply** if for each r there is a later cut y>x followed by the same word and matching the first r bits of C(x). Witnesses may depend on r. This includes bare cuts when x=z. A site is good if it has supply, bad otherwise.

Write Aⱼ=λʲ(3), Bⱼ=ρʲ(3), Wⱼ=(Aⱼ,Bⱼ]. A **defect** is a fixed occurrence of length two or three inside some Wⱼ without supply, although deleting either end separately gives supply. Let F(n) count distinct length-n words of K occurring positively but finitely often.

**Theorem.** Cut 3 has supply if and only if both conditions hold.

1. There is no defect.
2. The lower limit of F(n)/n is finite.

In fact cut 3 having supply implies F(n) ≤ ⌈(9n+19)/7⌉ for n≥3. Thus without defects, either this linear bound holds or F(n)/n tends to infinity. We do not decide which case occurs or exclude defects.

## From a return to a count bound

Padding (a,b] gives (λ(a),ρ(b)]. Use [the transport rule](../signed-gaps/NOTE.md#transport). One bit determines the emitted colours. The two framing letters let us decode complete runs in any copy, recovering that bit. Crossing a common letter d takes a history with first bit i and tail q to the opposite first bit and the tail obtained by crossing 1+i exactly d times on q. This permutes prefixes at each precision by induction. Thus marks move along a shared word, and padding and decoding preserve strict order of witnesses. Supply passes to subintervals.

If cut 3 has supply, every Wⱼ has supply by padding. This excludes defects. For each word counted by F(n) let c be its last starting cut. When c≥6 choose j≥3 with Aⱼ≤c<Aⱼ₊₁. As B₃=A₆=16 and ρ≥λ, we have

    Bⱼ ≥ Aⱼ₊₃ ≥ λ²(c+1) ≥ (16c−19)/9.

The last inequality applies λ(x)≥(4x−5)/3 twice, since every triple contains a 2. Our word cannot fit in Wⱼ. Thus c+n>Bⱼ, giving c<(9n+19)/7. For n≥3 this includes all smaller starting cuts as well. Distinct words have distinct last cuts, proving the bound.

## Reduction to stretches of good sites

For the converse assume the two conditions but suppose cut 3 lacks supply. By [Counting disjoint failures](../row-counts/NOTE.md#stop-each-expansion-by-its-own-length), the number of bad sites in each row (Pⁱ(2),Pⁱ⁺¹(2)] is uniformly bounded. Rows grow without bound, so every late row has good sites and lengths of bad gaps are bounded.

A word of good sites inside Wⱼ has joint supply. Otherwise take a shortest failing subword. Both one-sided deletions have supply. By [the descent for later copies](../row-counts/NOTE.md#how-far-a-later-copy-extends), a minimal failure of length at least four descends to another minimal failure. More explicitly, the common middle of the two deletions is the overlap of consecutive maximal supplied intervals. It is a pad. The two exterior letters test the parent neighbours, since equality to the adjacent pad letter detects a double. Stripping this pad and retaining the two parent neighbours keeps the failure inside Wⱼ₋₁. Indeed if the padded middle runs from cut λ(u) to ρ(v), containment with its two flanks gives u>Aⱼ₋₁ and v<Bⱼ₋₁. Descent therefore ends in a defect, impossible.

Every W_j for j≥1 must have a bad site. Indeed joint supply
would recover matches of 3 through j+r bits for all r. If site 6
were good, its padded expansion (λ(5),ρ(6)]=(6,10] would be good
throughout and W₂=(5,10] would be entirely good. Site 5 would
give site 6 by the same padding. Thus sites 5 and 6 are bad.
Since W_j starts arbitrarily far out no good tail is possible.

Every word of length two or three starting from a site ≥6
lies in one W_j. For a starting cut c≥5 choose j≥2 with
λʲ(3)≤c<λ^{j+1}(3). Then ρʲ(3)≥λ^{j+1}(3)+2, initially by
10≥6+2 and thereafter by strict increase and ρ=λ+2.
Thus the following local tests never join across an unverified
seam.

- Two good sites forming an entire double give a good parent.
  Every marked copy is a double. Its colour gives the parent
  cut parity, and the run-start cut supplies the remaining bits.
- A singleton flanked on both sides, all three sites good, also
  gives a good parent. The changes force its role. Move the
  mark to the run start, then recover the parent as before.

In both cases later run starts give strictly later parent cuts.
Conversely a good parent gives its entire run and one site on
either side by padding. These assertions require no common
witness for different parents.

Call a maximal run of consecutive good sites from site 5 onward a stretch.

## Exact boundaries

Padding each site in a maximal stretch (a,b] gives all sites in
(λ(a),ρ(b)]. If site λ(a) were good, run a would be a good
double or a good framed singleton, contradicting badness of a.
Likewise one more good site after ρ(b) recovers b+1. These tests
are at sites ≥6 as a≥6. Thus the image is maximal.

Conversely any maximal stretch of length at least three begins
and ends with a change. A double at an end would give a good
parent and one more good site outside. Removing the first and
last sites leaves a nonempty union of complete runs, each with
good parent by local recovery. These parents are at sites ≥6
since the first interior site is at least 8 and P(5)=7. They
are a maximal stretch because extending them would extend the
image. The changes determine the parent interval uniquely.
Widths decrease strictly on descent, and a root of length at
most two fits in a window. Padding preserves containment in
successive windows. Thus each stretch has joint supply, by the window argument.

The parity itinerary of b under ρ determines C(b).
Indeed C(ρ(b)) is C(b) without its first bit, then crossed by
the first colour of run b+1. That colour is determined by the
first bit, and crossing permutes every finite level. Induct on
the number of bits. For λ use the inverse crossing of the last
colour in run a. An eventually periodic itinerary would give
infinitely many later image endpoints with identical histories.
Pass to two with the same adjacent bad letter, on the right
of the right cut or the left of the left cut. The earlier such
letter then has supply, moving back one crossing on the left.
This is impossible since the image stretches stay maximal and
both endpoint sequences strictly increase.

## Short gaps

For two successive stretches let (b,c] be the bad gap. Their
padded images are distinct by their ordered endpoints and both
are maximal. Hence λ(c)−ρ(b)=P(c)−P(b)−2 is positive, even in
the putative cases of touching or overlapping pads. This rules
out width one. Width two would have to be 22, leaving width
two with unlike letters, which fails at the next step.

For width three the image gap has at most three sites by absence
of triples. It starts and ends bad, so by the preceding exclusions
it must remain a single gap of width three. The old letters must
sum to five. Expand the gap starting with colour 1 if b is even,
2 otherwise, deleting one symbol at each end. The only transitions
retaining sum five are

    122 → 221 and 221 → 122 for b even,
    212 → 212 for b odd.

Thus all successive right endpoints of the left stretch have the
same parity, contradicting nonperiodicity.

## The forest of gaps

Order the maximal good stretches from site 5 on as S₁,S₂,… .
A root is a stretch of length one or two. Gap i is the interval of
bad sites between Sᵢ and Sᵢ₊₁. Write g(i) for the index of the
padded image (λ(x),ρ(z)] of Sᵢ=(x,z]. Gap i has as children gaps
g(i) to g(i+1)−1 inclusive. The initial gaps are 1 to g(1)−1.
A branching gap has at least two children. A terminal branching
gap has no branching proper descendant. A gap is active if its
subtree, including itself, contains a branching gap.

**Claim.** Let S₁=(a,b]. Then a≤1325 and λ(a)−b≤438. Every gap has
width at most 330. A gap with at most one terminal branching gap
in its subtree has width at most 176. Across the entire forest
there are at most two terminal branching gaps. In the initial
list and in each list of children there are at most four consecutive
inactive gaps. No bound on the total number of branchings is asserted.

Write A_i=λⁱ(3). Any finite list of roots can be advanced by separate
numbers of steps until their left cuts all lie in [A_j,A_{j+1}) for
one large j. The cuts start at least at 6 and λ takes each such
layer into the next. The resulting stretches are distinct by unique
descent. Each left cut is a bad site. Since A_{j+1}≤2A_j and the row
endpoints Pⁱ(2) eventually grow by a factor at least 5/4 by absence
of 111, this layer meets a bounded number of rows. Hence the size
of every finite list of distinct roots is uniformly bounded.

There are finitely many roots. There are infinitely many stretches,
and the padded map is strictly increasing, with g(i)>i. Its image
consists exactly of the nonroots. Indeed a padded image has at least
three sites and every longer stretch including length three descends.
Thus the child lists partition all gaps after the initial list, each
child has a larger index than its parent, and each extra child uses
one new root. The number of branching gaps is finite. Between two
successive gaps in one list the separating stretch is always a root.

Every inactive gap has an unbroken line of single children.
The width thus evolves from g to g+e−2, where e counts the twos. Here the first emitted colour is 1 at an even starting cut and 2 at an odd starting cut. The sequence of first emitted colours is not eventually periodic by the endpoint argument.

An inactive gap of length at least six cannot shrink, by absence of 111.
From nine onwards it grows strictly. In lengths six to eight the only
stall has two twos. They must occupy opposite parities. Distance
four or greater leaves 111 between them, and distance two forces
both positions internal by absence of 111 at either end. That would
give 12121, impossible since its three internal runs would have
length one. Thus the emitted runs of colour 2 include one double.
For even g exactly one 2 is stripped, leaving g/2 twos. For g=7
either three runs emit 2 and none is stripped, or four do and two
symbols are stripped. At least three twos remain. Hence a gap of
length six or more would grow without bound.

All gaps on this inactive chain have width four or five. If the width stays five forever
after some step, every later word has exactly two twos. Its two
possible outputs are complementary of odd length, so at most one
initial colour preserves that count. The finite word evolution
and the sequence of colours must then be eventually periodic,
contrary to the endpoint argument. A transition from five to four requires one
2 and hence the word 11211. This word cannot itself be an output.
For both its initial and final 11 to survive stripping, the two
outer emitted runs must be single 2s, with double 1s immediately
inside. Thus there were an odd number of runs, necessarily five.
Their lengths must be 12121 since the old word had two twos.
This is forbidden. Consequently a five can occur only at the
start and must read 11211.

At width four there must always be two twos. Alternating fours
give one or three twos after stripping. The word 2112 produces
an alternating four. The only remaining transitions are

| Word | First emitted colour | Next gap |
|---|---|---|
| 1221 | 1 | 2211 |
| 1221 | 2 | 1122 |
| 2211 | 1 | 1221 |
| 1122 | 2 | 1221 |

The additional initial possibility Z=11211 must start in colour 2, since colour 1 leaves 2112. Colour 2 sends Z to U=1221. Put X=2211, Y=1122. Thus U forces the same first colour on the next step.

## Adjacent inactive gaps

Consider two adjacent inactive gaps in one list, separated by a root.

If the root consists of just one letter, arbitrarily precise later
copies must change both its neighbours. Indeed the original neighbours
are bad, so at sufficiently high precision matching either would supply
that neighbour through its forbidden precision. To transfer the mark
one step to the right, use the common middle letter. To use the left
neighbour, cross that equal letter backwards. Both preserve agreement
at each finite precision since crossing a letter d takes bit b and tail
s to bit 1−b and tail T_{1+b}^d(s), with T the same crossing on shorter
lists. This follows by expanding a run and proves bijectivity by induction.

Therefore the root letter has two different neighbours. Two equal
neighbours would give a triple either here or at the later copy.
Both gaps U would give equal neighbours. Each non-U gap ends and
begins with a double, so on that side the neighbour must differ
from the root. Hence exactly one gap is U, and the root letter must
equal 1, its neighbour in U. The other gap then has 22 against the
root. The last three letters of U are 221 and the first three are
122. The two possible orders give 221122 in either case. Three
consecutive doubles would give 222 in the run lengths, impossible.

A two-letter root cannot be a double. It has joint supply by the window argument.
A marked double specifies a whole run, whose colour gives the parity
of the parent cut and whose start mark supplies the remaining parent
bits. Thus its parent site is good. Padding this parent gives more
good sites on both sides, contradicting maximality. The root is
therefore 12 or 21.

The two gaps cannot both be U. Their starting cuts are six sites
apart, hence have the same parity. Both must retain their respective
parities on the next step by the U rule. But the new left gap still
has width four and the new middle has length 1+2+2=5, putting the
next starting cuts nine sites apart.

It remains to test the other pairs. We may inspect the word in
the direction with middle 12. This use of reversal concerns only
local exclusions. U and Z reverse to themselves, X and Y exchange.
The forbidden triples and alternating fives are reversal invariant,
also when applied to complete runs.
A non-U on the left must end in 22, so must be Y. A non-U on the
right must start in 11, so must be Y or Z. This gives five pairs
after removing U,U.

* Y | 12 | U contains 21212, impossible since its inner three
  runs are singletons.
* Y | 12 | Y gives six complete runs of lengths 221122, again
  three doubles in K.
* U | 12 | Z has a suffix of complete runs 22,11,2,11,2,11.
  Their lengths 221212 contain 21212.

The surviving pairs and their reversals are

    U | 12 | Y       X | 21 | U       Y | 12 | Z       Z | 21 | X.

Call the first two mixed. Two consecutive mixed triples could share
only U. In X | 21 | U its left cut is even, because X starts after
an even cut six sites earlier. In U | 12 | Y it is odd since Y starts
after an odd cut six sites later. Thus mixed triples cannot adjoin.

Consider the outside pads
for the other two triples. In Y | 12 | Z the complete runs have
lengths 2,2,1,1,2,1,2. The following 2 must start a double.
A singleton would end the list with 12121, impossible since it
would give three singleton runs in the length sequence. But an
image stretch begins at P(x), the last site of a run. The stretch
after Z must therefore be a root. It must be a singleton, since
a two-letter root cannot be a double as just proved. In Z | 21 | X
the reversed argument forces the preceding stretch to end at the
second of a double. An image ends at P(z)+1, the first site of a
run. Again the preceding stretch must be a singleton root.

In a block of consecutive inactive gaps in one list, each stretch
between them has length two. Therefore the last two triple types
can occur only at a block end. The interior types must be mixed
and cannot be adjacent. At most three roots are internal to the
block, so the block has at most four gaps.

In a terminal branching child list all gaps are inactive. Both
outside stretches are images. Thus neither of the last two types
can occur even at an end. Exactly one root is inserted, of mixed
type. For a given oriented mixed type the earlier of the two gap
starts has a uniquely determined history. Indeed at every stage
one gap is U and the other X or Y. The latter fixes its first colour.
The distance between starts is four plus the known intervening
stretch length, hence the other colour is determined too. This
fixes the padded expansion of the intervening word and the next
two gaps. The roles interchange, so this works indefinitely.
It gives all parities along the ρ orbit of the left cut of the
first gap. These give the history uniquely by the endpoint argument,
since the step removes the first bit and then applies a crossing
invertible at every finite precision. Two occurrences of this same
oriented type would supply the first bad site of the earlier gap.
There is at most one terminal branching gap per orientation.

## Bounds on gap widths

Assign to each gap the number of terminal branching gaps in its subtree.
An inactive gap has count zero. Every active gap has positive count
because there are only finitely many branchings. The counts of siblings
sum to at most the parent count by disjointness of subtrees, with the
same bound of two on the sum in the initial list. At most two children
are active, and if two are active each has count one.

Let a parent gap have d sites. Its stripped image, from just after
the padded left stretch to just before the padded right stretch,
has length d plus its number of twos minus two, at least

    d + floor(d/3) − 2.

Here 111 is absent. This length is the sum of the child widths
and all inserted root lengths.

* With no active children it is at most 4·5+3·2=26.
* With one active child of width e the inactive children lie in two
  lists of at most four each. The length is at most e+8·5+8·2=e+56.
  Consequently if d≥177 then e≥d+1, since floor(d/3)≥59.
* A gap of count one cannot have width ≥177. Otherwise following
  its active child would give strictly increasing widths until the
  terminal branching gap. That gap has no active children and its
  width is at most 28 by the first bound.
* With two active children, their widths are therefore at most 176
  each. At most twelve inactive children and thirteen inserted roots
  give length at most 2·176+12·5+13·2=438. Thus d≤330 since
  331+floor(331/3)−2=439. A gap wider than 330 could accordingly
  have only one active child of strictly greater width, again
  impossible. A chain of single active children must terminate or
  reach a two-active-child step because each active child has a
  branching descendant or is itself branching, and the branching
  indices have a finite maximum.

Finally the initial gaps and the roots between them exactly fill
(b,λ(a)]. The same three upper bounds apply to its length, using
330+56 when there is one active gap, so λ(a)−b≤438. The number
of twos through a equals this length plus (b−a+1), where b−a+1≤3, since S₁ is a
root. Hence floor(a/3)≤441, giving a≤1325. □

## Reproducible exclusion

Run [check.sh](check.sh) with a C++17 compiler from this directory. It builds [simple.cpp](code/simple.cpp) and compares the result with [the expected output](expected/simple.out). The numbers use only the count of terminal branchings.

The one-based array K is built one cut-2 row at a time and checked
against the run rule through N. For a nonempty list of gaps separated
by short roots filling (a,a+w], let f(a,w) estimate from below the
number of terminal branchings below or at these gaps. Store 3 for
failure or excess cost. We need widths through 438 because the initial
list and every list of children fit by the three cases above,
and suffix lists can only be shorter.

Compute in descending a. Try a first gap (a,b] of width g=4,…,330.
Put x=P(a)+1, y=P(b)−1, h=y−x. The estimated single-gap cost is
the least applicable value below, defaulting to 3.

* Zero if the inactive word and parity table for U, X, Y and Z passes and
  either y>N or f(x,h)=0. An actual inactive gap has one inactive child.
* For an active gap start at one, raised to two if g>176. If y≤N
  take the maximum with f(x,h), using 3 for h>438. This is valid
  because a branching with no active children costs one, and otherwise
  the active child costs sum to the parent's count. A query beyond N
  imposes no child requirement.

Try the gap alone and also each possible root (b,z] of length one
or two followed by a nonempty suffix. In one-based indexing the
necessary root test is K[z−1]≠K[b+2] for either length. Add the suffix
cost and minimize over choices, saturating at 3. The sorted lists of
suffix widths by cost are cached at index z modulo 334 because
5≤z−a≤332. Child queries use the full f array. Every lookup has
strictly larger starting cut, so induction proves the lower bound.

For each first root (a,b] with 6≤a≤1325 that passes the same test,
try f(b,P(a)−1−b) within the initial width bounds. At N=262144
only (14,16] costs at most two. At N=524288 no first root qualifies.

    262144 (14,16] cost 2 count 1
    524288 count 0

Every actual initial list would have cost at most two. The last line therefore contradicts the proposed failure at cut 3, completing the converse. The calculation excludes lists satisfying the proved bounds. It does not check arbitrary precision returns by sampling a long prefix.
