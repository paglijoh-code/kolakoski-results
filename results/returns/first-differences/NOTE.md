# Where repeated words can start when the count grows slowly at one step

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** Let d(n)=F(n+1)−F(n) for the count F of finitely occurring words. If rows contain unbounded numbers of disjoint marked failures, then along lengths with d(n)≤D every word of length 4·4^D n starting within the first Mn sites is eventually unique, for each fixed M. A separate bound counts short maximal stretches of supplied sites.

**Status.** Conditional estimates. The cut 3 equivalence uses the published computer-assisted exclusion. The hypotheses for the uniqueness result are open.

**Disclosure.** Developed with AI research tools directed by the author. The component proofs received independent hand review.

## Notation and results

K begins 122112 and lists its own run lengths. Use one-based sites, cuts immediately before words, prefix sum P, λ=P−1, ρ=P+1, N_j=Pʲ(2) and rows I_j=(N_j,N_{j+1}]. The history of a cut lists the parities of its iterates under P starting at iterate zero. An interval (x,z] has supply if at every finite precision there is a copy after a cut y>x matching that many initial history bits at x. Allow x=z. A site is good if it has supply and bad otherwise.

Let F(n) count distinct length-n words occurring a positive finite number of times. Let U(n) count those occurring once and put d(n)=F(n+1)−F(n). Write B_j for the maximum number of pairwise disjoint nonempty intervals lacking supply in row j. A short defect is a fixed occurrence of length two or three in some (λʲ(3),ρʲ(3)] without supply, although deleting either end separately gives supply.

**First test.** Suppose cut 3 lacks supply and there is no short defect. A root is a maximal stretch of good sites among sites ≥5 having length one or two. For any m distinct roots,

    m ≤ 2d(n)+1   for every sufficiently large n.

In particular even a bounded subsequence of d forces finitely many
roots. No bound on F(n)/n along that subsequence is required.

**Second test.** Suppose the B_j are unbounded. This follows under the assumptions of the first test, as shown below. For fixed integers D≥0 and M≥1, at all sufficiently large n with d(n)≤D, every word of length 4·4^D n starting at a site from 1 through Mn occurs only once in K. The length multiplier is independent of M.

## The role of the cut 3 assumptions

Use the [stretch and gap proof](../cut-three/NOTE.md#reduction-to-stretches-of-good-sites). We specify which steps still work without a bound on F(n)/n. In a window (λʲ(3),ρʲ(3)], a word of good sites has joint supply. Otherwise take a shortest failure. Both one-sided deletions have supply, and the failure has length at least four by the absence of short defects. Its middle, obtained by deleting both ends, starts and ends with changes. An initial double, for example, would force the omitted left exterior letter in every copy of the word obtained by deleting just the leftmost letter. One can move the mark backwards over that common letter. A terminal double works symmetrically.

Thus the middle is a pad (λ(u),ρ(v)] with u≤v, allowing a padded bare cut. The two framing letters recover the complete interior runs, the initial colour recovers the parent parity and equality of an exterior letter to its adjacent pad letter detects a doubled parent run. The two one-sided copies therefore decode to supply for the two deletions of (u−1,v+1]. Joint supply there would expand to supply the original failure. This shorter failure still lies inside the preceding window by monotonicity of both cut maps. Descent gives a short defect, impossible.

The [exact boundary argument](../cut-three/NOTE.md#exact-boundaries) now gives joint supply of each maximal stretch, padding to another maximal stretch and unique descent from every stretch of length at least three. It also excludes a good tail, since each window at positive depth must contain a bad site. These steps require no bound on the counts.

If the number of bad sites per row were bounded, every late row would contain good sites and the bad gaps would have bounded lengths. These are exactly the remaining inputs to the [forest argument](../cut-three/NOTE.md#the-forest-of-gaps), including its finite-root proof by advancing roots into a common layer of rows. The computer-assisted exclusion there rules this out. Thus even the numbers of bad single sites per row are unbounded, which implies the second test's hypothesis. This use of the finite exclusion is unnecessary if unbounded B_j is assumed directly.

Consequently **cut 3 has supply exactly when there is no short defect and the bad-site counts per row are bounded**. For the forward direction the cut 3 windows are supplied and cover all sites from 5 onwards, since the first two overlap and padding increases the overlap. The preceding exclusion proves the converse.

## Two types of last occurrence

Let L_n be the set of one-based starts of n-words without a strictly
later copy. Each factor counted by F(n) has just one last start, so
|L_n|=F(n). The set L_{n+1} contains L_n and also every i≥1 with
i+1 in L_n. Thus among length n+1 last starts,

- d(n) have a prefix of length n with a later copy,
- d(n)+1_{1 in L_n} have a suffix of length n with a later copy.

A start qualifying for both tests is allowed in both counts.

## Counting roots using last occurrences

Fix one descendant (a,b] of width ≥6 on each of the m chains.
This is possible since padding adds at least two sites. These are
maximal stretches with joint supply and bad neighbours a and b+1.
Write a_t=λ^t(a) and b_t=ρ^t(b).

For this chain take t least with b_t−a_t≥n. As n increases,
t tends to infinity. For t≥1 the preceding width is at most n−1,
so b_t−a_t≤2(n−1)+2=2n. Inside the stretch are two intervals

    (a_t,ρ^t(a)]   and   (λ^t(b),b_t].

They remain separated by at least six sites. A gap g≥6 expands
to length at least g+floor(g/3)−2≥g since K has no 111.
Consequently at least one of the intervals has length ≤n.

By [flank decoding](../signed-gaps/NOTE.md#transport), the left interval with site a_t
prepended has no later copy for all sufficiently large t. Indeed a
later copy would recover the empty middle at a with its left flank
at precision t, which by crossing back would give a marked match
of the bad site a at that precision. Likewise the right interval
with b_t+1 appended has no later copy for all sufficiently large t,
by badness of b+1. These thresholds depend only on the fixed
descendant, so we can meet them simultaneously for all m chains.

If the left interval fits, the n sites immediately following cut
a_t have a later copy by supply of the expanded stretch. Prepending
site a_t gives a last occurrence containing the left obstruction.
This charges the suffix test at start a_t. Otherwise the analogous
n sites ending at b_t charge the prefix test at start b_t−n+1.

The selected heights may differ. Nonetheless unique descent gives distinct
maximal stretches because each has a unique root. Their left cuts
are distinct and so are their right cuts. Thus within each test
all charges are distinct. Adding the two counts proves the claim. □

## Locating the unique words

Assume from here only that B_j is unbounded. In the second test the threshold may depend on both M and D. The length multiplier
does not depend on M. Equivalently, along any subsequence with d(n)≤D
the first site with a repeat of this length, if any, divided by n
tends to infinity. This locates the unique words, unlike a bound
on their number alone.

## One last start in each of a fixed number of rows

Recall N_j=P^j(2), I_j=(N_j,N_{j+1}], L_n the set of starts of
length n words with no later copy, and J least with N_J≥n.
For every fixed H≥0, each of I_J through I_{J+H} meets L_n
for all large n.

Indeed N_{J+H+1}<2^{H+2}n since P(x)≤2x. In a single fixed row
choose more than 2^{H+2} disjoint unsupplied intervals after the
six-site spacing and boundary deletions of [the row packing argument](../row-counts/NOTE.md#stop-each-expansion-by-its-own-length). At each target
row expand these by padding to that common height. They are still
disjoint within it, and all have no later copy once n is large
since there are only finitely many fixed starting intervals.
Some image has length ≤n. Extending it to the right gives a
member of L_n in the target row.

## Separating starts with later copies

Put t=2D and suppose there is a later copy of (a,a+4·2^t n]
with 0≤a<Mn. Choose c≥N_J least with λ^t(c)≥a. Such c exists.
Since λ is increasing on these cuts, λ(x)≥x there and N_J<2n,
we have c≤max(N_J,a). The padded interval

    (λ^t(c),ρ^t(c+n)]

fits in the copied word for large n. If c=N_J then
ρ^t(c+n)≤2^t(3n+1) by ρ(x)≤2x+1. Otherwise
λ^t(c)−a≤2^t by minimality and the step bound on P, and the
padded length is at most 2^t(n+2)−2.

Decode its later copy through all t levels by the two boundary
changes as in [the row packing argument](../row-counts/NOTE.md#stop-each-expansion-by-its-own-length). Thus at every k=0,…,t the padded interval
(λ^k(c),ρ^k(c+n)] has a later copy. Its subinterval starting at
site P^k(c)+1 has at least n letters since P never shortens
intervals. Hence **P^k(c)+1 is outside L_n**.

Choose s with N_s≤c<N_{s+1}. Then s≥J and s−J is bounded in
terms of M alone since P(x)≥x+floor(x/3) and c≤max(2,M)n.
The above sites lie successively in I_s through I_{s+t}. Use
the first part through I_{s+t+1}, with a fixed sufficiently
large H. For each k=0,2,…,2D we go from a site outside L_n
in I_{s+k} to a site inside L_n in I_{s+k+1}. Somewhere on
this segment a start i outside L_n has i+1 inside L_n.
Then i is in L_{n+1} by its suffix. These D+1 segments are
disjoint, contradicting |L_{n+1} minus L_n|=d(n) by
the last-start identity above.

This rules out later copies. An earlier copy would itself have
a later copy and start within the same bound, proving uniqueness. □

## Sharpening to whole rows at length n

In fact along this subsequence for each fixed H and all sufficiently
large n, **all but at most 2ΔU(n)≤4D of rows I_J through I_{J+H}
have every n-start unique**. Here U counts words occurring exactly
once and ΔU(n)=U(n+1)−U(n).

First the numbers of disjoint failures per row in the U version of
[the row packing argument](../row-counts/NOTE.md#stop-each-expansion-by-its-own-length) must also be unbounded, provided there are arbitrarily
large n with d(n)≤D. Otherwise, if bounded by B, deleting at most
B sites per row leaves at most B+1 intervals with a marked copy at
a different cut at every precision. Use row J+h for h fixed so large
that its length exceeds B+(B+1)·4·4^D n for all large n. Such an h
exists by P(x)≥x+floor(x/3). The longest interval gives an ordinary
repeated word of length 4·4^D n within the first 2^{h+2}n sites,
contradicting the claim. This step uses the fact that the length
multiplier is independent of the position bound.

Now apply the first packing paragraph to U failures, using [the row packing argument](../row-counts/NOTE.md#stop-each-expansion-by-its-own-length)
to rule out copies on either side. In every row from J through
J+H+1 there is at least one unique n-start. From any nonunique
n-start in row j≤J+H proceed to a unique one in row j+1.
At some i in row j or j+1, i is nonunique and i+1 unique at
length n. Thus i is unique at length n+1 and there are at most
ΔU(n) such transitions since unique starts stay unique. Each
transition serves at most two row indices.

Finally ΔU(n)≤2d(n) for any binary infinite word. A prefix already
unique gives exactly one unique extension. Each finitely occurring
nonunique prefix contributes its number of distinct right extensions
minus one to d, and produces at most twice this many unique extensions.
An infinitely occurring prefix contributes the number of its finite
extensions to d, covering all its unique extensions. This proves
the sharpening.

Consequently one can pass to a single subsequence and fix an integer
R so that, for every fixed M>R, **all n-starts from Rn through Mn
are unique** eventually on it. Stabilize the exceptional status of
each relative row j−J≥0 by diagonal extraction. At most 4D relative
rows stabilize as exceptional. Beyond their last offset q (take
q=−1 if none), choose R>2^{q+2} so that Rn>N_{J+q+1}.
The row containing Mn has bounded offset for each fixed M.

The subsequence assertions require arbitrarily large lengths with d(n)≤D. We have not proved the existence of such a subsequence, nor that any root exists. Finite liminf F(n)/n would imply bounded d(n) along some subsequence by summing first differences. The reverse implication fails for general nondecreasing integer sequences, for instance ⌊n/2⌋². No separation for K is asserted.
