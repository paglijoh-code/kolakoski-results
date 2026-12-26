# Last occurrences between every sufficiently late cut and its image

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** Assume the numbers of disjoint marked failures per row are unbounded. For all sufficiently large a the word between a and P(a) occurs only once. Any later repeat from a falls short of P(a) by at least a constant times the fourth root of a. Bounded first differences also limit how many initial parity bits an early repeat can match.

**Status.** Conditional estimates. The required count assumptions are open.

**Disclosure.** Developed with AI research tools directed by the author. The component proofs received independent hand review.

Use K starting 122112, P its prefix sum, λ=P−1 and ρ=P+1.
A marked copy of (x,z] at precision r agrees in letters and in the
first r bits of C(x)=(P^i(x) mod 2) from i=0. A nonempty interval
fails if at some finite precision it has no later marked copy.
Assume as in [the first-difference test](../first-differences/NOTE.md) that the maximum counts B_i
of disjoint failures in individual rows (N_i,N_{i+1}], N_i=P^i(2),
are unbounded. There is **no first-difference assumption** yet.

**Claim.** There is c>0 such that for every sufficiently large cut a,
the length n of any word repeated later from that cut satisfies

    n ≤ P(a)−a − c a^{1/4}.

In particular K(a,P(a)] occurs just once. For each fixed m, that
interval contains at least m disjoint words without later copies at
their indicated positions for all sufficiently large a.

**Single-length consequence.** Write F(n) for the number of distinct
n-words with positive finite multiplicity and d(n)=F(n+1)−F(n).
Fix M>0 and integer D≥0. For all large n with d(n)≤D,
every n-word after a cut a≤Mn has **no later match through d(n)
bits**. This includes the case d(n)=0, when there is no later copy
at all. An earlier occurrence would itself have this occurrence as a later copy, so in this case each tested word is unique. In particular a word occurs at most 2^{d(n)} times among
these cuts. The bound is independent of M, the threshold is not.

## Moving the row boundary

Fix m≥1. Choose a single base row with at least m+1 disjoint
failures after retaining gaps and outer margins of at least 24.
This is possible by discarding those meeting the first or last
24 sites and taking every 25th remaining interval. Pad each by
(x,z]↦(λ(x),ρ(z)] to row j, and also to j+1. By
[the decoding and margin estimates](../row-counts/NOTE.md#copies-and-order) all images have no later copy for j
sufficiently large. An internal gap of width g becomes at least
g+floor(g/3)−2 by absence of 111. Margins at the ordinary row
boundaries obey at least the same bound. For g≥24 this is at
least (6/5)g. Put G=24·(6/5)^{j−i} for base row i.

Take N_j≤a<N_{j+1}. Discard the at most one closed cut interval
in row j coming within distance G/3 of a. For an interval (x,z]
on the right, use it unchanged. It lies after a and ends at most
at N_{j+1}−G≤P(a)−G. For an interval on the left, use its padded
image in row j+1. This starts after N_{j+1}>a and ends at

    P(z)+1 ≤ P(a)−G/3+1.

The selected intervals are disjoint and entirely inside (a,P(a)].
All end at most at P(a)−G/4. Since a<N_{j+1}≤2^{j+2} and
(6/5)^4>2, this proves the length bound using m=1. Indeed any
later copy containing the selected word would also copy it later.
For uniqueness, a putative earlier cut b<a has P(b)−b≤P(a)−a
so the same bound applies if b is sufficiently large. A fixed
smaller b has bounded later agreement since some fixed last word
lies farther out. This proves the first claim.

## One transition per iterate

Let L_n be the set of starting sites of n-words without later
copies, so |L_n|=F(n) and L_n is contained in L_{n+1}. If i is
outside L_n and i+1 is inside it, then i is in L_{n+1} by its
suffix. There are at most d(n) such transitions.

Suppose a≤Mn has a later n-copy through d=d(n)≤D bits. Such a
must tend to infinity, by the fixed-cut observation above. At
each k=0,…,d the ordinary image of the word has a later copy by
run expansion, so P^k(a)+1 is outside L_n. In each strip

    (P^k(a),P^{k+1}(a)]

take the preceding result with a fixed m>2^{D+1}M. Each strip
has length less than mn. One of the m selected last words has
length ≤n. Extending to the right makes its starting site a
member of L_n within the strip. There is therefore a transition
in each of d+1 disjoint strips, impossible. Distinct occurrences
at cuts ≤Mn must thus have distinct d-bit prefixes. □

## Scope

This leaves later matches of smaller precision possible. In
particular the second conclusion forces an actual early pair to
split in boundedly many steps if d stays bounded. It does not rule
out an opposite-parity pair.  With d(n)=1, any pair with the earlier cut in range must have opposite starting parities. The later cut can lie outside the range. Only the bound on the number of copies is restricted to cuts through Mn.
