# Optimal parity matching of whole tiles in Kolakoski prefixes

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** In a prefix ending at an iterated image of cut 2, connect the earliest even and odd sites of each tile type at equal offsets. One greedy matching is optimal at every minimum expansion height simultaneously. Its unmatched mass equals the total width of the discarded tiles, plus at most four sites.

**Status.** Proof by hand. An independent AI reader rebuilt the matching proof and checked the discarded-tile accounting. The estimate is finite. No bound on the limiting discarded mass is asserted.

**Disclosure.** These results were discovered with AI research tools, directed by the author.

---

## Statement

Let $K=122112\ldots$ be its own sequence of maximal run lengths, with the first run made of 1s. Cut $x\ge0$ precedes letter $a(x)=K_{x+1}$. Write

$$
 P(x)=\sum_{i=1}^{x}K_i,\quad a_n=P^n(2),\quad
 b_h(x)=(a(x),(P^i(x)\bmod2)_{0\le i<h}),\quad
 J_h(x)=[P^h(x),P^h(x+1)),\quad L_h(x)=|J_h(x)|.
$$

Here $P^0$ is the identity and intervals consist of integer cuts. Fix $n\ge0$. At height $h$ between 0 and $n$, the tiles $J_h(x)$, $0\le x<a_{n-h}$, partition $[0,a_n)$. Put two sites in the same class if their bases $x$ have equal $b_h(x)$ and their offsets within their tiles are equal. Join the earliest even and earliest odd site of each class when both exist. Retain an edge only once if it occurs at several heights. A matching is a collection of edges with disjoint endpoints.

There is one matching whose edges of **greatest occurrence height at least $r$** form a maximum matching of the graph using only heights $r,\ldots,n$, simultaneously for all $0\le r\le n$. It can be made entirely by pairing whole tiles at equal offsets.

Here is the algorithm, including the exact loss. Process $h=n,n-1,\ldots,0$. Initially the two bases 0 and 1 are live. For each $b_h$ among the bases $0\le x<a_{n-h}$, find the earliest base of each value of $P^h(x)\bmod2$, **using all bases, even those no longer live**.

1. If both representatives exist and are live, match their entire $h$-tiles by equal offsets and retire both.
2. Of the remaining live bases discard all except those that are earliest for their $b_{h+1}$, i.e. for their $b_h$ and start parity together. Let $D_h$ be the bases discarded at this step.
3. For $h>0$ take as live bases at the next height all $P(x)+j$, $0\le j<a(x)$, from the bases still live. For $h=0$ call the remaining set $R$.

If $M_n$ is the maximum size in the full graph, then

$$
                    a_n-2M_n=|R|+\sum_{h=0}^n\sum_{x\in D_h}L_h(x),
                    \qquad |R|\le 4.
$$

In particular each discarded tile contributes its full width to the deficiency of this optimal matching.

## Proof

**1. Ordered refinement.** The word on $J_h(x)$ depends only on $b_h(x)$. Starting from the one letter $a(x)$, at step $i<h$ replace successive letters by runs of those lengths in alternating colours, first colour $1+(P^i(x)\bmod2)$. This is exactly K there, since the run at index $z+1$ starts at $P(z)$ and has colour $1+(z\bmod2)$.

The classes at height $h+1$ refine those at height h. Indeed, equal $b_{h+1}$ gives the same list of children at the first expansion, of length one or two. Their next h parities agree in corresponding positions. At step $i$, $0\le i<h$, the cut for a child is $P^{i+1}(x)$ plus the length of the image of its preceding siblings after i steps. Those lengths are determined by the already specified expansions, with the sibling boundaries retained. Hence equal offsets at height $h+1$ lie in corresponding child tiles with equal offsets at height h. This also proves that the tile of a live base splits into exactly the tiles of its listed children.

For any fixed $b_h$, every offset occurs in all its tiles. At that offset the order of sites is the order of the bases, and the parity of the site is the parity of $P^h(x)$ plus the offset modulo two. Thus the two representatives in the algorithm, when they exist, provide all the graph edges at that height in those tiles.

**2. A greedy choice that works for every threshold.** First ignore discards. Scan the edges in order of decreasing greatest occurrence height, taking any edge whose endpoints are both unused. Edges at a single height are disjoint. Consider an available edge $uv$ at height $h$. Among still unprocessed edges, at least one endpoint has no other neighbour. Otherwise let $uw$ and $vz$ be different alternative edges, with $w\ne v,\ z\ne u$, occurring at heights $i,j\le h$. Exchange names so $i\le j$. At height i, u is first of its parity. It remains so at height j by refinement. At j, u and v are in one class since they agree at h. But v is paired there to z, so the earliest site of u's parity there must be z. This contradicts $u\ne z$.

Consequently in the graph on unused vertices one may take $uv$ without reducing the maximum achievable size. A maximum omitting it either leaves both ends free, which is impossible, or has just one incident edge that can be replaced by $uv$. Edges skipped earlier already have a used endpoint. This exchange argument works unchanged if the scan is stopped just after any height r and all heights below r are absent from the graph. Thus each such initial part of the scan is optimal for its own threshold. Scanning an edge again at a lower height changes nothing, since it already has a used endpoint.

**3. Safe discards.** At the start of a height the still live sites are whole tiles. This holds initially. A pair of live representatives gives disjoint edges at every offset, so the scan takes all of them. For a base x that is not first for $b_{h+1}$, at each offset there is an earlier site of the same parity in its height h class. These two sites remain in one class at every lower height. The earlier site blocks the later one even if itself unavailable, since representatives are always computed on the original prefix. Thus discarding such a live tile cannot affect the rest of the scan. In contrast, an earlier site of opposite parity alone does not justify a discard.

The remaining whole tiles split into whole tiles for the next step by part 1. This proves the induction and shows that the algorithm makes exactly the choices of part 2. The unmatched vertices are the disjoint discarded tiles and the final live sites. The latter are first for $b_1$, with just two possible letters and two parities. Counting gives the formula. $\square$

## Independent copies when first occurrences have negligible mass

A companion argument pairs paths with identical end keys in consecutive segments. An independent reader checked the finite bound and the conditional limiting statement. The premise on first occurrences remains open.


Let $K=122112\ldots$ equal the sequence of its successive maximal run lengths. A cut x precedes $K_{x+1}$. Put

$$
 P(x)=\sum_{i=1}^xK_i,\qquad a_d=P^d(2),\qquad
 e(x)=\big(K_{x+1},(P^i(x)\bmod2)_{i\ge0}\big).
$$

This last pair is the full key. In row d take the cuts $0\le x<a_d$. The children of x are the cuts from $P(x)$ up to, but excluding, $P(x+1)$. They partition the next row. The descendants of x in row n, $n\ge d$, form the tile

$$
 J_{n-d}(x)=[P^{n-d}(x),P^{n-d}(x+1)).
$$

Let $p_{n,d}$ be the fraction of row n covered by tiles based at cuts in row d whose full key has no strictly earlier occurrence.

Fix depths $0=d_0<d_1<\cdots<d_m=D\le n$. One can group disjoint tiles $J_{n-D}(x)$ into families of $2^m$ copies, covering a fraction at least

$$
                   1-\sum_{i=1}^m a_{d_{i-1}}p_{n,d_i}                       \tag{1}
$$

of row n. The grouping of the bases in row D can be chosen once for all $n\ge D$.

* Within each family the base keys agree. The words of full keys on all the tiles are identical. Their starting cuts have the form

$$
                       z+\sum_{i=1}^m\epsilon_i g_i,\qquad
                       \epsilon_i\in\{0,1\},
$$

  with all sums distinct, $g_i$ positive even integers and $g_i>\sum_{j>i}g_j$. The distances may depend on the family and n.
* Each choice changes only a path segment between depths $d_{i-1}$ and $d_i$, leaving the keys at both ends fixed. The two alternatives split at the children of a 2. At their last merger they enter the same key from different parent keys.

**Consequence.** Along any subsequence of n tending to infinity on which uniform sites have limiting probabilities for every fixed ancestral path, denote the resulting path law by $\nu$. Let B mean that every cut on the path is the first occurrence of its key. If $\nu(B)=0$, then for every $m\ge1$ and $0<\eta<1$, there are fixed depths as above and a constant $c>0$ such that for all sufficiently late n in the subsequence the families cover at least $1-\eta$ of the prefix, **each individual tile of the retained families has length at least $c a_n$**, and each family still has all its choices. No bound uniform in m or $\eta$ is asserted.

### Proof

**1. Copies.** The run emitted by a cut x has length $K_{x+1}$ and colour $1+(x\bmod2)$. Thus identical full keys give identical expanded words at every height, using successive parities for the first colour. At corresponding offsets the child keys also agree. Indeed the leftmost child has the shifted column. The position of a second child after i more expansions is $P^{i+1}(x)$ plus the length after i expansions of its preceding sibling, determined by the same keys. This gives every parity of the second child. Iterating proves equality of all corresponding descendant keys, including those on a whole tile. A path is specified by its starting cut and its successive choices of child positions.

**2. One segment.** Write $s=d_{i-1}$, $t=d_i$. For each possible starting key w in row s, list the paths of length $t-s$ from w in their order of child positions. Group these paths by their final key v. In each such list for $(w,v)$, pair the first two, the next two and so on, leaving at most one path single. Use the identical rule at every occurrence of w. This operation is on paths with positions, even when some intermediate keys coincide.

For each individual cut in row s, at most one single path per v remains in its subtree. For fixed v each such path accounts for a tile in row n of the very same length as the tile of the first occurrence of v in row t. The latter exists since the path occurs in row t. Summing over v and then the $a_s$ starting cuts bounds the fraction of terminal sites on single paths for this segment by $a_s p_{n,t}$.

**3. Independent changes.** Retain the row D paths for which every segment is paired. The preceding bound and the union bound give (1) for the descendant tiles in row n. Changing a paired segment to its mate preserves both boundary keys. All later choices of child positions remain valid with the same keys. All earlier choices are untouched. In particular every other segment stays in its original pair, since the pairing rule depends only on the initial key and the segment's choices. Hence the changes commute, and the retained paths partition into families with all $2^m$ possible choices. Distinct paths give distinct cuts by unique parentage. At a first divergence there must be two children. For the last transition at which two alternatives differ as labelled transitions (parent key and child position), the resulting key is common, since the remaining transitions and end key coincide. Equal parent keys would then require different child positions with equal keys. This is impossible because the two children have opposite cut parities.

**4. Positions.** Within a family label the earlier alternative on each segment 0. For any segment, the offset of its end tile inside the image in row n of its starting cut is determined by its starting key, the choices in the segment and the remaining depth. It is the sum of lengths of images of preceding siblings along that segment. In particular it is independent of all other segment choices. Adding the offsets along the path gives the displayed formula with $g_i$ the difference of the two offsets for segment i. Each difference is positive by order and even since the two end keys coincide and hence the left endpoints after any further expansions have the same parity. Choosing 0 at i and all 1s later gives an earlier site than choosing 1 at i and all 0s later with the same preceding choices, by order of disjoint descendant intervals. This gives the strict inequality for $g_i$.

**5. Limits.** An earlier occurrence of any ancestor's key copies all its descendants earlier in the row, by part 1. Thus a first key at depth d implies first keys all the way to that cut. For fixed d it follows that $p_{n,d}$ tends to $\nu(B_d)$, where $B_d$ is the first-occurrence test through d. These are decreasing events with intersection B. When $\nu(B)=0$, choose $d_i>d_{i-1}$ successively so that

$$
                 a_{d_{i-1}}\nu(B_{d_i})<\eta/(3m).
$$

All depths are now fixed. For large n on the subsequence (1) loses less than $2\eta/3$. There are only finitely many tiles based in row D. The fraction of each has a limit by the path hypothesis. Those with zero limit together cost less than $\eta/3$ eventually. Drop those tiles. Equality of lengths drops families only in their entirety. There are retained families since $\eta<1$. Half the smallest positive limiting fraction among their tiles gives the required c. $\square$

## The cost of pairing adjacent sites across run boundaries

For a different matching rule, restricting edges to run boundaries, the exact absolute error has a simple formula. An independent reader checked the identity and its conditional limit.

Let K begin with 1 and equal the list of lengths of its alternating runs of 1s and 2s. Write $P(x)=\sum_{i=1}^x K_i$. On cuts $0,\ldots,N-1$ take every pair $\{P(x)-1,P(x)\}$ contained in the prefix, with $x\ge1$. Put an arbitrary nonnegative weight on each pair, adding its weight to both sites. Write $w(y)$ for the weight received by site y, and

$$
 d_N=\min_w \sum_{y=0}^{N-1}|1-w(y)|.
$$

There is no constraint on the sum of the weights. Then $d_N$ is the number of odd-length maximal alternating blocks of the letters $K_1,\ldots,K_N$, splitting between every two equal consecutive letters.

If $P(n)/n\to\lambda$, then

$$
 \lim_{N\to\infty}d_N/N=(\lambda-1)^2/\lambda^2 .
$$

In particular even at $\lambda=3/2$ this cost is $1/9$ per site in the limit. This is a statement about absolute error in site weights.

### Proof

1. Each allowed pair is an edge between successive unlike letters, and every such edge is allowed. In one path component the alternating sum of the received weights is zero, because each edge contributes at the two ends with opposite signs. Thus the absolute error in that component is at least one if its number of vertices is odd. Giving weight one to every other edge beginning at the left, and zero to the rest, attains the bound in every component.
2. Put $a(N)=\max\{x:P(x)\le N\}$. A split in the prefix occurs exactly inside a complete double run. Between the splits in consecutive double runs numbered $i<j$ there are $2+(j-i-1)$ letters. As there is no 111 in the run lengths, $j-i-1$ is 0, 1 or 2. An odd interior component thus corresponds exactly to a 212 among the first $a(N)$ run lengths. At most two end components remain.
3. The run lengths themselves are K. Each occurrence of 212 in K specifies a singleton run of 1s, and conversely except at the ends. Such a run has odd run number t and $K_t=1$. Consequently

$$
 d_N=\#\{t\le a(a(N)): t\text{ odd},\ K_t=1\}+O(1).
$$

4. Write $E_m,O_m$ for the counts of 2s among the first m letters at even and odd indices respectively. Then

$$
 E_m+O_m=P(m)-m,\qquad
 E_m-O_m=2P(P(m))-3P(m)+[m\text{ odd}].
$$

The second equality follows by summing the signed lengths of the first m runs, starting with a negative sign. Hence the share among all m indices that are odd with letter 1 tends to

$$
 \lim_m(\lceil m/2\rceil-O_m)/m
 =\tfrac12\big(1-(\lambda-1)+\lambda(2\lambda-3)\big)
 =(\lambda-1)^2.
$$

Since $P(a(N))$ differs from N by at most one, $a(N)/N\to1/\lambda$. Applying this twice to step 3 proves the limit. $\square$
