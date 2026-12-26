# Ordinary returns to a band when the history at cut 3 is isolated

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** If cut 3 has an exact later return and its history is isolated by a finite prefix, one branching class governs the ordinary occurrence count of each sufficiently high fixed band. For a finite class, the number of different return words grows at most logarithmically in their maximum length.

**Status.** Two separate conditional arguments have hand checks. The main exponent permits an infinite class. The logarithmic upper bound requires a finite class. The class construction and return-ratio proofs are included below.

**Disclosure.** These results were discovered with AI research tools, directed by the author.

---

## Setting

K starts 122112 and lists its own run lengths. A cut history C(x) after x letters lists the parities of its successive positions under iteration of P, the prefix sum of K. The assumption is that the history C(3) has a strictly later exact match and that some initial segment of h bits of C(3) determines it at every actual cut. Both are required throughout. Use λ=P−1, ρ=P+1 and W_s=K(λˢ(3),ρˢ(3)].

An occurrence count counts starts, allowing overlaps. A return-word count counts distinct words between consecutive starts. The first section below gives the latter under finiteness of one class. The second gives the former with separate hypotheses for the frequency and ratio conclusions.

## Finding the branching class

A marked word records its edges, and an ordinary word forgets the marks. An edge at cut x is the pair (C(x),K_{x+1}). Let T replace it by the marked edges of run x+1. This depends only on the edge. The first column is obtained by deleting the initial bit, and crossing a letter a at column bu gives first bit 1−b and crosses the letter 1+b exactly a times on u. This is bijective at each finite precision by induction. The directed graph has one arrow to each child in this expansion. Paths count child positions, including distinct slots with the same target. An edge is growing if the lengths of its iterated images tend to infinity. An H iterate means an iterate of any edge in H, and the H language consists of factors of these iterates. We use ordinary expansion T for edges and whole words, reserving padding for the bands.

At cuts x≥3 a move takes P(x) or P(x)±1. Its resulting column depends only on C(x), by deletion and the crossing rule in either direction. The cuts reached in j moves are exactly [λʲ(x),ρʲ(x)] since neighbouring sums differ by at most two. The fully marked intervening word depends only on the starting column. Each step expands the old word and includes the adjacent site on each side, whose colour follows from the endpoint parity. The positions of prescribed routes relative to the central cut Pʲ(x) agree for equal starting columns.

Every cut above 3 belongs to a positive band since the first two ranges are [4,6] and [5,10] and overlap persists. Fix a route from 3 to a later occurrence of q=C(3). Its composition is strictly increasing, so iteration gives arbitrarily late occurrences of q. Choose one y with λ(y)−y≥6 and k large with λᵏ(3)≤y<λᵏ⁺¹(3). Then y belongs to bands k and k−1 by λ³(3)=ρ(3). Follow the two routes to y in opposite orders. The resulting equal-length loops of length b=2k−1 end at cuts at least six apart. Indeed the two bands from y of ages k−1 and k are separated, since a gap g≥6 becomes at least g+⌊g/3⌋−2≥6. This separation holds at every starting cut with column q. Arbitrary choices of these loops for n blocks thus yield 2ⁿ different cuts, still separated by at least six after the first differing block.

Fix a band W_l containing a q cut with at least three letters on each side, possible by choosing a middle return among four separated ones. From this cut every route stays inside the whole expansion of W_l with at least three sites to spare on either side, because three sites expand to at least four and a move costs at most one. For large n the 2ⁿ cuts after nb steps cannot all be close to boundaries between the fixed number of tiles T^{nb}v for edges v of W_l. Thus some edge e in W_l has an iterate containing a q cut with at least three sites on either side. From there every sufficiently large number of steps can end again at q by concatenating the loops of coprime lengths k,k−1. Expanding a further j steps contains the whole marked W_j by the same margin argument. In particular T^m e contains W_l and hence e for every large m. Using the two separated loops before those last l steps gives two disjoint copies since their separation survives padding. Consequently the strongly connected component H of e has period one and a state with two internal child slots. Every sufficiently large W_s contains e, since it contains T^{s−l}W_l. Every marked factor of an H iterate occurs arbitrarily late, since arbitrarily large powers of T on e contain arbitrarily many e copies by branching.

For s≥h each ordinary occurrence of W_s recovers s column bits at a cut by [pad decoding](../ordinary-strip-tests/NOTE.md#removing-a-level), including the last empty parent. Isolation therefore forces all marks of W_s. Conversely every sufficiently late ordinary occurrence of any fixed length lies inside some band since successive overlaps grow without bound. Thus words occurring arbitrarily late are exactly the ordinary projections of factors of H iterates.

## Distinct return words in a finite branching class

Suppose some later cut has the full column q=C(3) and every cut matching h bits of q has column q. Enlarge h to separate cuts 0,1,2. Assume the associated branching edge class H is finite. All other histories may be infinite in number.

A return word runs from one start up to but excluding the next. It is late if the return word together with the following occurrence recurs arbitrarily late.

**Test.** For each sufficiently large fixed s the number of distinct late unmarked returns to W_s with lengths in [n,2n] is bounded independently of n. The number of distinct returns in K including nonlate returns with lengths ≤n is O(log(2+n)). If H has a growing outside descendant, even the late count through n is Ω(log n). This lower bound applies in particular when there are infinitely many actual histories.

### Inputs and the word that detects the class

Fix s large enough for detection of e in U=W_s as above. Every occurrence has this edge at the same offset. There is a common m such that every T^m(v), v in H, contains U. Indeed each reaches e, which generates U at every sufficiently large depth. Take the maximum threshold over finite H.

### Counting gaps

Write D for descendants outside H. They stay outside. In an H iterate, two consecutive H edges with D only between them have a most recent common ancestor. At their separation it emits two H children. Subsequently the left edge must follow the last H child and the right edge the first H child at each step. Thus the gap including its two marked ends is determined by the branch and the number of steps since separation. Its interior length g updates by taking the letter sum in the gap and adding at most two outside children of the endpoints. In particular

    g + floor(g/3) ≤ g′ ≤ 2g + 2.

For g≥3 the length grows by a factor at least 6/5. Hence only boundedly many distinct such marked gaps can have lengths in [n,2n], uniformly in n, since H is finite. For g<3 use crossing at most two letters from a fixed endpoint.

Place a long late complete return in a sufficiently deep H iterate, possible by following an internal loop to its generating edge before expanding. Partition into m-level tiles. Each tile from H contains U, each intervening string of D tiles contains none. There is an H edge in each U, which must come from an H tile. Take the last tile meeting the first U in an H edge and the first tile meeting the second U in an H edge. For sufficiently distant starts these tiles are distinct and ordered. No intervening H tile is possible. It would contain U starting strictly after the first start, since it lies after a tile meeting that occurrence. It would end strictly before the second occurrence ends, so its start would precede the second start.

Thus the distance between starts differs from the m-image length of a D gap by at most 2(2^m+|U|). The return word is determined by this gap and a bounded choice of end trims or additions. The m-image length of g letters lies between g and 2^m g, so a dyadic distance range meets boundedly many gap scales. This proves the late upper bound.

A complete return (the return word together with the following U) outside the H language starting after c with λʲ(3)≤c<λʲ⁺¹(3) must reach beyond ρʲ(3). Except for finitely many j, the next start is then beyond λʲ⁺¹(3). There is at most one such return per j. The overlap above grows at least geometrically by applying P and adding two, so there are O(log(2+n)) such returns of length ≤n.

If D has a growing edge, place it between H edges by taking an iterate of the middle of three copies of a generating H edge. The nearest H edges around it give a gap growing without bound. For each large member of this gap family expand by m, and take the last U starting before the D part and its successor. Both end tiles contain U, and no occurrence is wholly inside the D part. Their distance lies between g−|U| and 2^m(g+2). These complete returns are late. As g′≤2g+2 and the gaps tend to infinity, the distances meet a positive fraction of logarithmic scales. Finally, if actual histories are infinite, H has infinitely many descendants by the band covering. The only nongrowing marked edge has letter 1 with column 0∞. All others reach a double and then grow by absence of triples.

## Growth of the class detected by the band

Continue with the same assumptions of isolation and a later exact match. We now allow infinite H. Keep the detecting edge e and sufficiently large fixed s from the construction. Write U=W_s.

Let N_t(x) count ordinary W_t occurrences completed in sites 1 through x. Let M_s(x) be the maximum number of U occurrences wholly inside any x consecutive sites. Let X_n=Pⁿ(4). From e let R_n count n-step returns to e and F_n first returns, with R₀=1. Set r=lim R_n^{1/n}>1. This follows by concatenation, branching and period one. Call H **critical** if limsup R_n/|Tⁿe|>0. A bridge is a path returning to e, and a first return makes no intervening visit to e.

### Which conclusions need which hypotheses

| Additional assumption | Conclusion |
|---|---|
| None | N_s(x)=r^{n+o(n)} when X_n≤x<X_{n+1}. Also limsup N_s(x)/x>0 iff H is critical. |
| F_n/R_n→0 | For every fixed t≥s, N_{t+1}(x)/N_t(x)→1/r and N_t(P(x))/N_t(x)→r. Zero marker density is allowed. |
| H finite | The preceding ratio hypothesis holds. Uniformly for X_n≤x<X_{n+1}, N_s(x) and M_s(x) are both comparable to rⁿ up to fixed positive constants. Noncriticality implies M_s(x)=o(x). |
| H critical and e positive recurrent (in particular finite critical H) | U has a positive limiting frequency and P(x)/x→r. |
| P(x)/x→μ | N_s(x)=x^{log r/log μ+o(1)} and r≤μ. If H is also finite the same exponent holds for M_s. |
| H finite and P(x)/x→3/2 | r<3/2, hence M_s(x)=O(x^{1−ε}) for some ε>0. In particular H is noncritical. |

Finiteness here concerns only H. No finiteness condition is placed on outside descendants.

### Actual rows, including infinite H

V=W₁ is precisely K(4,P(4)] with marks. The tail from site 5 is the concatenation V,TV,T²V,… . Every edge v of V is reached by e in a fixed number d(v) of steps since e generates every marked W_j, including V. At least one v₀ in V reaches e, since the original W_s itself lies in the tail. Such v₀ lies in H. In particular for Lₙ=|Tⁿe|,

    |TⁿV| ≤ Σ_{v in V} 2^{d(v)} Lₙ.

Indeed Tⁿv lies in T^{n+d(v)}e. The prefix ending at row n also has length O(Lₙ), since |TⁿV| is the number of twos in the prefix through Pⁿ(4), at least ⌊Pⁿ(4)/3⌋ by absence of 111. In the other direction Lₙ≤2ᵇ|TⁿV| for any fixed path of length b from v₀ to e.

**Two implications.** Positive upper natural frequency of U gives positive upper natural frequency of e. Thus in infinitely many complete rows a positive fraction of edges are e. Otherwise their shares tend to zero, giving the same at row ends by averaging and at every prefix by rounding up to the next end, at most doubling the length. Fix v in V giving at least cLₙ such e's along a subsequence, c>0. Then T^{n+d(v)}e has those e's at cost at most 2^{d(v)}Lₙ in length. Conversely, from v₀ reach e in b steps. Expand n steps on a critical subsequence and then a fixed m more, so each e produces a U. This m exists by strong connectivity and membership of U in the marked H language. The distinct copies sit in row n+b+m, whose terminal prefix has length O(Lₙ) by the displayed comparison and doubling.

For the exponential count, row j contributes at most Σ_v R_{j+d(v)} anchors by prepending the fixed paths. Conversely row n−1 contains at least R_{n−1−b−m} complete copies of U by the same construction through v₀. Summing the upper bound through row n and using r>1 proves the exponent.

### Finite H and the mean

The internal matrix is finite primitive, so R_n is comparable to rⁿ. Deleting e strictly decreases the spectral radius by Perron–Frobenius, hence F_n/R_n→0 since a first return cannot leave H. The preceding row bounds give the fixed-factor prefix comparison.

Every tile Tⁿh for h in H has length ≥cX_n with c>0 independent of h,n. Indeed, repeat the comparison with V using h in place of e, then use finiteness. Beyond X_n split K into n-tiles coming from the tail beyond cut 4. Every tile coming from outside H has no H edge, since every edge in that tail descends from H. An interval of length x<X_{n+1}≤2X_n can meet at most 2+2/c tiles from H, including partial tiles. Each contains O(rⁿ) anchors. Add O(rⁿ) from the initial prefix through X_n. This bounds M_s, and M_s≥N_s supplies the lower bound. Noncriticality now gives M_s(x)=o(x) by the prefix result.

If P(x)/x→μ then X_n=μ^{n+o(n)}. Substitution gives the stated exponents and r≤μ since N_s(x)≤x. For finite H the matrix has integer entries. Its Perron root is an algebraic integer, so cannot be 3/2.

### Ratios for the return counts

Assume F_n/R_n→0. A uniform length-n path from e to e is a list of first-return paths, called excursions. Conditional on the multiset of excursions its order is uniform. Put δ_L=sup_{j≥L} F_j/R_j, using zero where R_j vanishes.

The number of excursions tends to infinity in probability. For a fixed count k, one excursion has length at least n/k. By exchangeability place it first at cost k, then replace it by an arbitrary returning path of the same length. From the output the final k−1 excursions determine the split. Thus the probability of exactly k excursions is at most kδ_{⌈n/k⌉}.

The first excursion length is tight. Consider the event that the first length j is at least L and the next two are each at least j. For each fixed j and admissible suffix distribute the mass of the F_j possible initial excursions uniformly over all R_j−F_j bridges of length j having at least two excursions, keeping the suffix. For a given output and proposed split after i≥2 excursions, j and the suffix are determined, so the incoming mass at that split relative to one uniform output is at most δ_L/(1−δ_L). Moreover the next two lengths must strictly exceed each of the preceding i lengths. By exchangeability this has probability at most 1/binom(i+2,2). Sum over i≥2. Thus the event has probability O(δ_L). It accounts for at least a third of the probability that all first three lengths are at least L. If p is the fraction of excursions of length at least L, that latter probability is E[p³]+o(1) by sampling without replacement. Jensen's inequality bounds the limiting upper probability of a long first excursion by O(δ_L^(1/3)).

Along any subsequence take a further weak limit of the random vectors of empirical excursion frequencies, using compactness of the countable product of unit intervals. Tightness and finiteness of each bounded-length list of possible excursions imply that the limit vector Z has total mass one almost surely. For a fixed ordered list u of excursions let Z(u) be the product of its coordinates. The limiting probability of beginning with u is E[Z(u)] by sampling without replacement. At every sufficiently large n that probability is R_{n−d}/R_n where d is the total length of u. Hence for lists u,v of equal total length the three lists uu, uv, vv give E[(Z(u)−Z(v))²]=0. These identities hold simultaneously. Comparing repeats of any two excursions of lengths i,j to total length ij shows that every excursion of length j has mass z^j for one common z>0. Normalization Σ F_j z^j=1 determines z uniquely.

Thus the ratios tend to z^d for all realizable d, including two consecutive large integers d,d+1 by period one. Dividing those two limits gives R_{m−1}/R_m→z. Taking logarithmic averages shows z=1/r. This proves the ratio for all fixed shifts, and Σ F_j r^{−j}=1.

### The adjacent-band ratios

Assume F_n/R_n→0 as in the preceding argument.

Sample a uniform terminal e in Tⁿe. For fixed lists of initial and final first-return paths of total length d, the probability is R_{n−d}/R_n→r^{−d}. Those limits sum to one for any fixed list counts by Σ F_j r^{−j}=1. Thus the initial and final lists are asymptotically independent, each with iid excursions, a specified path of length j having probability r^{−j}. For any fixed h in H, condition an e bridge of length n+a on an initial path e→h of length a. When there are at least a excursions, which has probability tending to one, the first a decide this event. Its limiting probability is positive by closing the path. Hence #e(Tⁿh)/R_n has a positive limit, and the final list law is unchanged.

Choose a loop e→e landing between two other e copies. Its excursion list occurs arbitrarily far back almost surely in the limiting backward list by independent trials. At such a loop ending d levels above the terminal site, a Tᵈe flanks the chosen subtile on each side. Thus any fixed window about the terminal e is determined with probability →1 by taking sufficiently many final excursions in the limit for each fixed h. For any fixed word G containing U use that occurrence’s designated e as anchor. Therefore #G/#e has the same limit in Tⁿh for all h, positive if G lies in an H iterate by a fixed expansion from e.

The ratio persists on actual prefixes. Subtract the limiting constant times #e from #G. On any initial part of a row TⁿV the discrepancy is o(R_n) uniformly. Split into subtiles at fixed depth m from the top. Each complete subtile has negligible discrepancy divided by R_n by the fixed-h result and R_{n−m}/R_n→r^{−m}, or has no e at all. Join errors are bounded at fixed m. The single unfinished subtile has vanishing relative e count as n→∞ then m→∞, since its share within the parent V letter is a forward path cylinder probability. The limiting forward law is atomless, even after the fixed conditioning above, by the independent excursions. Finite branching makes the largest cylinder probability tend to zero. Sum over rows by eventual geometric growth of R_n, using the preceding complete row for the lower bound.

Every sufficiently large W_t contains U since W_s contains e and T^{t−s}e eventually contains U by period one. In Tⁿe the W_{t+1} count equals the W_t count in T^{n−1}e up to bounded end errors by decoding one pair of pads with the forced marks. Divide by R_n to get the adjacent-band ratio, which transfers to prefixes by the preceding paragraph. N_{t+1}(P(x))=N_t(x)+O(1) for every t≥s now carries the ratio back to s and gives the dilation limit. In the backwards step use N_{t+1}(x)/N_t(x)=(N_{t+2}(P(x))+O(1))/(N_{t+1}(P(x))+O(1)), with both counts diverging.

### When the mean follows

Assume H critical and e positive recurrent, meaning Σ F_j r^{−j}=1 and m=Σ j F_j r^{−j}<∞. This includes every finite critical H by the preceding spectral argument and renewal. The classical discrete renewal theorem for the aperiodic probability law (F_j r^{−j}) gives R_n/rⁿ→1/m, so F_n/R_n→0. Write B_j for the number of j-step paths from e avoiding e at every positive step, including exits, B₀=1. Then S=Σ B_j r^{−j}<∞. Indeed the last-visit identity below with v=e gives |Tⁿe|=Σ R_{n−j} B_j. Truncate at any fixed j bound, divide by R_n and take the critical subsequence. Each partial sum is bounded by the same constant.

For a fixed descendant v let a_n(v)=#e(Tⁿv). Split at the last visit to e to get

    |Tⁿv| = b_n(v) + Σ_{j=0}^n a_{n−j}(v) B_j.

Here b_n counts paths never visiting e, even initially. It vanishes for v=e and otherwise is bounded by B_{n+d} by prepending a shortest path from e to v of length d. Also a_n(v)≤R_{n+d}. Thus |Tⁿv|/R_n tends to S times the limit of a_n(v)/R_n by dominated convergence. That latter limit was proved above and is zero for outside edges. Apply the same unfinished-row argument to length minus S times the e count. The largest relative subtile length tends to zero in the same iterated limit by the fixed-v formula. Therefore #e through x divided by x tends to 1/S. The positive U/e ratio gives a positive limiting U frequency. Now N_s(P(x))/N_s(x)→r forces P(x)/x→r. For finite H this rules out 3/2 in the positive case.

### Scope

Existence and isolation of a later match remain open. For general infinite H neither the first-return ratio hypothesis nor a prefix mean is established. The uniform interval estimate is asserted only for finite H. The separate return-word comparison concerns the number of distinct returns.
