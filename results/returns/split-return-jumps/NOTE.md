# Exponential jumps in the first return after one more parity bit

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** If the finite splits at cut 3 are unbounded but miss a positive height, requesting one extra matching bit sometimes forces an exponentially larger first return. Ordinary band returns and tests at cuts 4 and 5 give related sufficient conditions for Dekking's conjecture.

**Status.** Conditional hand proofs. The marked return, ordinary return and entrance results have separate checks. The optional sharper exponent for ordinary words uses a computed prefix bound.

**Disclosure.** These results were discovered with AI research tools, directed by the author.

---

## Three return rules

The first result treats the first later match at cut 3 using either ordinary parity matches alone or both ordinary and bitwise-complementary matches. The second counts the displacement of the first later ordinary copy of a padded band word. The third uses a fixed selection of tests at cut 4, site 5 and site 6. It needs no assumption on returns at cut 3.

A split means finite first disagreement. Exact ties are matches for the relevant rule. Existence of matches at all precisions and divergence of their first positions rules out exact ties for that rule.

## One more bit at cut 3

Let K be the usual Kolakoski word beginning 122112, P its prefix sum, c(x) the sequence of parities of Pⁱ(x) from i=0. Compare cuts y>3 to cut 3. Let F consist of positive integers s for which some c(y) agrees with c(3) for exactly s initial bits. Define R using the bitwise complement of c(3). Put A_i=(P−1)ⁱ(3), B_i=(P+1)ⁱ(3), using iterations of the indicated maps.

Assume **F is infinite and misses a positive integer**. No omission assumption is needed. Use either of two search rules throughout. Let d(q) be the smallest y>3 matching at least q bits of c(3), or allow either orientation in taking that minimum. Define

    k(q)=1+min{j≥1 : d(q)≤B_j}.

**Claim.** For each rule there is a fixed integer a≥1 such that for arbitrarily large q with q−1 in F,

    k(q)−k(q−1) ≥ q−a,
    d(q)/d(q−1) > (4/3)^(q−a−1).

The two rules need not give the same q. In particular log d(q)/q cannot have a finite limit. This concerns the location of the first match. It makes no assertion about time spent by a random-access decoder.

### Moving a missing height

Use the [band placements for cut 3](../../structure/cut-three-breaks/NOTE.md#the-band-placements-used). If complementary matches occur at arbitrary precision then F=R. Indeed, a witness u>3 to either kind of split at height h lies in a band i. Take a complementary match through i+h+1 bits. The reflected copy of band i puts u at a new cut above 3 with its first h+1 bits complemented. To see this, expand the reflection h further levels. At each level corresponding cuts have odd sum by the reflection formula, and corresponding run boundaries are carried to one another. This exchanges the two kinds of split. If the complementary precisions are bounded, only ordinary matches are used in either search at high precision.

Neither kind of exact tie is possible. Such a tie y must be at least 5, since cut 4 agrees with neither orientation through three bits. Place y in two consecutive bands j and j+1 with j≥1, using the same band placements. If h is a missing positive height, so are h+j and h+j+1. Otherwise translating y inside the relevant band by an ordinary split there gives a split at h in the orientation of y, which is impossible by the preceding paragraph. Iteration would make all heights in [h+mj,h+m(j+1)] missing for every m, hence all sufficiently large heights, contradicting infinitude of F. Thus d(q) and k(q) tend to infinity.

Write k=k(q). For large q the cut d(q) lies in both closed bands [A_j,B_j] for j=k−1,k, since B_{k−2}<d(q) and A_k≤B_{k−2} by A₃=B₁ and monotonicity. If h≥1 is missing from F and h<q then

    h+k−1 and h+k are missing from F.

Indeed, for j=k−1 or k, an ordinary split at h+j transports the cut d(q) inside band j to a later cut with exactly h initial bits equal to those of c(d(q)). The transported cut exceeds 3 since its interval begins at (P−1)ʲ(z) for the split witness z>3. Since d(q) matches in its chosen orientation past h, this gives h in F or in R=F. In particular one missing height implies arbitrarily late missing heights.

### A record and the crossing of its left edge

Choose a missing a≥1 and arbitrarily late runs [t,t+L−1] of consecutive members of F, starting just after a missing height t−1, with no earlier run of L+1 members in [a,t−1]. For unbounded lengths take successive records. For bounded lengths take the largest length recurring infinitely often and choose a missing a after the last longer exception. These choices are possible since F and its complement are infinite.

Now let q be the first precision with k(q)>t−a. It tends to infinity with t. Put b=k(q−1), c=k(q). We have b≤t−a<c.

* Above the crossing, the shift c−1 takes missing a to a missing height ≥t, hence ≥t+L. Therefore c≥t+L−a+1.
* Below the crossing, if t+L−b<q−1, every positive source in [t−b,t+L−b] has a shift by b or b−1 into the run. All L+1 sources must therefore belong to F. They start at or above a, and must end before t−1 since t−1 is missing. This contradicts the record. Thus b≤t+L−q+1.

Subtract to get c−b≥q−a. Strict increase of k means d(q−1) fails the next bit. This witnesses q−1 in F, using R=F when needed. Finally d(q)>B_{c−2}, d(q−1)≤B_{b−1} and B_{i+1}≥(4/3)B_i because each three letters contain a 2 and the pad covers the rounding. This gives the stated ratio.

### Consequence and limits

If the first returns exist for all q, tend to infinity, and have a finite exponential rate in the sense that log d(q)/q converges in ℝ, every positive ordinary split must occur. Indeed divergence excludes exact ties for the chosen search. Arbitrarily deep finite matches therefore give unbounded split heights in at least one orientation. If that orientation is complementary then F=R as proved above. A finite rate implies log(d(q)/d(q−1))=o(q), contrary to the claim if any height is missing. Full occurrence follows from the [bounded-gap criterion](../../structure/cut-three-breaks/NOTE.md#from-bounded-gaps-to-full-occurrence). Existence, divergence and regularity of these particular returns are open inputs.

Here two adjacent precisions straddle a single threshold, so the unknown run length cancels. No density estimate or experimental search is used.

## The first ordinary band return

K=122112… lists its own run lengths. Start at the empty interval after the first three letters. Replace its letters by their actual runs and add one site on each side. Repeat. Let W_q be the resulting factor after q steps, n_q its length and T_q the least **positive distance between its designated start and a later start of the same word**, allowing overlaps. Set T_q=∞ if there is no later start. For q≥2 the designated start is in fact the first start in K.

### Statement with no marked words

Suppose every W_q returns and the ratios T_q/n_q are unbounded. Put e_q=log(T_q)/log(n_q) for q≥2. If K omits a smooth word, then

* at arbitrarily large q, T_q/T_{q−1} ≥ (4/3)^(q−O(1)),
* either limsup e_q=∞ or limsup e_q − liminf e_q ≥ log(4/3)/log(5/3).

In particular under those two return hypotheses, a finite limit of the ordinary exponents forces every smooth word to occur. The same follows from limsup e_q < 1 + log(4/3)/log(5/3). The optional sharper bound below raises this last sufficient threshold to above 1.9999 using an external computer-assisted input.

The search is for the word itself anywhere later, without any parity, run alignment or other mark prescribed at the return.

### Exact decoding

Let P be the prefix sum, λ=P−1, ρ=P+1, A_q=λᑫ(3), B_q=ρᑫ(3). Then W_q=K(A_q,B_q]. Write d(q) for the first cut y>3 agreeing with 3 in the parities of Pⁱ for 0≤i<q. Here only ordinary matches are used.

All later starts, specified as cuts x>A_q, are precisely λᑫ(y) for such matches y, with

    x−A_q = Pᑫ(y)−Pᑫ(3).

The forward direction from y is the padded placement of [simultaneous placement of marked words](../../structure/rank-transfer-at-splits/NOTE.md). Conversely W_1=12 and its middle cut is the end P(y) of a run of ones, y odd. Its start is λ(y). The only earlier possibility than y=3 is y=1 at start cut zero. In W_q for q≥2 the two pads have colours opposite to their respective interior neighbours. Remove them from any occurrence. The exposed cuts are run boundaries and the complete runs between them read off an occurrence of W_{q−1} at a cut u with P(u)=x+1. In particular u≥1, excluding the extra W_1 at zero in the first such step. By induction u=λ^{q−1}(y) for a match through q−1 with y≥3. The first interior run colour gives u≡A_{q−1} modulo two. By the displacement identity at level q−1, this gives agreement of the next parity. This proves the converse, excluding all earlier occurrences for q≥2. Strict increase gives

    T_q = λᑫ(d(q))−A_q

whenever finite. Failure at one level persists at all later levels.

### Comparing positions and lengths

For i≥1, (4/3)B_i≤B_{i+1}≤(5/3)B_i+2 since neither letter occurs three times consecutively. Also A_q≤B_{q−2} for q≥3 since A₃=B₁. Thus (7/16)B_q≤n_q≤B_q for q≥3, log n_q grows between q log(4/3) and q log(5/3) up to additive constants, and n_q≤2n_{q−1}+2.

A fixed exact match y>3 gives T_q≤B_{q+j} for any fixed j with y≤B_j. Hence T_q=O(n_q), excluded by hypothesis. Therefore d(q)→∞ and finite ordinary split heights are unbounded. They cannot include every positive height under omission by the [bounded-gap criterion](../../structure/cut-three-breaks/NOTE.md#from-bounded-gaps-to-full-occurrence).

Use [One more bit at cut 3](#one-more-bit-at-cut-3) in its ordinary version, writing b=k(q−1), c=k(q) with k(r)=1+min{j≥1 : d(r)≤B_j}. At the resulting crossings c−b≥q−a for a fixed a. We have d(q)>B_{c−2}, so eventually d(q) exceeds B_{c−3} by at least six. When cuts differ by g≥6, applying λ to the larger and ρ to the smaller preserves at least g separation since g+⌊g/3⌋−2≥g. Consequently

    λᑫ(d(q)) ≥ B_{c+q−3},    λ^{q−1}(d(q−1)) ≤ B_{b+q−2}.

Their ratio is at least (4/3)^(c−b−1). Subtracting A_q above and A_{q−1} below preserves this lower bound for large crossings, since A_q≤2A_{q−1} and the denominator stays positive. This proves the distance jump. The first of the two comparisons also proves T_q/n_q→∞ whenever d(q)→∞ and all returns exist, without restricting q to crossings.

Now liminf e_q≥1. If e_q is bounded above, the change from log n_{q−1} to log n_q in the denominator costs o(1) in the exponent because the logarithms differ by O(1). Divide the log distance jump by log n_q. This gives the claimed oscillation and the sufficient threshold.

### Optional constants

With [the density bound, Theorem B](../../density/density-bound/NOTE.md) as an input, the lower and upper asymptotic bounds on B_{i+1}/B_i are 1.499975 and 1.500025. Apply the argument with a slightly smaller lower base and slightly larger upper base, then take limits. The exponent gap becomes at least log(1.499975)/log(1.500025)>0.9999. No rerun of that computation is claimed. If the mean letter converges to any value, the same reasoning gives a gap of at least one.

### Scope

The left endpoint moves and both pads are specified. The present test does not assume bias, recurrence of K, or a typical starting point. It does not prove the return hypotheses, a bound on their exponents, or equality of the two limiting exponents.

## The entrance tests at cuts 4 and 5

Let K=122112… list its own run lengths. Write P(x) for the sum through x, C(x) for the bits Pⁱ(x) mod 2 starting at i=0, λ=P−1 and ρ=P+1. A match at precision q means agreement of the first q bits. A split at t is agreement through t bits and disagreement at index t. Exact ties are matches but never splits.

Choose any nonempty collection of the following tests, kept fixed throughout. In each test y is the **starting cut** of the later occurrence.

| Test | Required for a q-match |
|---|---|
| cut 4 | y>4 and C(y) matches C(4) |
| site 5 | same, and K_{y+1}=1 |
| site 6 | y>5 and C(y) matches C(5) and K_{y+1}=2 |

Let d(q) be the least y passing **any** selected test. For splits impose the same location and letter conditions.

**Claim.** Suppose finite split heights in the selected tests are unbounded. If K omits a smooth word, there are a constant a and arbitrarily large q with a split at q−1 in some selected test and

    d(q)/d(q−1) ≥ (1/2)(4/3)^(q−a−1).

In particular if d(q) exists at every precision, tends to infinity and log d(q)/q has a finite limit, K contains every smooth word. Existence and divergence imply the required unbounded finite splits, since no qualifying cut is an exact tie in this case.

This works for either letter alone or the earlier of their separate returns. It never joins independently supplied arms. It assumes no matches at cut 3.

### A common sequence of intervals

Put a_i=Pⁱ(2), I_i=(a_i,a_{i+1}] and D₆=I₆=(23,34]. For i≥6 let D_{i+1} be the padded expansion of D_i, sending (l,r] to (λ(l),ρ(r)]. Thus D_i contains I_i. We identify intervals with their K words when taking ranks.

Use the following sources U_h. For cut 4 or site 5, use **only the empty cut 4**, expanded with pads h times, giving (λʰ(4),ρʰ(4)]. For site 6 use the entire one-letter seed (5,6], giving (λʰ(5),ρʰ(6)]. Set e=0 for the former and e=1 for the latter. For i≥6,

    D_i ⊆ U_{i−e} ∩ U_{i−e−1}.

At i=6 the largest relevant left endpoint is λ⁶(4)=λ⁵(5)=23. The smaller right endpoints are ρ⁵(4) and ρ⁴(6), both ≥34 because ρ(4)=7=a₃ and ρ²(6)=16≥a₅. These checks use the actual prefix. Iterate by monotonicity.

A match at y through h bits translates U_h to the padded expansion of the matching seed, by displacement Pʰ(y)−Pʰ(x) with x=4 or 5. At each step equal run colours and lengths give equal whole images and the two exterior sites agree since colours alternate. At the two central cuts Pʰ(x), Pʰ(y) any remaining bits agree. Moving to corresponding positions through identical letters preserves agreement and exact first difference by the bijective crossing rule in [the padded-band and decoding lemmas](../cut-three-marked-defects/NOTE.md).

If a_k≤y<a_{k+1}, k≥6, the matching seed fits D_k, including at a seam. Hence its h-fold padded expansion fits D_{k+h}. For each i from 6 through the matching precision, either embedding above gives a translated D_i inside

    D_{i+s−1} and D_{i+s}, respectively in some order,     s=k−e.

Any prescribed r-bit marks survive if the match extends through i+r bits. In particular each high D_i defined below shifts to two high intervals. The shift works for a single match, without a second occurrence at a neighbouring generation.

**Small cuts.** For precision ≥5 no later qualifying y is below 23. For cut 4 the reference iterates start 4,6,9,14,21. Among even candidates 6,…,22 only 8,16,20 agree in the second bit. Their iterates through first difference are (8,12,19,29), (16,24,36), (20,30,45,68,102). For site 6 the reference starts 5,7,10. The only odd candidates below 23 with the required outgoing letter are 7,11,17, giving (7,10), (11,17,25), (17,25,37). All entries follow by prefix summation from 122 and appending run j of length K_j and colour 1 for odd j, 2 for even j, starting at j=3.

### Why there are highs and lows

Under omission let R be the maximum two-return rank of the D_i, finite by [the two-return rank theorem](../../structure/omission-markers/NOTE.md). The rank starts at zero for a mixed word. A word reaches the next level when two pairs of equal factors at the preceding level have independent vectors of intervening letter counts mod 2. Call D_i high at R and low otherwise. There are arbitrarily late highs by shifting one maximum via increasingly deep finite splits, whose witnessing cuts escape.

Any finite collection of marked occurrences drawn from these intervals can be put in one D_j. Use the two shifts as in [simultaneous placement of marked words](../../structure/rank-transfer-at-splits/NOTE.md). In each round choose a common match deep enough for every current height plus the requested marks. After m rounds every initial height i can be sent to all heights from i+Σ(s−1) to i+Σs using the same successive shifts. These ranges eventually intersect.

At a split t≥6 use i=t+e. The translation of U_t gives a copy of D_i at odd displacement. The translation of U_{t−1} gives another at even displacement with odd P-difference at the starts by transport of exact first difference. These two copies and the original all occur in D intervals. Place them jointly with two bits retained. Three distinct marks give independent returns since (cut difference,P-difference) maps invertibly to the two parity counts. Thus D_i is low, giving infinitely many lows. This also rules out a qualifying exact tie under these hypotheses: its fixed two consecutive shifts would propagate a high to all sufficiently late indices.

### One-bit jump

Use the record crossing argument above on the D ranks. Let s(q) be the least available s at precision q≥5. It is nondecreasing and tends to infinity since exact ties are excluded.

Fix a high index a≥6 so there are arbitrarily late low runs [t,t+L−1] with t−1 high and no earlier run of L+1 lows since a. Use new records for unbounded lengths, otherwise the largest recurring length after all longer exceptions. Take the first q≥5 with s(q)>t−a. As t grows, q grows. Put b=s(q−1), c=s(q).

The high at a shifts by c−1 to an index ≥t, hence ≥t+L. Thus c≥t+L−a+1. If t+L−b≤q−1, then every index in [t−b,t+L−b] can be shifted by b or b−1 into the low run. Those L+1 indices start at or above a and are all low. Since b≥5 they start before t−1, so cannot pass through that high. This contradicts the record. Therefore b≤t+L−q and c−b≥q−a+1. A witness giving b must fail the next bit.

Finally d(q)≥a_c and d(q−1)<a_{b+2}, allowing for the two different values of e. Each three letters contain a 2, so a_{j+1}−2≥(4/3)(a_j−2). For large q this gives the stated estimate.

The new input to the crossing is the common padded interval at the actual cuts 23 and 34. Growth of the search distances at cut 3 alone gives no rate here. No finite limiting exponent or even unconditional supply at an entrance is proved here.
