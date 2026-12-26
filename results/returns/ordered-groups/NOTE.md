# Ordered groups of copies with common split heights

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** Given sufficiently many disjoint last occurrences of length n in a polynomial prefix, a single row contains polynomially many ordered groups of disjoint copies of a shorter word. All groups use the same logarithmic number of split heights, and every copy is last at a common finite precision.

**Status.** Conditional theorem. The proof does not establish the required supply of disjoint last occurrences.

**Disclosure.** Developed with AI research tools directed by the author. The argument received independent blind review.

K=122112… lists its own run lengths. Let P be its prefix sum, and C(x) the parities of its iterates at a cut x beginning with x itself. A word at x of length L occupies sites x+1 through x+L. A split at t means identical words and columns agreeing for exactly t bits before differing. Agreement at precision j means agreement for at least j bits. Put N_i=Pⁱ(2). A row consists of the sites in (N_i,N_{i+1}]. Bit indices start at zero and label coordinates start at one. All logarithms are natural.

**Claim.** Fix ε>0. For all sufficiently large n, suppose N=floor(n^(1+ε)) and every n-word at cuts 0≤x<N lacks a later copy. Then for constants γ,c>0 depending only on ε the following objects exist.

* One word W of length between H/2 and H, H=floor(n^γ), and one row ending by N. There are d≥c log n and j=O(log n) and common heights d≤t₁<…<t_d≤j−2d.
* There are 2^d groups of 2^d occurrences of W each, all mutually disjoint inside this row. Groups have distinct binary labels of length d. All occurrences in a group come before every occurrence of the next group in spatial order. This order need not be lexicographic.
* For labels first differing at coordinate r (one-based), every cross-pair splits at t_r. Every selected occurrence is itself the last in K at precision j.

Thus the first group has 2^d common strictly later witnesses per height. The witnesses for different heights can be taken in different groups. At every offset within W the same pairs retain their exact split heights for the remaining letters. In particular this gives a polynomial number of consecutive cuts with polynomial-length forward words by using the first half.

In fact it suffices to have ≥floor(n^ε)/2 **disjoint** n-words ending by N at their last starts. The claim needs no counting-rate hypothesis, rank or frequency input beyond this stated obstruction. The original hypothesis follows if the first cut supporting a later n-copy is ≥N. Conversely absence of such configurations at all sufficiently large n for every ε>0 would bound that first cut by n^(1+o(1)) as an upper estimate.

## Reducing disjoint last starts

The initial hypothesis provides the required blocks by taking successive nonoverlapping n-words. Take γ=min(ε/20,1/4). For each block replace it by the shortest interval of parent runs covering it, counting either boundary run even if only partly present. Repeat until the first width ≤H, after j steps. The terminal width is >H/2 since the preceding width was >H and runs have length ≤2. A child of width m has a covering parent of width l with (4/3)l−1≤m+2 by no 111. Thus j=O(log n), and j tends to infinity by n≤2^j H.

The ancestor of each block is a word of run lengths, hence a word of K. Its j-fold expansion contains the original block. A later copy of the ancestor through j bits would give the same expansion strictly later by matching colours from the column, hence a later copy of the original block at its original relative offset. This is impossible.

For clarity, the number of words of any one length L is O(L⁵). Indeed for every cut x write P(u)≤x<P(u+1). The length-L word is determined by the parity of u, the offset zero or one in the run, and the next ceil(3L/4+3) letters at u. These emit enough sites by no 111. This gives a recursive factor count with multiplier four, and log 4/log(4/3)<5 (iteration of the affine length bound to a fixed cutoff takes log L/log(4/3)+O(1) steps). Therefore at most O(H⁶) possible terminal words occur over these lengths.

Group blocks by j and terminal word. At any fixed j, the covering ancestors are the shortest intervals of j-level tiles intersecting the original blocks, by nesting of run partitions. Two disjoint original blocks can meet the same j-tile only at a common boundary tile of their two covers. In particular two covers of equal terminal width >H/2>1 have distinct starts and share at most one site. Keep alternate covers to make them disjoint. Their terminal positions are within the prefix through N because replacing a site by its run index never increases it. Discard covers crossing row boundaries or starting before cut 2, and select a row with most remaining covers. There are O(log N) rows meeting the prefix and only O(log N) losses after thinning. The row might extend beyond N, but the ancestors end much earlier: their endpoints are at most (3/4)^j N+O(1) by P(u)≥(4/3)u−1 and bounded boundary adjustment. Since j→∞ and the row end is at most twice its start, it too is below N.

This leaves at least n^(ε/2) disjoint occurrences of one W in one row with common j, since the pigeonhole costs are O(H⁶ log n log N) and 6γ≤0.3ε. Their j-bit strings are distinct by the last-start property.

## A binary selection and spatial ordering

The selection below uses the winning-set recursion. See [Salo, Lemma 1](https://arxiv.org/abs/1911.08146v2) for the general counting principle. We include the binary argument to specify how the actual occurrences are selected.

For a family of distinct length-j strings call a set of bit indices realizable if we can choose a string for each binary label of that size with pairwise first disagreements exactly at the corresponding indexed coordinate of first label difference. The empty set requires one string. There are at least as many realizable sets as strings. Induct on j. For the two first-bit classes, take the union of their realizable suffix sets without bit zero, and also the intersection with bit zero adjoined. The latter works by using the two selections below the two first bits. Union plus intersection has the sum of the two cardinalities. The empty family and j=0 start the induction.

With j≤C log n, the number of sets of size <4d for d=ceil(c log n) is less than n^(ε/2) if c is sufficiently small. For instance bound the sum by (4d+1)(ej/(4d))^(4d) using 4d≤j/2, possible since 2^j≥n^(ε/2). Hence there is a realizable set of at least 4d levels. Keep exactly 4d by fixing surplus label digits.

Fix the first d digits and group the chosen strings by the next d digits. Each group has 2^(2d) members and cross-group first differences occur at the indicated middle d levels, which have at least d levels before them and 2d after. To separate groups in space, scan left to right until one remaining group has provided 2^d members. Keep those, remove that group, and restart after this point. Each other group has lost fewer than 2^d candidates at this step. With 2^d groups total, the final group still has at least 2^(2d)−(2^d−1)² = 2^(d+1)−1 members. For each height, flip just the corresponding digit of the first group's label. All selected members of the resulting group give later witnesses for every member of the first. This proves the assertion. Crossing an identical letter acts bijectively on every finite column by [the run rule](../signed-gaps/NOTE.md#transport), preserving first disagreements at every offset. □

## Scope

The [expansion-scale estimate](../repeats-at-expansion-scale/NOTE.md) supplies many later copies at most cuts on its own scale. Here the input consists of disjoint last occurrences. The [late-strip tree](../../structure/late-strip-splits/NOTE.md#ordered-copies-and-full-binary-trees) allows split heights to vary across a level. Here all groups use the same levels, but we do not obtain the configuration in every sufficiently late row.
