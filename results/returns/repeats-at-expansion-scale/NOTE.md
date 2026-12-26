# Many later copies at the expansion scale

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** At almost every cut of a sufficiently long expansion prefix, a word longer than the mean length of an appropriate expansion tile by a fixed power of the prefix length has polynomially many disjoint later copies.

**Status.** The expansion-scale estimate was checked by hand. Its conversion to a bound on the first repeat uses the stated orbit-growth hypothesis.

**Disclosure.** These results were discovered with AI research tools, directed by the author.

---

## Copies for most starting cuts

K starts 122112 and lists its run lengths. P sums through a cut, N_j=Pʲ(2), X=N_j and k=floor(log₃ X). Then X/N_{j−k} is the average length of the k-fold expansions of the first N_{j−k} sites.

**Claim.** For some δ>0, at every sufficiently large j, all but at most X^(1−δ) of the cuts 0≤x<X start a word of length

    n_j = floor(X^δ · X/N_{j−k})

with at least floor(X^δ) pairwise disjoint strictly later copies, also disjoint from the original. Under A, meaning some finite prefix of the parities of Pⁱ(3) from i=0 has no later match, all copies including the original may be required to end by X. Without A there is no bound here on the later starts. This requires no frequency hypothesis. The size of δ is not asserted uniform in a putative separation depth.

### Occupied words

The mass argument is [Theorem 1 on occupied expansion types](../../structure/dekking-chain/NOTE.md), in the simple case of a missed string at every offset on the tail. Here we use depth slightly **above** log₃ X, count last copies in each group, and convert the estimate to ordinary words at the original cuts.

Let A hold with separating depth h. A site immediately after cut s emits runs under iteration. Its depth-d image occupies cuts [Pᵈ(s),Pᵈ(s+1)], i.e. sites Pᵈ(s)+1 through Pᵈ(s+1). Its word is fixed by its original letter and the parities of Pⁱ(s), 0≤i<d. Each step expands the current word into alternating runs, the initial colour given by one plus the next bit. For s≥4, every consecutive block of h bits avoids the separated string, since the column tail starts at a cut Pⁱ(s)>3.

Sum the lengths of the depth-d images over distinct such letter and bit records. For any word w give it weight equal to its letter sum. The weights after the two possible readings add to three times its weight since the readings are complementary and each has length equal to that weight. Each weight is at least the old weight. Thus forbidding a specified continuation in h steps gives total outgoing weight at most (3^h−1) times the original. Starting with both letters and using disjoint blocks gives an upper bound on the length sum

    3·3^d (1−3^(−h))^floor(d/h) ≤ C θ^d,   θ=(3^h−1)^(1/h)<3.

Choose ε>0 sufficiently small that θ^(1+ε)<3 and 2^(1+ε)<3. Take d=floor((1+ε)k), hence d<j eventually by X≤2^(j+1). Tile the prefix through X by the images of sites through N_{j−d}. Counting even the first four source sites separately costs at most 4·2^d. Thus the length sum over distinct records is O(X^(1−η)) for some η>0.

For each record discard the last floor(X^δ) copies, or all if fewer. This loses O(X^(1−η+δ)) cuts. Also discard the final at most n_j starts of each tile. This costs at most

    n_j N_{j−d} ≤ X^(1+δ) N_{j−d}/N_{j−k} ≤ X^(1+δ)(5/4)^(−(d−k))

for all large j by P(x)≥x+floor(x/3) and j−d→∞. Take δ positive less than 0.1, η/3 and ε log₃(5/4)/3. Both costs together are at most X^(1−δ) eventually. Every remaining word fits within its tile and has the designated later copies at identical offsets.

### When A fails

Write λ=P−1 and ρ=P+1. Every band [λⁱ(3),ρⁱ(3)] has a strictly later copy with any prescribed number q of matching starting bits. Indeed take a later cut matching 3 through i+q bits. Expand the two empty cuts i times with one extra letter at each end. Equal parities fix the run colours and the two pads. The remaining bits agree at the centre and hence at corresponding cuts by the [crossing rule](../marked-endpoints/NOTE.md). Every later matching cut lies in some band since ρ(3)=λ³(3) and λ(x)>x for x≥3. Its ith padded image therefore also lies in a band. Move that containing band again. Iteration gives arbitrarily late copies. The right ends ρⁱ(3) reach at least λⁱ⁺²(3) for i≥1 by monotonicity, so from each sufficiently late x they cover at least x/4 further sites by using the last left endpoint ≤x. Also X/N_{j−k}≤2^k≤X^log₃2. Taking δ<0.1, this gives all required copies successively for all x≥X^(1−δ)−1. No restriction to the original prefix is made. □

### Converting the scale

Put ρ=log 3/log(3/2). Let X₁(n) be the least nonnegative cut starting an n-word with some later copy, and X₂(n) the least cut with an earlier copy of its n-word.

* If limsup N_j^(1/j) ≥ 3/2, then for some ε′>0 and arbitrarily large n, X₁(n) ≤ n^(ρ−ε′). Under A this also bounds X₂(n).
* If N_j^(1/j) has a limit ≥3/2, the same conclusions hold at **all sufficiently large n**. In particular this would follow from Keane. No such limit is assumed in the expansion-scale claim above.

Indeed put b_j=log N_j. If eventually n_j<X^(1/ρ+δ/2), then

    b_j−b_{j−k} ≤ (1/ρ−δ/2)b_j + O(1)
                ≤ (log(3/2)−(δ/2)log 3) k + O(1).

Iterating costs O(log j) steps since k is bounded below by a positive fraction of j, proving limsup b_j/j < log(3/2). Otherwise take n=n_j along the violating subsequence. The first part gives the required copies with first cut below X and under A with both cuts below X. Take any ε′ strictly between 0 and ρ−1/(1/ρ+δ/2).

For a limit log r≥log(3/2) of b_j/j we have b_j−b_{j−k}=k log r+o(j). Thus n_j≥X^(1/ρ+δ/2) eventually. For a target n choose the first j with N_j≥n^(1/(1/ρ+δ/2)), so the overshoot is at most a factor two. Shorten the repeated word and absorb the factor two in the strict exponent slack. Keane gives the limiting growth by P(x)/x→3/2 along the orbit.

These conclusions do not give a strict saving over ρ unconditionally or copies reaching from x to P(x). They use no estimate uniform in the letter frequencies of arbitrary factors.
