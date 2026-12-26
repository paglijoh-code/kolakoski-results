# Four missing sites and the return of the third prefix sum

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** A linear bound along a subsequence on the number of finitely occurring words forces every sufficiently late cut to have its third iterated prefix sum matched arbitrarily late at every finite history precision. Counting words that occur once gives matches at other cuts, possibly earlier. The proof describes gaps between maximal returning intervals and also gives a local test using disagreement outside a word.

**Status.** The count hypotheses remain open. The conclusions also hold under the corresponding row bounds below. They do not give a match at cut 3.

**Disclosure.** Developed with AI research tools directed by the author. The component proofs received independent review. This version incorporates the correction to the offset calculation for 1122.

## Two kinds of return

K starts 122112 and lists its run lengths. Cut x follows x letters, P(x) is their sum, λ=P−1, ρ=P+1 and C(x) lists the parities of x,P(x),… . Powers of maps denote iteration. An interval [a,b] of cuts represents sites a+1 through b. A copy at precision r matches this word and the first r bits of C(a). This includes the empty interval [a,a], called a bare cut.

Use one row of the table at a time. The witnesses may change with r. A supplied interval passes the indicated test at every finite precision.

| Count of distinct length-n words in K | Supply at each precision |
|---|---|
| F(n), occurring positively but finitely often | Arbitrarily late copies (strong supply) |
| U(n), occurring exactly once | A copy at another cut, on either side |

Write N_i=Pⁱ(2). A row consists of sites N_i+1 through N_{i+1}. The **row bound** means that in each row at most B pairwise site-disjoint nonempty intervals can fail supply, for one fixed B. A bad site is a one-letter failure.

**Theorem.** Suppose the chosen count divided by n has finite lower limit, or simply assume the corresponding row bound.

1. For every sufficiently late x the bare cut P³(x) has supply. Consequently for each x ≥ 2 all sufficiently high Pⁱ(x) have supply. Every iterated pad of a supplied cut has joint supply.
2. If distinct cuts b,c ≥ 3 have identical full histories but different next letters, at least one choice d in {b,c} has supply of the site after ρⁱ(d) for every sufficiently large i. At each precision its witnesses can be taken away from both placements at that age. For different preceding letters the same conclusion holds for the site immediately before the cut λⁱ(d), namely site λⁱ(d).
3. In the strong version, fix an integer L ≥ 1. For every sufficiently late [a,b] of width at most L, suppose at each precision there is a copy differing somewhere in the L sites immediately before or after the word. Require the compared sites to exist. Then [a,b] has strong supply. In particular one exact match with a different neighbour suffices. The arbitrarily late copies need not preserve the disagreement.

## Transport

Crossing a common letter e flips the first bit i of a history and crosses 1+i exactly e times on its tail, by the run rule. This gives a permutation at each precision by induction. Supply passes to subintervals. Padding [a,b] with a ≥ 1 gives [λ(a),ρ(b)], the last site of run a, the complete intervening runs and the first site of run b+1. A matched parent bit determines the colours. Conversely, the two outer changes in the pad recover the parent runs and their starting parity. For an empty parent just one change serves both ends. Crossing the first pad letter places the remaining bits at the boundary. Thus precision r on the pad corresponds to r+1 on the parent at positive parent cuts. Starts map by λ, preserving order. An extra site next to a pad equals its adjacent pad letter exactly when the corresponding parent neighbour is 2. This also transports tests of either exterior site. See [the detailed decoding and early exclusions](../isolated-pair/NOTE.md#excluding-the-beginning).

## From counts to a row bound

Choose a constant C so that the chosen count is at most Cn along an unbounded sequence. Fix a sufficiently late row s and any finite disjoint family of failures in it.

For each failure [x,z] in the strong version, at some precision only finitely many placements remain. Increase precision to leave just exact matches, including x. Use the last of them, with start y. At all sufficiently great depths the padded word at y has no later copy by decoding. Its length equals that at x by exact agreement. In the other-cut version take y=x. At great depths its padded word has no other copy. These thresholds need only hold for our fixed finite family.

Take an integer M>2C+2. For n on the subsequence let J be least with N_J≥12n and put T=J+4(M−1). For each placement y test the ages

    J + 4i − s,   0 ≤ i < M.

Take n sufficiently large for all the thresholds. Each padded start is at least N_{J−1}≥6n. Indeed y≥x≥N_{s−1}+3, and three sites of separation persist under λ on the larger cut and P on the smaller since every triple sums to at least four. Successive tested starts differ by more than n since λ(w)−w≥⌊w/3⌋−1.

If the final length were below n/2, every tested image would fit in at least n/2 windows of length n by shifting the start back by 0 through ⌊n/2⌋. All these starts are distinct. Each occurrence is last in the strong version, unique in the other, by its enclosed image. Thus the windows count distinct words and exceed the assumed bound. Each original failure therefore has padded length at least n/2 at age T−s.

Back in the original row select the first failure and every seventh thereafter. Their three-site enlargements at both ends are disjoint. Under ordinary expansion by P these margins always contain the corresponding padded images, since each triple gains at least one letter. The enlarged intervals end by N_{s+2}, so their ordinary expansions at age T−s fit through

    N_{T+2} ≤ 24n · 2^(4M),

using N_J<24n. Each selected interval accounts for at least n/2 sites. This bounds the family size independently of s. Finitely many initial rows cost only a finite increase of B.

## Maximal intervals and signed gaps

Suppose cut 3 has a strictly later match at every precision. It has strong supply. Indeed, if strength failed, a finite set of matches at one precision would leave a strictly later exact match at all higher precisions. The successive positive pads of 3 cover all cuts from 4 onwards, starting with [4,6] and [5,10]. Their overlaps grow by at least two per step. An exact match in a band of age k>0 places every age-j band exactly inside the age-(j+k) band by padding. Iterating gives exact matches escaping to infinity. Thus the pads are strong, and every sufficiently late interval of any fixed bounded width is strong. All conclusions follow in this case, including the assertions about exterior sites since both endpoint orbits escape.

Henceforth assume **A**, meaning that cut 3 lacks a later match at some finite precision. For any fixed start ≥4, sufficient precision excludes witnesses at 0 through 3 by the early exclusions above. Cut 3 itself has no other-cut supply, since its prefix 1110 separates it from all earlier cuts. Thus restricting to positive parent cuts in the pad rule costs nothing here.

List all inclusion-maximal supplied intervals [a_i,b_i] starting at cuts ≥4 in order of starts. We will also use the same construction for the requirement of at least m distinct placements at each precision, including the original, for fixed m≥2 when the strong row bound is available. This requirement inherits that row bound since strong supply implies it.

At any fixed start supplied lengths are bounded. Otherwise every prefix there would have a later ordinary copy. Indeed, if only earlier witnesses were available at unbounded lengths, one earlier witness would give a periodic suffix and hence later copies as well. A long enough prefix would then copy a deep pad of 3 later, contradicting A by decoding. Thus every supplied interval has a maximal cover, as there are only finitely many possible earlier starts. Both endpoint lists increase strictly. Call entries of length zero or one roots. Write g_i=a_{i+1}−b_i for the signed gap between neighbours.

The pad of a maximal entry is maximal. Any extension by one site would give the corresponding parent extension by the exterior test. A parent extension to cut 3 is excluded by A.

Conversely, any maximal interval of length ≥2 starts and ends with a change. If it starts with a double, every copy forces the opposite preceding letter, giving supply to one more site by moving the mark backwards. At cut 4 the actual opening pair is already a change. A terminal double likewise forces the following letter. Thus the word is a padded image of a unique shorter interval, possibly empty. The recovered starting cut is ≥3 since λ(3)=4 and cannot equal 3 by A. The parent has supply and is maximal, since a larger one would give a larger image. The map on indices is strictly increasing and its omitted indices are exactly the roots.

### Seven intervals per cut

For i<j trace the entire consecutive block from i through j back simultaneously until at least one member is a root. As long as all have parents these are consecutive, since an intervening interval would insert another image between consecutive entries. Strict length descent guarantees termination. At that earlier stage keep the original block labels and let k mark a root. Then

    a_j−b_i = (a_j−a_k)+(b_k−b_i)−(b_k−a_k) ≥ j−i−1.

If j−i≥7 the separation is ≥6. On padding, a separation g≥6 becomes at least g+⌊g/3⌋−2≥6 by absence of 111. Therefore the original intervals cannot meet. This proves the overlap bound.

### Failures and adjacent pairs

A minimal failure here has length at least two and fails supply while both one-sided deletions have supply. Call those of length two or three short defects.

For g_i≤0 the word on sites a_{i+1} through b_i+1 has length 2−g_i. Its prefix and suffix have supply from the two displayed intervals. A jointly supplied word would be covered by a maximal interval starting before a_{i+1} and ending beyond b_i, impossible. Conversely for a minimal failure on sites x through z a maximal cover of the prefix must end exactly at z−1 and a maximal cover of the suffix must start exactly at x. These two covers are consecutive, since any intervening entry would cover the failure. This gives the bijection.

If g_i≤0 the signed gap between the padded images is

    λ(a_{i+1})−ρ(b_i) = P(a_{i+1})−P(b_i)−2 ≤ g_i−2.

Any intervening entry would have length ≥4, so would have a parent between the original entries. Thus the images are consecutive. The new minimal failure is the padded middle [a_{i+1},b_i] with both exterior sites. Conversely if g_i≤−2 both intervals have length ≥2 and so have consecutive parents. Their gap is nonpositive by the displayed identity and strict increase of P. Going back therefore gives a unique pair at gap 0 or −1.

### Finitely many roots under the count hypothesis

In each site row (N_j,N_{j+1}] at most B pairwise disjoint nonempty intervals can lack supply, with B independent of j. Growing row lengths therefore give supplied sites, and iteration gives infinitely many maximal entries. For starts in [N_j,N_{j+1}) at most seven entries extend beyond N_{j+1}. The remaining m entries fit inside the row. Taking their local indices p=1,9,17,…≤m−1, the hull of entries p and p+1 is nonempty and lacks supply by maximality. The hulls are disjoint by the separation of entries seven indices apart. Thus m≤8B+1, with at most 8B+8 starts in total.

Take any finite set of roots. Advance each by padding until all starts lie in a single sufficiently late layer [λᵏ(5),λᵏ⁺¹(5)). This works since λ(4)=5 and λ is increasing and exceeds the identity thereafter. The images are distinct by unique descent. A layer meets boundedly many rows by λ(x)≤2x and P(x)≥x+⌊x/3⌋. Hence the size of any finite set of roots is bounded. Their number R is positive by descent. The increasing map on indices, omitting just R entries, is eventually i↦i+R.

### Remaining positive gaps

Each late pair now maps to a consecutive pair. If a chain ever has nonpositive gap it continues as above and traces back to exactly one short defect. Distinct short defects cannot merge by uniqueness and the strict decrease after either short value. Otherwise its intervening sites are all bad by maximality and consecutiveness. Late positive gaps are bounded by 2B, since each late row contains a supplied site.

For the gap classification use only the two supply tests of the theorem. The late adjacent pairs form finitely many chains by the eventual index shift. On a chain staying positive write (u,v] for the gap. Its successor is (ρ(u),λ(v)]. The parity itinerary of u under ρ determines C(u). Each step drops one bit and crosses the first colour of the next run, determined by that bit. Inverting this crossing recovers the column to any finite depth from the itinerary. An eventually periodic itinerary would give infinitely many identical columns in one phase. Take a subsequence with the same next letter. Its first site then has strong supply, impossible.

Expand the gap as alternating runs beginning in colour 1 for u even, 2 for u odd, then remove one site at each end. Thus width g with e twos becomes g+e−2. Width one cannot survive. Width two needs 22 and then produces unlike letters. Three cannot grow since 222 is forbidden. A persistent three needs two twos and the only cycles are 122 ↔ 221 in first colour 1 and 212 → 212 in first colour 2. Both violate nonperiodicity.

A persistent chain therefore cannot return to widths below four. A gap of length at least six cannot shrink, by absence of 111.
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

We are left with widths four and five. If the width stays five forever
after some step, every later word has exactly two twos. Its two
possible outputs are complementary of odd length, so at most one
initial colour preserves that count. The finite word evolution
and the sequence of colours must then be eventually periodic,
contrary to the itinerary argument. A transition from five to four requires one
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

## From gaps to the three conclusions

Write D=1221, X=2211 and Y=1122. Every sufficiently late bad site lies in a positive gap. Every sufficiently late bare cut without supply is strictly inside one. The intervals bordering these gaps have lengths tending to infinity, since there are only finitely many roots and each padding adds at least two sites.

### The three steps

If x=u+k, k=1,2,3, then P(x) has offset S(k)−1 from ρ(u), with S the prefix sum of the gap. The three offsets in order are

    D     0 2 4
    X     1 3 4
    Y     0 1 3

Offsets 0 and 4 are supplied endpoints and supply passes to P by padding. From X or Y any surviving interior offset is 1 or 3 in D, hence exits next step. From D the only survivor goes to X or Y. This proves 1 since P strictly advances every cut ≥2.

### Two disagreeing flanks

A site after r that has supply gives supply after ρ(r) by padding. If that site keeps failing along a ρ orbit, eventually r is always the left cut of a gap. Indeed its offset k in {0,1,2,3} updates to S(k), until it exits. The value 4 is followed by a supplied site, and larger values cannot arise from k≤3 except 5, which would follow an offset 3 with last gap letter 1. In that case the next maximal supplied interval has length at least two sufficiently late, so the site after offset 5 is also supplied. For k=1,2,3 the updates in D, X, Y are respectively (1,3,5), (2,4,5), (1,2,4). A positive offset cannot decrease. Offset 3 exits immediately. Offset 2 either exits, advances to 3, or stays at 2 in Y. In that last case the next word is D, so the offset then advances to 3. Indefinite survival at a positive offset requires staying at 1 forever. Only D and Y allow this and they must alternate, with first colour 2 throughout. That makes the gap's ρ parity itinerary eventually constant, impossible.

The two ρ orbits have equal marks at each age since their histories drop a bit and cross the same run colour. Their next letters stay different since each is the first run colour if the old letter is 2 and its opposite if 1. If both kept failing, their gaps would have the same first colour and different first letters. X and Y require different colours, so only X and D can occur together. This forces colour 1 forever, impossible. Thus at least one of the two sites eventually has supply, which persists under padding. Its other indicated placement has the wrong letter, giving the required distinct witness.

For the left side read the gap from the right using the last emitted run colour. Reversal swaps X,Y and fixes D. The last colour is opposite the first since the width is four. This gives the same table with λ instead of ρ. An eventually constant last colour would again contradict nonperiodicity.

### Local disagreement in the strong version

In the rest of the proof supply means strong supply unless a multiplicity is specified. For each fixed x≥3 both λⁱ(x) and ρⁱ(x) eventually have strong supply as bare cuts. Otherwise an orbit would remain strictly inside gaps at positive offsets, excluded by the same calculations from the corresponding end. Once supplied, a cut supplies both padded endpoints.

Every bare mark without strong supply has **boundedly many exact occurrences with one uniform bound M**. All its occurrences lack strong supply. Among late occurrences record the gap chain, four-letter word and interior offset. No record repeats for this mark. Otherwise crossing the common gap prefix backwards gives identical marks at two left gap endpoints on one chain. The next endpoints are their ρ images, with marks determined by the current marks. Thus the ρ parity sequence is eventually periodic, impossible. Include all early cuts in the bound.

For each m from 2 through M use the list with at least m placements proved above. It has finitely many roots. Every sufficiently late maximal m-interval is therefore a high pad of one of these roots. At each end inside it all cuts within 2L have strong supply once the age is large. Indeed the endpoint eventually becomes strong along its λ or ρ orbit. Padding that bare endpoint gives a growing strong interval reaching inward from the corresponding end. There are only finitely many lists.

### The witnesses

For a late nonstrong bare cut x take its exact multiplicity m. If m=1 there is no alternative at sufficient precision. Otherwise take a maximal m-interval containing x. The interval extends more than 2L on both sides of x. At some precision there are only finitely many matches to C(x), and increasing precision leaves exactly its m exact matches. The m placements of the larger interval must induce all m of them by crossing, so every one agrees throughout that neighbourhood.

Finally every sufficiently late nonstrong interval of length ≤L contains a nonstrong bare cut. If it meets a bad site, that site has an endpoint strictly inside the gap. Otherwise a minimal failure inside it would correspond to a nonpositive gap of the strong list, whose failure length tends to infinity by the signed gap formula. Transfer the tested precision to the nonstrong cut by crossing. Its 2L neighbourhood covers the proposed disagreement, a contradiction. □
