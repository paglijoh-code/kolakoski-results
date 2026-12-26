# Earlier witnesses and two short defects that meet

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** Under the cut 3 and count hypotheses of the one-defect classification, two intersecting defects leave 15 possible ordered pairs of roots and two abutting defects leave eight. In these cases and all eleven single chains, allowing earlier witnesses gives the same marked intervals as requiring arbitrarily late copies.

**Status.** Conditional classification. The existence of any listed pattern remains open.

**Disclosure.** Developed with AI research tools directed by the author. The component proofs received independent hand review.

## Two conventions for marked returns

K starts 122112 and lists its run lengths. P sums through a cut, λ=P−1 and ρ=P+1. A closed cut interval [a,b] stands for sites a+1 through b. It has forward supply if at each finite precision the word occurs at a later cut with matching parities of the iterates of P from a, beginning with iterate zero. Empty intervals are allowed. Use starts a≥4 for the list of maximal supplied intervals. A short defect is a word at given sites of length two or three starting at site ≥5, lacking supply but with each separate one-sided deletion supplied.

Write C(x) for this parity sequence. Compare forward supply with allowing any different nonnegative cut, earlier or later. A third test asks for arbitrarily late copies at every finite precision. Throughout, assume the empty cut 3 lacks forward supply and liminf F(n)/n is finite, with F(n) counting distinct length-n factors occurring a positive finite number of times.

**Result.** Suppose there is at most one short defect or there are exactly two whose sites intersect or abut. Then the three tests agree on every interval starting at cut ≥4. In the two-defect case the maximal intervals form two chains under padding [a,b] ↦ [λ(a),ρ(b)]. There are at most 15 ordered root pairs for intersecting defects and eight for abutting defects. Separated defects are outside this result.

Use the [one-defect classification](../one-defect/NOTE.md#eleven-necessary-alternatives) and its notation. Supply passes to subintervals by [transport of marks](../signed-gaps/NOTE.md#transport). Every supplied interval lies inside a maximal one by the [later-copy argument](../row-counts/NOTE.md#how-far-a-later-copy-extends).

## The first three chains

When cut 5 has supply use m, V_i and W_j from [the cut 5 proof](../one-defect/NOTE.md#when-the-empty-cut-5-has-supply). Fix any precision q. A copy of [5,m] matching q bits at y>5 lies in some V_j. Indeed the intervals [λʲ(5),ρʲ(5)] for j≥1 cover every cut from 6 onward because ρ(5)=λ²(5) and ρ≥λ. Strict increase gives ρʲ(m)≥ρʲ(5)+m−5.

Translate all of V_j with q bits preserved. The column walk gives the copied mark at the new offset, so this strictly increases y and retains precision q. Iterate. Expanding i times with q+i bits yields arbitrarily late copies of V_i with q bits, and the same holds inside. For [4,4] or [4,5] when supplied, the one-step pad is V₀ in its respective case. Read arbitrarily late marked copies of V₀ back one level by the pad rule. The recovered cuts also escape since λ is increasing. Thus every supplied interval starting at ≥4 has arbitrarily late marked copies.

## The other eight chains

Write J=[a,a+d] for any of the eight remaining seeds.

    (6,0) (7,0) (7,1) (8,0) (8,1) (9,0) (10,1) (11,1)

**Finite claim.** If y>a and C(y) agrees with C(a) through five bits, then [y,y+d] is contained in one of J_i=[l_i,r_i]=[λⁱ(a),ρⁱ(a+d)]. No letter equality is needed for this implication. Here C gives parities starting with the cut itself, P is the prefix sum, λ=P−1, ρ=P+1.

## Completeness of the check

The starts covered by J_i are precisely [l_i,r_i−d]. Each is a nonempty integer interval, since the pad operation increases width. Both endpoints are strictly increasing and unbounded. The only possible uncovered starts y>a are

    r_i−d+1 ≤ y ≤ l_{i+1}−1.

At g_i=l_{i+1}−r_i≤−d stop, since there is no uncovered start there, and g_{i+1}=P(l_{i+1})−P(r_i)−2≤g_i−2 for g_i≤0. The test deliberately includes possible empty ranges before stopping.

Run [check.sh](check.sh) to compare the [program](code/exceptional.py) with its [output](expected/exceptional.jsonl). In each line the bands are triples (l_i,r_i,g_i) through the stopping condition, and the cuts are quadruples (y,h,Pʰ(a),Pʰ(y)) at the first differing parity. The total is 54 pairs, including repeated later cuts for different seeds. Every h is at most 4. The largest y is 441 and the largest separating iterate is 2228. K is generated on one-based sites from 122 by appending run j of length K_j and alternating colour starting at j=3. An unresolved comparison past the prefix bound raises an error, never an exclusion.

Suppose J has forward supply. Each J_i does too by pad decoding. At precision q take a later copy of J with at least max(q,5) bits. The finite claim places this occurrence in some J_i. Translate that J_i at the same finite precision. The column walk preserves the precision at the transported offset. This is a strictly later copy of J, so repeat to get arbitrarily late copies at each precision. Padding and taking subintervals gives the same conclusion for every interval inside any J_i. Nothing here gives an upper bound on the return distance or excludes exact matches.

## Earlier exact matches

For any of the eleven single chains, all supplied intervals now have arbitrarily late witnesses. The following argument applies whenever this property holds.

If a test at x≥4 has other-cut supply but lacks forward supply, then beyond some precision all witnesses are earlier. Finitely many earlier cuts give one y<x with the same word and identical infinite column. If y≥4 its interval has forward supply from x. By the preceding argument it has witnesses beyond x at every precision. They work at x, a contradiction.

Cut 3 is excluded by assumption. At y=2 equality would give an exact return to cut P(2)=3 at P(x). At y=0 or 1 we have P(y)=y. A later exact match x then gives later copies of K(y,ρⁱ(y)] for every i by expanding with **only the right pad**, starting with the empty interval. Equal starting parities at every step fix the run colours, including the first added site. The translated starts Pⁱ(x) are strictly later. The right endpoints grow without bound and these words eventually contain a W_j with no later copy by failure of supply at 3 and pad decoding. This is impossible. No left pad at cut zero is needed.

## Two defects that intersect or abut

Assume bare cut 3 lacks supply, liminf F(n)/n is finite for F counting n-words occurring a positive finite number of times, and there are exactly two short defects. Assume their site intervals **intersect or are adjacent**, with no site between them.

**Conclusion.** There are exactly two roots. Deleting one complete lineage specified below leaves the iterates of a single root in

    [6,6]  [7,7]  [7,8]  [8,8]  [8,9]  [9,9]  [10,11]  [11,12].

The reduced list is a formal input to the [necessary list test](../one-defect/NOTE.md#necessary-list-test). A contact in it need not be a defect of the original sequence.

## Adjacency

Cut 5 lacks supply by the cut 5 proof, since otherwise there would be exactly one defect. Cut 4 would pad to cover cut 5. Use the [ordered interval and gap argument](../one-defect/NOTE.md#inputs-and-the-forest) for ordered entries [a_i,b_i] with strictly increasing endpoints. Padding sends [a,b] to [λ(a),ρ(b)] and misses exactly the roots of width 0 or 1. There are finitely many roots R and the map on indices is eventually i↦i+R. Each tail edge modulo R is eventually positive or a contact. Contact classes correspond bijectively to short defects. Every positive spacing evolving forever as a single positive spacing stays bounded, using the count hypothesis.

A spacing a_{i+1}−b_i equal to 0 or −1 gives a defect on sites a_{i+1} through b_i+1. Write i<j for the two such edges. Then

    a_{j+1} ≤ b_i+2,    a_{i+1} ≥ b_i−1,    b_j ≤ b_i+3.

If j≥i+2, the spacing a_{i+2}−b_{i+1} lies between −2 and 0 by strict order. Only −2 avoids a third defect. Then a_{i+2}=b_i and b_{i+1}=b_i+2. Both entries i+1 and i+2 have width three by strict order and the bounds above. Each starts and ends with a change by padding. Together they give four alternating sites starting at b_i. The first defect is a triple starting at b_i−1. A defective triple must alternate since a double in either deletion forces the missing letter in all copies. This gives five alternating sites, impossible because the three interior runs would have lengths 111. Thus j=i+1.

## Deletion

Erase the entire lineage of entry i+1, its root and all iterates. Each tail residue is occupied by one lineage since the R disjoint lineages eventually step by R. Our two contacts stay consecutive under padding forever, so mark the distinct contact classes on both sides of the erased residue. In particular R≥2. Its neighbours survive, possibly from the same lineage for R=2.

In the reduced tail the two incident edges become one. Its spacing is eventually nonpositive. Indeed a_{i+2}−b_i≤2. Under padding this outer spacing when positive evolves by summing its intervening letters and subtracting two. Width one reaches contact immediately. Only 22 keeps width two and its trimmed expansion has unlike letters. Nonpositive spacing stays nonpositive. All other tail edges are unchanged, so there is exactly one contact class.

## Why the previous test applies

Compare the [spacing bounds](../one-defect/NOTE.md#widths). Padding preserves the reduced list, increases indices and misses precisely the surviving roots. The first entry is a root starting at ≥6. The spacings to its image and their recursive child lists partition the edges as before. Between images of reduced neighbours any inserted entries must be roots. A root cannot overlap another entry in positive length by endpoint order. Thus contacts stay consecutive, and first contacts have spacing 0 or −1 by the positive spacing formula or the presence of a root. Contact images have spacing ≤−2. Tracing contacts back gives one first contact since there is one tail class and padding is injective.

Every reduced quiet spacing (positive with one positive child forever) is an actual quiet spacing. If at any stage it skipped a deleted entry, its successive images would still straddle images of that entry, hence would eventually be the new tail edge, which contacts. Thus no step skips anything. Boundedness, nonperiodicity from actual bad sites and restrictions on adjacent quiet spacings apply literally, including uniqueness of each terminal orientation. Adjacent quiet pairs use surviving roots and are simultaneous actual pairs. The singleton root test still holds because every surviving root was originally maximal. Therefore the event counts, width and first-start bounds and all necessary tests of the one-defect calculation apply unchanged. That calculation leaves the eight initial roots displayed above with no further insertion. The reduced list has one lineage, hence R=2. □

## Restoring the second root

**Necessary list.** Denote an empty root [x,x] by x and a singleton [x,x+1] by x+. Column one is the retained root after deletion. Each entry in the other columns gives one option for the erased root. A dash denotes no option.

|Retained|Share at least one site|Abut with no shared site|
|---|---|---|
|6|10+, 7|–|
|7|18+, 12|8|
|7+|8+, 6|–|
|8|22|–|
|8+|15+, 10|7|
|9|662+, 441|295, 294+|
|10+|28+, 19|12, 12+|
|11+|47+, 32|21, 21+|

In every case **all forward supplied intervals with starts ≥4 have arbitrarily late witnesses at every precision**. Allowing earlier witnesses as well gives exactly the same supply relation there. The list is an upper bound, not a construction of consistent patterns.

## Where the second root enters

Let the retained chain be U_i=[l_i,r_i] generated by padding U_0. Put b=r_i and c=l_{i+1}. At the two contacts we have U_i, J, U_{i+1} consecutive by the deletion argument. Write g=c−b. The middle entry J has form [b−d,c+e] with d,e in {0,1} and positive width g+d+e. Strict order gives g+d>0 and g+e>0, so g≥0. The outer defect endpoints facing one another are b+1 and c. Thus g≤1 for intersection and g=2 for abutment.

If J is a root, width one forces g=1,d=e=0. This gives b+ at each width-one spacing. Otherwise J is a padded interval.

For i≥1 the parent of J lies strictly between U_{i−1} and U_i by strict order under padding.

Let B=r_{i−1}, C=l_i. The word K(B,C] has sum g+2. Split it about the parent of J. The spacings on the two sides have sums 2−d and 2−e by the padding formula. In particular they are positive. The whole length C−B is at most three since the sum is ≤4 and 111 is forbidden. Thus the parent has width zero or one, proving it is the root.

The available splits are now just the following, with x=B. They include the unequal-neighbour test for maximal singletons, since a high precision copy must change both exterior letters.

|Word before trimming|g after trimming|Parent options|
|---|---|---|
|2|0|none|
|11|0|empty x+1|
|12 or 21|1|empty x+1|
|22|2|empty x+1|
|112|2|empty x+2 or singleton starting at x+1|
|211|2|empty x+1 or singleton starting at x+1|
|121|2|none|

For example at 121 an empty split would leave sum three on one side. A singleton would have equal neighbours. This would give a triple either in the original occurrence or in the required changed copy.

## Trace arithmetic

Here are all the preceding positive strips with sum at most four through first contact, ordered by increasing age, with their starting cuts after a slash. The program output lists [l_i,r_i,g_i]. Consecutive spacings satisfy sum=g_{i+1}+2 while g_i>0. Only steps leading to g=0,1,2 can give insertions. After a contact the next spacing is ≤−2.

    6    12/6, 2/10
    7    22/7, 21/11, 2/18
    7+   2/8
    8    121/13, 11/21
    8+   12/9, 1/15
    9    112/293, 12/440, 2/662
    10+  211/11, 21/18, 1/28
    11+  211/20, 12/31, 1/47

The final 1 in some rows leads to g=−1 and is included only to show termination. For small indices K through site 33 is 1221121221 2211211221 2112122112 112 by emitting runs 1 through 22. Single-letter strips are fixed by the next gap. For row 9, P(293)=439 by r_{i+1}=440, and P(295)=441 by the recorded comparison at 295. The sum to 296 is four, giving 112. Its expansion starting in colour 2 is 2122, which trims to 12.

When i=0 and J is padded, strict order requires a singleton U_0, since the start of J is ≤b. Only 7+ and 8+ have initial g≤2 among singletons. In each J starts at b. For 7+ it must be [8,10], obtained from empty cut 6. For 8+ the start 9 requires parent start 7, giving [9,11] for an empty parent. A nonempty parent adds at least two sites since K₈=2, impossible. This accounts for the two earlier roots in the list. Together with the singleton rule and splits this gives the table.

## Strength of the witnesses

The retained root has arbitrarily late witnesses by the eight-seed check above. For the erased root [t,t+h], h=0 or 1, consider any matching occurrence at y>t with at least one matching bit. Then y≥t+2. From cut c onward the entire ray of sites is covered by supplied intervals U_{i+1}, its iterates and the iterates of J. Indeed the two contacts persist at every step and the image of U_i is U_{i+1}. Thus every interval of width zero or one starting at y≥c has supply. If J itself is a singleton root then t=b, c=b+1, which suffices.

If J is padded with i≥1 then l_i=C≤t+2 by the split table. The whole interval U_i is supplied. Between its end b and c, both b and c belong to supplied intervals, and any intervening sites are covered by J since it reaches from at most b through at least c. Thus all cuts and sites from l_i onward have supply. For i=0 the earlier erased roots have t=l_0−1 so the same covering works. Consequently the occurrence at y always has supply. Moving it repeatedly at the prescribed precision gives arbitrarily late witnesses. Padding and restriction give the same for all supplied intervals.

As in the earlier exact match argument, a witness available only earlier at all sufficiently high precisions would give an earlier exact copy by finiteness. Cuts 0 through 3 are excluded by failure at cut 3 as proved there. At any earlier cut ≥4 its interval would have forward supply, and thus arbitrarily late copies matching the later occurrence to any prescribed precision. □
