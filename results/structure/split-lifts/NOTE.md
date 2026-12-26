# Return gaps, derivative lifts and the density of splits

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** Under omission, derivative cycles restrict band returns. With growing overlaps, positive upper Banach density of splits forces distinct lifts on one orbit with positive lower density. Eventual uniqueness on every orbit gives a uniform split density bound strictly below half even for changing cuts.

**Status.** Conditional results. The exact-placement and parity arguments have additional band hypotheses. Only the sharper optional distance exponent uses the computer-assisted density bound.

**Disclosure.** These results were discovered with AI research tools, directed by the author. The component proofs received independent AI review. The public text consolidates those arguments and their cited inputs.

---

## Conventions and inputs

Omission means that K misses a smooth word, in the sense of [Omission markers (OM), §§0–4](../omission-markers/NOTE.md). We use [Finitely many subsystems (FS), Lemma 1.1 and §2.2](../finitely-many-subsystems/NOTE.md) for minimal systems and their lifts. A lift of Y is a minimal system whose run-length derivative is Y. Transitivity means that any two words of the hull occur in a single word of the hull.

A naked expansion replaces each letter by a run of that length, alternating colours beginning with 1 plus the left cut parity. Padding adds one opposite neighbour at each end. A matched bit allows one common padding, spending that bit. Decoding recovers it. Walking through a common word preserves the length of agreement of the parity columns in either direction, by the [crossing rule](../../returns/marked-endpoints/NOTE.md#an-interior-test). In particular a split gives an odd displacement after exactly that many pads. Each section states its own assumptions.

## A forbidden interval for every pair of returns of a fixed band

K=122112… lists its run lengths. Write P for prefix sum, λ=P−1, ρ=P+1 and c(x) for the successive parities of Pⁱ(x) starting at i=0. For a fixed seed [a,b] of cuts, b≥a≥3, use bands

    U_j=[A_j,B_j]=[λʲ(a),ρʲ(b)].

Use U_j also for the word on sites A_j+1,…,B_j. Suppose B_j−A_{j+1} tends to infinity. A finite split at t is a later copy of the seed word with exactly t initial bits of c(a) matched. Assume **unbounded finite splits**. We impose no maximality condition on these bands.

Use the recurrent hull X_K, the two-sided sequences whose words occur arbitrarily late in K. D reads run lengths at a run start and C exchanges the letters. Assume K omits a smooth word and there is a cycle of distinct minimal subsystems Y_i in X_K indexed modulo p with DY_{i+1}=Y_i, each CY_i either equal to Y_i or absent as a subsystem of X_K. No finiteness hypothesis about the other systems.

**Conclusion.** There is a divisor g of p, g≥3, with the following properties for every fixed sufficiently deep m.

* Every sufficiently late occurrence of U_m fits in exactly one band U_j and j≡m modulo g. Every pair of its sufficiently late starting cuts x<y satisfies either y<P(x) or y>P^{g−1}(x). Infinitely many consecutive pairs satisfy the second inequality.
* No recurrent word contains two of U_m,…,U_{m+g−1} at distinct indicated ages. In particular X_K cannot be transitive.
* The split heights themselves eventually occupy at most floor((g−1)/2) residues modulo g. With several eligible cycles the first two conclusions hold for the least common multiple of any finite list of their g's.

These conclusions exclude even one such cycle if there is transitivity, or if arbitrarily deep fixed bands have arbitrarily late pairs with P(x)≤y≤P²(x). They give no occurrence of such a pair.

### Proof

Let F be the set of **source** phases i for which CY_{i+1}=Y_{i+1}. We use two facts.

1. |F|<p/2. The no consecutive free steps proof in FS §2.2 uses omission on the two systems. Two consecutive locked steps follow on any cycle of length >1 from the proof of OM Lemma 4.4(b). Otherwise two adjacent phases starting with a common letter admit a common expansion at every step, since one has both colours. Their common word grows without bound after starting with 2, impossible for finitely many disjoint pairs. A free one-cycle gives all smooth words by the proof of OM 4.4(a). This use of the proofs does not invoke a global finite-family hypothesis.
2. For sufficiently long words of Y_i at sufficiently late cuts, the actual naked expansion is in Y_{i+1}. At a locked step the word determines the parity of its cut there. Indeed the wrong colour gives a word of CY_{i+1}, containing a fixed forbidden factor of X_K by minimality and length. It cannot occur that late. Use common thresholds L and s for the cycle, as in [the row-phase theorem](../strip-phases/NOTE.md).

Let E contain exactly the residues i−j for length-L occurrences of Y_i in U_j with A_j≥s. This set is nonempty by growing overlaps. Let T be the residues modulo p of arbitrarily large split heights. Then

    E+T ⊆ F.

Indeed given such a patch, at any split t≥j its (t−j)-fold actual expansion is inside U_t in phase i+t−j. That band has an odd translated copy by padding the split occurrence t times, so this phase is free. At every matched step the pad sites on both sides have forced colours. The translation at depth t is measured at the aligned central cuts Pᵗ(a) and Pᵗ(y) for seed copy y. Each U_m is recurrent since unbounded finite splits require unbounded witnessing cuts.

Write S_q for all ages k where U_k contains the seed with at least q matching bits, including age zero. Take the stable residues H of these decreasing sets modulo p. Then E−H⊆E. Indeed move any fixed patch in U_j to U_{j+k} using a seed placement of precision at least j and residue in H. Its word and phase persist. Hence E is invariant under the subgroup generated by H. Write it as gℤ/pℤ for g dividing p, allowing g=p. Since E and T are nonempty, F contains a full coset. Thus g≥3. Fixing e in E, the distinct classes of T modulo g contribute disjoint cosets via e+T+gℤ/pℤ. This proves the split bound.

Take m beyond stabilization. Any occurrence of U_m within U_j, j≥m, gives j−m in S_m. Indeed the two terminal changes of a padded interval identify the parent run boundaries. The first colour determines the parent parity and each decoding recovers one additional bit by transport across the common word. The decoded occurrence remains in the parent band by monotonicity of both pad endpoints. For an empty parent the two terminal changes coincide. Thus j≡m mod g. Every late occurrence fits some band by growing overlaps. A second containing band would give consecutive ages since the endpoints increase. A common recurrent superword of two indicated bands would fit late in a single band, likewise impossible.

Put d=|U_m|. For a late occurrence at x in U_j we have

    B_{j−1}−d < x < A_{j+1}.

The two neighbouring bands cannot contain it. These intervals are ordered and disjoint for late j. Thus two starts x<y in one such interval satisfy y<P(x), since x>A_j. In different intervals the next index is at least j+g and y>B_{j+g−1}−d. This exceeds P^{g−1}(x) eventually, since B_{j+g−1}−A_{j+g} tends to infinity and P^{g−1}(A_{j+1}) differs from A_{j+g} by at most 2^{g−1}−1. Infinitely many changes follow from recurrence. The same reasoning uses any finite collection of congruences simultaneously.

## A test on any infinite sequence of minimal lifts

Use K, X_K, D, C and the bands U_j above. Assume K omits a smooth word, B_j−A_{j+1} tends to infinity and finite seed split heights are unbounded. **Drop the cycle hypothesis.** Take any sequence of minimal subsystems Y_h of X_K, h≥0, with DY_{h+1}=Y_h. Call a target index h free if CY_h=Y_h, locked otherwise. Put r_h=0 at free indices and at locked indices take the supremum length of a word of Y_h whose exchange occurs arbitrarily late in K (allow zero and infinity).

Use the actual minimum length of an expanded triple on the tail,

    m_i = liminf as x→∞ of Pⁱ(x+3)−Pⁱ(x).

**Test.** Suppose r_i=O(m_i) on even one such path. For all sufficiently large h, and for each such h all sufficiently large fixed lengths L, the following hold.

1. No recurrent word contains both a length-L word of Y_h and one of Y_{h+1}. In particular X_K is not transitive.
2. All sufficiently late occurrences of length-L words of Y_h fit in unique bands. Their occupied ages contain no consecutive integers. For any two such starts x<y, even for different words, with x in band j,

       |y−P(x)| ≥ c m_j

   for a positive constant c independent of the starts. In particular the forbidden distance is at least c′ x^α with α=log(4/3)/log(5/3), or α=log(1.49995)/log(1.50005) using the computer-assisted bound below.

Thus under transitivity every such path has limsup r_i/m_i infinite. Transitivity can be replaced for a given path by the failure of either exclusion at arbitrarily high h and arbitrarily large fixed L there. No path, split, or transitivity premise is asserted true of K.

### Actual triples

For fixed i the integer liminf is attained arbitrarily late. Thus m_{i+k}≤2^k m_i. Also m_i≥2+(4/3)^i since a factor of length d contains at least floor(d/3) twos. A triple inside any fixed band has its actual i-fold expansion of length at least m_i. Indeed move the whole band of age j arbitrarily late using seed splits above j+i. The translated copy retains at least i bits at each corresponding cut, by transport over identical letters. These bits determine its entire expansion for i steps. This is why a minimum on the tail works here.

Choose h so r_k≤M m_k for k≥h. Choose L with floor(L/3)>M·2^{h+1}. For s=h or h+1 take an actual length-L patch of Y_s in U_j. Its i-fold actual expansion is in U_{j+i} and for i>0 has length at least

    floor(L/3) m_i > r_{s+i}.

It belongs to Y_{s+i} in the sense of factors. Induct from i=0. One choice of colour is legal since DY_{s+i}=Y_{s+i−1}. If the actual choice is illegal, the legal word has an exchange recurring in K, because the actual patch is in a recurrent band. At a free step both choices are legal, and at a locked step the displayed inequality precludes this exchange.

For every sufficiently high split t≥j the target s+t−j+1 must be free. Indeed the patch at age t acquires an odd translated copy in the copy of U_t given by the split, so its next expansion also occurs exchanged. That exchanged expansion recurs. To see this, the split witness cut tends to infinity as t increases (each cut realizes at most one finite height), so its fixed seed copy fits some band U_b. Padding from this inclusion places the odd copy in U_{b+t}, and the exchanged naked patch in U_{b+t+1}. This uses no general rule that the actual expansion of a recurrent word recurs.

Adjacent positive target indices cannot both be free by the no-adjacent-free proof in FS §2.2, which uses only the two systems, their derivatives and omission. Consequently patches from h and h+1 cannot share a band, and patches of h cannot occupy consecutive bands. Any recurrent superword would fit a band, and every sufficiently late occurrence fits at least one, proving the qualitative assertions.

### Distances

Write G_j=B_{j−1}−A_j. For some fixed q, G_q≥3. For j≥q the gap contains the naked (j−q)-fold expansion of a triple in the overlap at q. Thus G_j≥m_{j−q}≥2^{−q}m_j. A start x in U_j lies strictly between B_{j−1}−L and A_{j+1}. For two starts in this band, P(x)−y≥G_j−L since P grows at least by one and P(A_j)=A_{j+1}+1. For different late bands the second age is at least j+2. Then y>B_{j+1}−L while P(x)≤A_{j+2}, giving y−P(x)>G_{j+2}−L. Use m_{j+2}≥m_j.

Finally x<A_{j+1}=O((5/3)^j) by no 222. Alternatively, [Theorem C of the density bound](../../density/density-bound/NOTE.md) bounds every expansion of length d between 1.49995d−1385 and 1.50005d+1385. The latter gives x=O(1.50005^j). The former gives m_j≥c″·1.49995^j by first using the elementary bound to pass 1385/0.49995 and then iterating after subtracting that fixed point.

## Exact placements and periodic split heights

For this lemma, the half-activity result and the final parity test, assume omission and the following setting. At some precision cut 3 has no later match. The seed [a,a+e], a≥4 and e in {0,1}, has arbitrarily late copies at every finite precision. A supplied interval has a later copy at every finite precision. The bands U_j are the maximal supplied intervals starting at cuts ≥4, every supplied interval there lies in one, both endpoints increase strictly, and consecutive overlaps tend to infinity. Write S_p for the ages whose bands contain a seed copy matching at least p bits. An exact placement matches the entire column. We do not assume unbounded finite splits here.

Assume one positive age k contains an exact seed placement. The
sets S_p modulo k decrease and stabilize. Let d be the gcd of k
and the stable residues. Use L_r for the words inside bands with
ages congruent to r modulo d. Indices of these languages are cyclic.

**There is a set B modulo d with the following properties.**

* The seed split heights are exactly the nonnegative integers with
  residues in B, apart from possibly finitely many **extra** heights.
* r lies in B exactly when L_{r+1} is closed under exchange of 1
  and 2.
* For every occurrence of any subinterval in U_j, including empty
  cuts, and every t≥0 with j+t in B modulo d, there are arbitrarily
  late copies splitting at t. No early exceptions are needed here.
  In particular if d=2 and B is nonempty then each occurrence inside
  U_j ∩ U_{j+1} has **every** finite split height.
* If K omits a smooth word, B has no two cyclically consecutive
  residues, including a self-adjacency when d=1. Thus unbounded
  finite seed disagreements alongside an exact placement require
  d≥2 under omission.

The hypotheses do not assert that B is nonempty.

### Availability within a class

The stable residues form an additive subgroup. To add two, at any
large precision p first take an inner placement in U_i at precision
p. Use the other residue at precision p+i to translate U_i,
retaining p bits. This gives the sum in S_p modulo k. Use finiteness
and 0 to conclude the subgroup assertion. Thus all multiples of d
modulo k occur at every precision. At all sufficiently large
precisions every member of S_p is divisible by d.

A fixed marked occurrence in U_j therefore transfers, retaining
any specified finite precision, to **every sufficiently large**
U_m with m congruent to j modulo d. Choose one shift in each
necessary residue modulo k at precision above j plus the requested
precision, then add the exact shift k repeatedly. Finite lists in
one class can be placed together, without requiring the same shift.

### Exchange and decoding

Call the residues in B active. Define B by the residues of seed splits occurring at unbounded
heights. For r in B choose arbitrarily large such t. A witness
lies in a band U_i since the uncovered possible seed starts form
a finite set and each start has at most one finite split height.
Take t large so i is divisible by d. Padding the witness t times
gives U_t with opposite starting parity. Padding once more thus
gives the exchange of U_{t+1} in U_{i+t+1}. Every word of L_{r+1}
lies in U_{t+1} for all sufficiently large such t. This proves
exchange closure.

Conversely suppose L_{r+1} has exchange closure. Let j,t≥0 with
j+t congruent to r. The exchanged U_{j+t+1} occurs arbitrarily
late in that same class. Strip one pair of pads. The complete
interior runs recover U_{j+t}, with starting parity opposite
to its original one by the exchanged pad color. This also works
when the interior is empty. Stripping t further times gives
a copy of U_j with agreement through exactly t bits. At each
step a common pad restores one bit, and moving to the cut after
the pad by the bijective letter walk preserves the previous exact
agreement length. Every corresponding cut inside U_j inherits
that same first disagreement. Decoding a fixed number of times
preserves arbitrarily late starts. Taking j=0 proves the first
two claims, and using general j gives the third.

### Restriction under omission

In each residue the ranks of U_i eventually attain the maximum
for that class by availability. Here rank is the bounded two-return
rank of OM §2. A word containing both letters has rank at least zero. Two returns of factors of rank at least q with independent letter-count vectors modulo two raise the containing word to rank at least q+1.
Suppose r and r+1 both lie in B. Choose a large t in residue r
with U_t of maximal class rank. Seed splits at t and t+1 give two
copies of U_t by padding t times. Their bands are in the same
class as U_t since the witnesses can be taken late and their
ages are divisible by d. The first copy differs from the original
by an odd displacement. The second has even displacement with odd
difference of prefix sums. Place all three together preserving
two bits. The two difference vectors (u,v) map to letter counts
(v,u+v) modulo two, so they increase rank inside the same class,
a contradiction.

## At half activity every minimal system meets infinitely many distinct-lift levels

Use the hypotheses of
the exact-placement lemma, including one positive exact seed placement and
omission of a smooth word. Suppose the active residues occupy half the
period. This includes d=2 with unbounded finite seed splits. There is no
assumption about the number of minimal systems or uniform parity markers.

Let M be **any** minimal subshift of the two-sided hull X_K. Write M_i
for its ith derivative, starting at M, where D reads complete run lengths
at run starts. Let C exchange letters. Then for one parity of i,

1. C M_i is in X_K at every index of that parity.
2. At infinitely many such indices C M_i differs from M_i. Thus M_{i+1}
   has two distinct minimal lifts in X_K at those indices.

These are infinitely many indices. The systems at those indices need
not be pairwise different. In particular no derivative tail can have
unique minimal lifts throughout, even on an infinite nonperiodic orbit.

**Finite bound.** If M_j and M_{j+1} differ, write H_j for the longest
length of a word they share. In the L+1 indices j through j+L, absence
of the distinct pairs in (2) at the selected parity implies

    H_j + 4 ≥ 5 (4/3)^L.

If M_j=M_{j+1}, every index of the selected parity from j onward gives
a distinct pair. Thus a uniform bound on common lengths for the
unequal adjacent systems gives bounded gaps between the indicated
indices. No uniform separation is used for infinitude.

### Phase membership

Use Y_r for the closed subshift of points whose every finite word
belongs to the band language L_r. The Y_r cover X_K. Indeed a centred
word of each length occurs in some band by growing overlaps.
Take a subsequence with fixed residue and use containment. Hence M is
contained in some Y_r by minimality. At a run start the derivative
belongs to Y_{r−1}. To see this, take any finite list of consecutive
runs with one pad letter on either side. Place the framed word in an
arbitrarily late band of the same class by the exact-placement lemma. Both changes
are run boundaries, so the interior decodes within the preceding
band. Consequently M_i lies in Y_{r−i}. Here D preserves minimality
by OM Lemma 3.1.

By the exact-placement lemma no two active residues are consecutive. Half activity
therefore means strict alternation. The phases r−i following active
residues are exchange-closed, which fixes the parity in (1).
Exchange preserves minimality and D(C M_i)=D M_i.

### Comparing adjacent systems

Suppose throughout the stated L+1 indices the selected members satisfy
C M_i=M_i. Start with the letter 1 common to M_{j+L}, M_{j+L+1}.
Both letters occur in every member since triples are forbidden.

Move down one index at a time. At step i a common word of M_{i+1}
and M_{i+2} has a framed expansion in M_i and in M_{i+1}.
One of i,i+1 has the selected parity and is in the tested range,
so both colors occur in that system. Use the other system's color
to keep the word common. Its length w increases to at least
w+floor(w/3)+2 because triples are forbidden. Adding four to the
length therefore gives a quantity growing by a factor at least
4/3. This proves the displayed bound after L steps.

Different minimal systems are disjoint compact sets, so their common
lengths are bounded by centering and passage to a limit. If instead
M_j=M_{j+1}, the derivative tail is constant. That system cannot
be exchange-closed. Otherwise both framed expansions of each word
are available in the same system, hence every smooth word occurs
by OM Corollary 4.2, case DA=A.
This proves the equality case. Applying the two cases after any
proposed last distinct pair proves (2).

This does not give independent choices along a ray of successive lifts.

### Long windows without a positive exact placement

The following version gives **some** M in place of every M. Assume
omission. Start with any finite actual interval in K whose padded
images U_n exist and have lengths tending to infinity. A finite
seed split at t means a later copy matching exactly t initial bits
of the starting mark as defined above.

Suppose arbitrarily long windows of consecutive nonnegative heights
have a split in **each adjacent pair**. Then there is a minimal M
of X_K and a set I of indices meeting each adjacent pair such that
C M_i lies in X_K for i in I. Infinitely many of those indices have
C M_i different from M_i. The same finite bound holds with I in
place of the selected parity. This needs neither a single chain nor
any exact return.

Indeed for windows ending at h−1 take a two-sided limit centred
deep inside U_h, with distances to both ends tending to infinity.
Take a subsequence on which for every fixed i≥0 the split indicator
at h−1−i stabilizes. The limiting ones give I. For i in I the
exchanged U_{h−i} occurs in K along that subsequence, by padding
the split h−1−i times and expanding once more.

Let V_i be the orbit closure of the ith derivative of the limit,
choosing a nearby run start each time. Every fixed finite word of
V_i occurs in U_{h−i} along that subsequence eventually. For i=0
this follows from convergence. For the induction step use the framed
word representing the list of complete runs, and decode within the
preceding band. Thus C V_i is contained in X_K for i in I. To justify
arbitrarily late occurrences, apply the exchange argument to
arbitrarily long two-sided extensions of each tested word.

Take a minimal M in V_0. Then M_i is contained in V_i since the
derivative at run starts is continuous and shifted run starts give
shifts of the derivative. Apply the adjacent comparison, which
only needs I to meet every adjacent pair. If the split condition
holds throughout a tail and the bands together contain every word
of X_K at arbitrarily large ages, one may start with any given
minimal M. Centre on growing windows of a point of M inside those
bands and extract the split indicators as before.

In particular, if every minimal system eventually sees only unique
minimal lifts along its derivative tail, then **two consecutive
missing split heights occur with bounded gaps** for each such seed.
The bound may depend on the seed.

### Growing overlaps transfer split density to a single orbit

Now suppose U_h and U_{h−1} have overlap length tending to infinity.
Continue to assume omission. Let δ be the upper Banach density of
finite seed splits, the limsup over lengths N tending to infinity
of their maximum fraction in an interval of N nonnegative heights.
If δ>0, there is **one** minimal M in X_K such that

    liminf as n→∞ of #{0≤i<n : C M_i ⊂ X_K and C M_i ≠ M_i} / n ≥ δ/2.

In particular, if every minimal system eventually sees only unique
minimal lifts along its derivative tail, the split heights have zero
upper Banach density. Blocks of any fixed number of consecutive
missing heights then have bounded gaps. No positive exact placement,
cycle, finite minimal family or maximal-chain assumption is used.

Take ε decreasing to zero and intervals of length N with density
≥δ−ε and εN tending to infinity. Within each interval maximize
over prefixes the split count minus (δ−2ε) times the length,
allowing the empty prefix. The maximum is at least εN, so the
maximizing prefix has length tending to infinity. Every nonempty
suffix of it has density ≥δ−2ε by subtracting the earlier prefix.

Label the last height of that prefix h−2. Pass to a subsequence
on which the indicators at h−2−i stabilize for each fixed i≥0.
Let J be the limiting ones. By the suffix property every prefix
of J has density at least δ (counting on the nonnegative integers).

Centre the earlier limit construction deep inside the overlap
of U_h and U_{h−1}. Every fixed word of V_i now occurs eventually
in both U_{h−i} and U_{h−1−i}, by decoding in each band. Thus for
i in J, the exchanged U_{h−1−i} supplies arbitrarily long extensions
for both C V_i and C V_{i+1}. Taking a minimal M in V_0 as before
puts **both** C M_i and C M_{i+1} in X_K.

At least one differs from its unexchanged partner. Indeed an
exchange-closed minimal system has derivative without a continuous
parity lock. Every arbitrarily long derivative word has both framed
expansions in the minimal parent, which occur jointly there, hence
at opposite run-index parities. This contradicts a local parity
rule for the derivative. So equality of both pairs would leave
M_{i+1} and M_{i+2} without locks, contrary to
OM Theorem C(c).

Thus every i of J below n−1 contributes a distinct-lift index at
i or i+1, each index counted at most twice. This gives the lower
density claimed. For the bounded gaps consequence, arbitrarily long
windows meeting every block of k heights in a split would give upper
Banach density at least 1/k.

## A strict upper bound for the density of splits

**Claim.** Assume omission, and that each minimal derivative orbit eventually sees only unique lifts. No uniform onset, finite family, special seed or exact placement. Then for some ε>0, every sufficiently long block of h heights at **any** cut x≥3 has at most (1/2−ε)h split heights. Allow witnesses anywhere at cuts ≥3, even earlier. Consequently every recurrent k-bit column prefix has at most C·2^{(1/2−ε)h} recurrent continuations by h more bits uniformly in k. In particular v(h), the number of h-bit prefixes occurring arbitrarily late, obeys this upper bound.

Suppose instead windows of growing lengths reach density ≥1/2−o(1), changing x if desired. Read the split indicators in descending order from the top, sampling a uniformly random starting height in each window. Fill beyond height zero arbitrarily. Take a weak limit on infinite binary sequences. It is shift invariant and has 1-mass ≥1/2. Every sequence in its support is a limit of reversed records with the reading height tending to infinity by diagonal selection. At every such record the seed is the empty cut x. Padded lengths grow uniformly by ≥2 per level, and a witness on either side supplies the exchanged band. Thus the centering and framed decoding of the long-window argument above give one M with C DⁱM in X_K whenever bit i is 1, without needing an initial spacing assumption.

By eventual uniqueness all sufficiently late 1s on that sequence give self-exchanged minimals. Two consecutive such indices are impossible by OM C(c), so 11 occurs only finitely often. By stationarity and bounded convergence it has probability zero. At 1-mass ≥1/2 this forces 00 also to have probability zero, hence strict alternation almost surely. But alternating free steps on a tail are impossible by the adjacent comparison above. This proves the strict deficit.

In the binary tree below a given prefix, each branching vertex on any length-h path gives a different split height at a late cut realizing that path. A tree with ≤b branch points per path has at most 2^b leaves. This last counting step needs no independence of successive lifts. Compare the finite-family formula in FS, Corollary 5.

## A return cost for keeping the parity marker through two-step lifts

Assume
the exact-placement lemma with d=2, a nonempty B and omission.
Write Y for the exchange-closed phase, Z for the other. A word in
a phase occurs in a band of that phase. A word W is locked in Y
if all its starts there have one parity β(W), measured at the cut
just before it. C exchanges letters.

**Claim.** All locked pairs W,CW in Y have the same value
b = β(W) + β(CW) modulo two. In particular this applies to every
word of maximum Y rank and its exchange.

Write v₂(n) for the exponent of two dividing n. Take one such pair. Grow a tree in Y. From each word take its
actual padded expansion in Z, then **both** padded expansions
of that word in Y. Start with both W and CW. Stop at an unlocked
word if one appears. A return has positive distance n between two
starts of W in one Y band. Use s for the sum of the n intervening
letters starting just after the first cut.

* If b=0 and the tree stays locked down to and including depth h,
  every return has n divisible by 2^(h+1). Thus some branch
  unlocks by depth v₂(n), where each depth uses two expansions.
  In particular an initial maximum-rank pair loses maximum rank
  along some such branch.
* If b=1 and even the first generation stays locked, every return
  satisfies n ≡ 2s mod 4. In particular some returns have n ≡ 2
  mod 4, since the split at height one is available inside Y.

Consequently if every sufficiently long Y word is locked, only
b=1 can occur. The stronger hypothesis that all sufficiently long
Y words attain the maximum Y rank suffices. Neither uniformity
nor the exclusion of b=1 has been proved.

### Phase facts

Any finite list in one phase fits together in a band with any fixed
number of mark bits preserved, by the exact-placement lemma. This includes two
already specified returns. Exchange a joint word containing locked
W,V whose exchanges are locked too. The displacement of their
starts is unchanged, proving constancy of b.

Every Y word has a copy at a start of the same parity and opposite
prefix-sum parity inside Y. For clarity, pad the containing band
twice, exchange this second image in Y, and decode twice in a
sufficiently late band, as defined above. The recovered copy is in
Y. Place both together preserving two bits. If a maximum-rank Y
word also occurred at opposite start parities, the two independent
differences would raise the rank inside Y. Rank is unchanged by
exchange, proving the assertion for maximum-rank pairs. The cap
is OM §2.

A lift replaces letters by runs of those lengths in alternating
colors, with one opposite neighbor at each end. The initial run
color is 1 plus the starting cut parity. A locked word has a
specified first lift. Every Z word has both lifts in Y by exchange.
For a pair in one word, lifting the whole word gives the two padded
subwords even at its ends. Pads translate both starts by the same
amount, so displacement is the sum over the intervening letters.

### Complementary displacements

Suppose a family of Y words closed under C has all identical-word
returns divisible by M. For any member V and any joint occurrence
of V,CV the signed displacement from V to CV has a common value
ε modulo M, independent even of V, with 2ε=0 modulo M.

Indeed take any two such pairs together, inside a word H in Y,
then place H and CH together. The displacement from H to CH
represents both pair displacements modulo M by comparing copies
of the same exchanged word. Taking the reversed pair for CV
proves the assertion about twice the value.

### Descending one generation

Let x₁,…,xₙ be the return segment for two starts of a node,
and c₁,…,cₙ the alternating colors of their first expansion
along this segment. The two lifted words in Z coincide since n
is even. Their distance is s. After another expansion the
displacement is

    m = Σ cᵢ xᵢ.

Indeed, the padded starts are P(u)−1 and P(v)−1 for original cuts u,v. The sum between them replaces the last expanded letter by the left pad. These letters agree because n is even.

Their second images coincide for even s and are complementary
for odd s. Repeat with the exchanged *whole* source word, which
belongs to Y. Its first displacement is 3n−s, of the same parity
as s. Its second displacement is m' computed with 3−xᵢ and
with cᵢ if b=0, or 3−cᵢ if b=1.

For b=0 take M any common divisor of identical returns at the next
generation. This family is closed under C by the two choices of
second lift. Thus m+m' is zero modulo M in both parity cases,
by the complementary displacement fact. But m+m'=9n/2.
Starting with M=2 at the last locked generation, each backward
step gains a factor of two. This proves the first conclusion.
Returns exist by the height-one split and placement above.

For b=1 with locked children, m ≡ s and m' ≡ 3n−s mod 2 by
the common b at the children. Thus among indices with cᵢ=2
an even number have xᵢ=1, and among those with cᵢ=1 an even
number have xᵢ=2. The number of ones is therefore n/2 modulo
two, as asserted.

Compare the pullback of parity under a lift in
[Free levels, Lemma 1](../free-levels/NOTE.md)
and the repeated gains of powers of two in
[Odometer](../odometer-dichotomy/NOTE.md).
Here there is no choice of invariant law. The test applies to a
single word and its finite tree. It does not put those descendants
back in an actual adjacent overlap.
