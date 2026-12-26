# Returning marked words along paths of expansions

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** Two criteria give arbitrarily late copies of fixed words at every history precision. One tracks expansions through minimal systems. The other allows bounded movements of the marked cut and is equivalent to a finite graph test involving paths realized in K.

**Status.** Conditional results. The hypotheses have not been established for K. No particular early returning cut is identified.

**Disclosure.** Developed with AI research tools directed by the author. The component proofs received independent blind review. No numerical input is needed.

## Setting

K starts 122112 and lists its own run lengths. The cut x follows x letters, P(x) is their sum and C(x) lists the parities of x,P(x),P²(x),… . A word of width d at cut x occupies sites x+1 through x+d. Its full expansion lies between P(x) and P(x+d) and starts in colour 1+(x mod 2). The two-sided hull X_K consists of rows all of whose finite words occur arbitrarily late in K. Reading lengths of complete runs at a run start preserves the hull, since one can copy a list of runs together with a framing letter on each side.

Crossing a letter e sends a column with first bit i and tail r to (1−i) followed by the result of crossing 1+i exactly e times on r. This follows from the run rule. It is a permutation at each precision by induction, since the new leading bit determines the old one.

A marked word has strong returns if, for every precision h, it has arbitrarily late copies matching the first h bits at the starting cut. Crossing gives the same agreement throughout the word. The witness may change with h. Both tests below give, for every fixed width d, marked words with strong returns at arbitrarily large starting cuts.

Padding means adding one neighbouring site on either side of a full expansion. A copy of a padded word decodes to a parent copy. Indeed the two changes beside the extra sites identify complete runs. Their colours fix the parity of the parent cut, and crossing the common left pad transfers any matched bits to the run boundary. Decoding therefore gains one bit. At any fixed depth arbitrarily late copies stay arbitrarily late under decoding.

## Paths through minimal systems

Let 𝓜 be the minimal nonempty closed shift-invariant subsystems of X_K, D read run lengths at run starts, J exchange letters. Choose any Y∈𝓜. Paths start Y₀=Y with DYᵢ₊₁=Yᵢ, in the topology of agreement through a finite index. They form a nonempty compact space. Each node has one or two children, and if Z is one, only JZ can be another. Indeed each row of DY' has just the two exchanged lifts at an aligned run start, so any two minimal lifts are equal or exchanged. For existence see [Finitely many subsystems, §1.2 (In1)](../finitely-many-subsystems/NOTE.md). Finite branching gives compactness by diagonal extraction.

Write L(Y) for the finite words in Y. A set is meagre if it is a countable union of nowhere dense sets. A residual set has meagre complement.

Call a node Z exposed if JZ⊄X_K. On a path mark level j>0 red for word w∈L(Y) and threshold s if Z=Yⱼ is exposed and there is an actual occurrence of w at cut x≥s in K whose full-run descendants at levels i<j belong to L(Yᵢ), but whose j-th descendant v does not belong to L(Z). Here descendants are the intervals with endpoints iterated by P. Automatically Jv∈L(Z).

**Test.** If on a nonmeagre set of paths some word w of the root, |w|≥6, has only finitely many red levels for some s (w,s may vary), then some fixed cut a≥3 has arbitrarily late matches to C(a) at every precision. In fact for every width d one obtains such a marked d-word at arbitrarily large starting cuts.

Proof by contrapositive in the stronger form. Fix d for which the last assertion fails, and exclude a finite initial segment so no d-word starting beyond it has arbitrarily late matches at all precisions. Fix w of length at least six, s, any required minimum depth and any nonempty path cylinder. Extend its prefix to depth k greater than that minimum. In Y choose a row with w surrounded by margins as long as desired on both sides. Lift through this prefix using D, keeping the cut at the beginning of w aligned. Take a sufficiently late actual K copy of the resulting finite lifted patch in Yₖ. Reading off complete runs k times gives an actual occurrence of w at x≥s with the specified full descendants in the prefix. To justify the margins, at each inverse step only the two possibly partial edge runs need be discarded. After q inverse steps at most q letters per side have been lost. These meet at most q runs per side. Discard the outer visible run as well, leaving all other runs identified by changes. The loss in parent letters is at most q+1 per side, so k spare source letters per side suffice. The inequality P(x)≤2x ensures that at fixed depth the recovered cuts escape as the original copy moves out. Choose, in addition, a d-word with three spare letters at each end inside the k-th descendant of w. This fits by taking k large since each full expansion of ≥3 letters gains at least one. Place the patch beyond the excluded initial segment.

Now follow this actual occurrence beyond k. At each step select a child in whose language its next full image lies if possible. If this continues forever, every full image of the k-th descendant recurs arbitrarily late in K. It contains the corresponding padded image of the chosen d-word. Each three-letter guard expands by at least one and pays for the next pad indefinitely. Inverting padded copies by changes therefore gives arbitrarily late matches of the marked d-word at each precision, a contradiction. At the first failure, if the selected child is Z then the exchanged actual image belongs to Z. Hence JZ cannot be in X_K, since otherwise JZ would be a child accepting the actual image. Append this Z and extend arbitrarily. This red witness persists on the whole resulting subcylinder.

Thus for every w,s and minimum depth the paths admitting such a later red level form an open dense set. Take the countable intersection. This proves the test, including paths that are isolated.

Here is a simpler sufficient condition. On a nonmeagre set of paths the closure of the union of the exposed nodes along that path is disjoint from JX_K, taking closure in two-sided point space. Indeed arbitrarily long exchanged words there occurring even once in actual K would give an intersection by centring. If some d violates the stronger conclusion, then on a residual set of paths every root word of length at least six encounters arbitrarily late red levels, with the K witnesses starting above any fixed threshold. The closure of even the tails of the exposed nodes then accumulates on a minimal A with JA⊂X_K. Centre the exchanged red words along j→∞ and take a minimal subsystem of the limiting orbit closure.

## Returning to a compact family by bounded shifts

Mark the cut before site 0 of a two-sided row x. Write E_c(x) for its expansion in alternating runs, with the run for site 0 beginning at the new mark in colour c. Write A(x) for the set of colours giving a row in X_K. A reset by d moves the mark d sites to the right, allowing negative d.

**Condition (F).** There is a nonempty compact family F in X_K on which A is locally constant relative to F. For some integer b ≥ 0, each legal lift of each x in F can be reset by at most b sites in absolute value to give a member of F. Shift invariance of F is unnecessary.

An equivalent decreasing sequence test uses Q_r, the rows in X_K for which each colour is legal or its expansion of the radius-r window is absent from the hull language. Windows consist of r letters on each side of the cut. Call A(x) the menu at x.

Arbitrarily late copies of growing central windows have a subsequence of one cut parity. Their images at P give a legal lift. Each legality set is closed by continuity of the lift. A finite word absent from the hull has only finitely many occurrences in K, since arbitrarily late occurrences would give a two-sided limit containing it.

For each colour c the part of F missing c is compact by relative local constancy. Each of its points has a finite lifted frame absent from the hull, since its full lift lies outside the closed hull. A finite subcover and enlargement of frames give one r for both colours. Thus F lies in Q_r. Conversely Q_r is closed, being the union of the closed double-legal set and the finite cylinder tests for excluded colours. On Q_r, two rows with the same tested window have identical menus. Any colour missing on either row is excluded for both by the very same frame. Include any framing neighbours in the tested window.

Start with H_0 = Q_r. In Q_r take H_{s+1} to consist of rows for which each legal colour has some allowed shift of the lift into H_s. Closedness follows on each menu from continuity and the finite union over offsets, then the finite intersection over legal colours. The sets decrease. Any F as in the claim survives every stage for the uniform r above. Conversely, with r,b fixed, nonempty stages have a nonempty compact intersection. For a point in it and each legal colour separately, the sets of suitable offsets into H_s are nested nonempty subsets of a fixed finite set. A common offset gives the required return into the intersection. These are finite-depth tests relative to the exact hull and legality sets. This gives no procedure to certify those sets from a finite prefix of K.

## An equivalent test by finite paths

The graph is finite. Its input about actual K at unbounded lengths remains open.

Fix integers R and b with 0 ≤ b < floor(R/3). Use a nonempty finite set of words W with R sites on either side of a marked cut, each occurring somewhere in K. For each W and **each** centre parity i occurring there anywhere in K, choose exactly one edge. Expand W with colour 1+i at the marked cut, reset by a chosen d with |d| ≤ b, and take the radius-R window U there. Require U to be a vertex. Record i and d on the edge. Two parities may have the same endpoint.

From one fixed vertex choose uniformly among its available edges at each step using fresh randomness. Let p_h be the probability that the resulting h edges are realized from **some** actual occurrence in K of the starting window. Realization follows the prescribed cuts x ↦ P(x)+d and checks their outgoing parities. The witness may depend on the entire path. This probability weights graph choices only and uses no frequency law on K.

The following are equivalent, allowing the graph to be chosen.

1. (F) holds.
2. There is such a graph on which every finite path is realized arbitrarily late in K.
3. For one graph and one starting vertex, limsup as h tends to infinity of p_h^(1/h) equals 1.

**1 implies 2.** Choose R large so each W in F determines the menu there, and any occurrence of W anywhere in K uses a permitted parity. Indeed the forbidden lift at each singleton row has a finite patch outside the hull language. Compactness of the singleton parts gives finitely many such tests. Enlarge R to include enough source letters and exceed all exceptional centre cuts, measured at the expanded mark P(x) ≥ x ≥ R. Conversely a legal lift gives arbitrarily late occurrences of W of its parity by decoding a patch including the adjacent runs. Increase R also for the strict margin inequality.

For clarity, a history at a row y means a sequence of parities whose successive lifts at the aligned marked boundary all lie in the hull. If y in F extends W, its histories are **exactly** the rays whose every prefix is realized arbitrarily late at W. In fact every actual W history works on y. Follow the actual expansions on this one extension while choosing permitted resets back to F. The untrimmed image of W stays inside the row, each margin about the reset centre gains at least floor(R/3)−b, and the actual parity there is permitted. Translating the mark back to the aligned boundary gives the asserted lifts. The set of histories is closed by finite-prefix testing. In the reverse direction lift the whole row along the history and retain one extra letter at both ends of the image at every stage. The padded word in the last row occurs arbitrarily late. Reading complete runs between the bounding changes recovers W and the prescribed bits at its mark. At fixed depth the recovered cuts escape since P(x) ≤ 2x. This also works for any larger interval of the same extension containing W.

Use all F windows and choose an edge for each parity by one representative y and one permitted reset to y′ in F. **Successive edge representatives need not agree.** For this edge, histories at W beginning in i correspond bijectively to histories at U. Delete i and cross the fixed letters to the new mark. The inverse crosses back and prepends i. Indeed on the chosen pair y,y′ the correspondence is just translation of all later lifts, and the preceding paragraph identifies their history sets independently of the representatives. Starting with any history at the last vertex of a finite path, pull it back through the edges. Late copies matching the resulting first h bits realize the path. Crossing a fixed letter is a permutation at each precision by the run rule, so the bits determine the successive parities and conversely. This proves 2.

**2 implies 3** since all p_h equal one.

**3 implies 2.** If each reachable vertex has some finite path without arbitrarily late realizations, choose one per vertex, of maximum length m. Past a common cutoff none of these paths occurs. Realized centres increase by at least floor(R/3)−b ≥ 1 per step, since each three sites contain a 2. After a bounded initial number of steps every possible witness has passed the cutoff. From each current vertex, the next m random edges have probability at least 2^(−m) of beginning with its forbidden path. Thus the survival probability loses a fixed fraction per block, contradicting 3. Some reachable vertex therefore has all finite paths realized arbitrarily late. Every vertex reachable from that vertex has the same property by prepending a fixed path. Restrict to these vertices.

**2 implies 1.** Take all left-infinite edge paths ending at time zero, a nonempty compact space. From time −n expand the entire starting window to time zero using the recorded parities and resets. The resulting centred patches are nested as n grows, because every one-step image contains the next window. Both margins grow by at least floor(R/3)−b per step. Each patch occurs arbitrarily late by 2, hence their union is a row of the late hull. The map from past paths to rows is continuous by uniform margin growth. Its image F is compact. Each outgoing edge can be appended to the past, producing the reset lift in F. Conversely any legal lift gives its parity at an actual occurrence of the current W by decoding through adjacent runs. The menu therefore equals the parity set of W and is locally constant on F. This proves 1.

## Consequences and limits

On a graph as in 2, any actual occurrence of a vertex follows an infinite path. Every finite prefix of that path recurs arbitrarily late, which gives strong returns for the **whole** marked W. Call a vertex a singleton if it has one outgoing edge. If there is no cycle of singleton vertices, every B consecutive steps include a binary choice, with B one plus the number of singleton vertices. At each such step the opposite edge gives arbitrarily late first disagreements at that exact height. Distinct path prefixes of length h from a fixed W have different first h original history bits by the crossing bijections. Thus even one such window supplies at least 2^floor(h/B) distinct recurrent h-bit columns for every h. If there is a singleton cycle, all occurrences of its chosen window follow the same itinerary forever and give exact copies. The cycle cases are exclusive for the chosen graph. An exact return on a singleton cycle gives no upper bound here on entropy elsewhere. Neither selects cut 3.

One can express 3 by counts alone. Restrict a graph from 2 to a terminal strongly connected component. Conversely on any strongly connected graph of the specified kind, let λ be its adjacency spectral radius, counting edges with multiplicity, and v a positive right Perron vector. Choose each edge W → U with probability v(U)/(λv(W)). Path probabilities are bounded above and below by fixed positive multiples of λ^(−h). The loss argument for 3 still applies with the minimum edge probability in place of 1/2. Hence (F) is also equivalent to existence of such a strongly connected graph where the limsup h-th root of the number of distinct actual h-bit columns at one W equals λ. Here the path and column counts agree for realized paths from W. This is a conditional equality of growth rates, with no assumption that the parities of K are fair.

A graph generated with arbitrary parity choices cannot certify the hypotheses without checking realization in K.

### Why the graph gives marked returns

For any fixed d, increase R in the construction from (F) so that the window contains a d-word. Every such vertex has actual occurrences arbitrarily late by condition 2. Equality of the first h edge choices is equivalent to equality of the first h bits at the centre. At a step delete the centre bit and cross the known letters to the reset point, a bijection on the remaining prefix. The same comparison at the start of any fixed subword follows by crossing inside the window. This proves the claimed strong returns.

### Exact descendants on a cycle

In a cycle of vertices with one outgoing edge each, take a late occurrence and follow the cycle indefinitely. A site has a key consisting of its letter and the full history at the cut just before it. There is a site whose key repeats at one of its own descendants after a circuit. Here a child site belongs to the run emitted by the parent site.

Compare two visits one circuit apart. Initially the full R-windows agree. Inductively expand the entire agreeing intervals at the equal moving-centre colours and translate by the equal chosen offsets. All their child letters and boundaries agree, and the intervals continue to contain the moving windows. For any fixed starting site t in the initial window, its cut after h applications of P consequently has the same relative offset in the two intervals, for every h. The moving centres have equal parities by their forced colours, so these two cuts also have equal parities. Together with equal initial letters this gives equal keys for every corresponding t. Merely tracking the bounded windows would leave open what happens to cuts that drift outside them.

Index the sites of a window from −R through R−1. For edge i let f_i(t) be the parent of child site d_i+t (where d_i is the reset) in the source image. Each f_i maps [−R,R−1] into itself and is nondecreasing. Around a circuit of positive length m, f_0 composed with f_1 through f_{m−1} maps the final sites to initial sites. Iterating this map from the least site gives a nondecreasing sequence in a finite chain, hence a fixed site t. The last t is an actual descendant of the first t. Their keys coincide by the preceding argument. This supplies the claimed equality of keys.
