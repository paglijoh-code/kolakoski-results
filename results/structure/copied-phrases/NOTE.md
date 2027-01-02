# The Kolakoski sequence is morphic exactly when its beginnings split into O(log N) copied phrases

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** The Kolakoski sequence K = 1,2,2,1,1,2,1,2,2,1,… starts with 1 and equals the list of lengths of its own blocks of equal letters. It is not known whether K is *morphic*, that is, generated from one letter by a substitution, up to renaming letters. Cut the first N letters of K into phrases, where a phrase is a single letter or a block that already occurs with an earlier start, and let z(N) be the least number of phrases. This is the phrase count of Lempel–Ziv compression. We prove that K is morphic if and only if z(N) = O(log N), and that it is enough to have this bound for infinitely many N. So if K is not morphic, z(N)/log N tends to infinity. Neither direction holds for infinite words in general. We also prove a form with one finite hypothesis. Let N_h be the h-th iterate at 2 of n ↦ K₁+…+K_n, and let z_h be the least number of phrases for the block of letters N_h+1, …, N_{h+1}. If z_h ≤ B for a single h ≥ 2^(10⁸B), then K is morphic. Hence a K that is not morphic has z_h > 10⁻⁸ log₂ h for all h ≥ 1, and z(N) is at least of the order log N · log log N. The theorem does not decide whether K is morphic, and it says nothing on the frequency of 2s.

**Status.** Proved by hand; the only finite computation is a table of fifteen short words (Section 5), which can be checked by eye and is also printed by the program in `code/`. *Reading.* The equivalence (Theorem A) was read by two independent blind AI referees, who found no gap; the converse direction "morphic ⇒ few phrases" was supplied in those readings. Of Theorem B, an earlier form with the weaker threshold 2^(10¹⁷B³) was read blind by a second referee, together with the finite certificate (Lemma 8.1) and the projection of one parse (Lemma 8.2). The sharper threshold stated here (Lemmas 8.3 and 8.4 and Section 8.5), the second inequality of Proposition C with its consequences, and Proposition D in its general form had one reader. The present text was then read in full by another blind AI referee, who found no gap and asked for changes of wording only; they are made here.

**Disclosure.** This result was discovered with AI research tools, directed by the author.

---

## 1. Results

### 1.1 Notation

Letters are numbered from 1. The *cut* x ≥ 0 is the place just after letter x, so cut 0 is before the first letter. K(x, y] is the block of the letters x+1, …, y. Put

- P(x) = K₁ + … + K_x, P(0) = 0, and P^j for the j-th iterate;
- C(x) = (P^j(x) mod 2)_{j≥0}, the *column* of the cut x, a sequence of digits 0 and 1;
- N_h = P^h(2) and G_h = K(N_h, N_{h+1}], *generation* h. So N₀, N₁, N₂, … = 2, 3, 5, 7, 10, …, and G₀ = 2, G₁ = 11, G₂ = 21.

A *phrase* at the cut x is a block K(x, x+l] with l = 1, or with K(x, x+l] = K(y, y+l] for some cut 0 ≤ y < x. In the second case we speak of a *copy* with *source* K(y, y+l]. Source and target may overlap. A *parse* of a block I is a division of I into consecutive phrases; sources may lie before I. Let z(I) be the least number of phrases in a parse of I, z_h = z(G_h), and z(N) = z(K(0, N]). Every block inside a copy is again a copy, with the source shifted in the same way.

A word is *morphic* if it is the image under a letter-to-letter map (a *coding*) of a limit σ^ω(a) = lim σ^k(a), where σ is a substitution on a finite alphabet, no letter has an empty image, and σ(a) = aw with w nonempty. We do not ask that σ be primitive.

### 1.2 Theorems

**Theorem A.** The following statements are equivalent.

1. K is morphic.
2. The set of columns {C(x) : x ≥ 0} is finite.
3. There is a C with z(N) ≤ C log N for all N ≥ 2.
4. There is a C with z(N) ≤ C log N for infinitely many N ≥ 2.
5. There is a B with z_h ≤ B for infinitely many h.

If they hold, then z_h is bounded for all h. All this stays true if the source of a copy is required to end at or before the start of its target. In particular, if K is not morphic, then z(N)/log N → ∞.

The equivalence of 1 and 2 is known from [PL]. New here are 3, 4 and 5.

**Theorem B.** Let B ≥ 1 be an integer. If z_h ≤ B for one h ≥ 2^(10⁸B), then K is morphic. Hence, if K is not morphic,

 z_h > 10⁻⁸ log₂ h for every h ≥ 1, and liminf z(N)/(log₂ N · log₂ log₂ N) ≥ 10⁻⁸ as N → ∞.

So there is no growth strictly between: either z(N) = O(log N), or z(N) is at least of the order log N · log log N.

**Proposition C (finite bounds, no assumption).** The *type of depth j* of a cut is its next letter together with the first j digits of its column. Let b_{d,j} be the number of cuts N_d ≤ x < N_{d+1} whose type of depth j occurs at no earlier cut. Let V_j be the set of the first j digits of all columns. Then for 0 ≤ d ≤ h

 b_{d,h−d} ≤ 7z_h − 1, (1.1)

 z_h ≤ |G_d| + Σ_{i=d}^{h−1} b_{i,h−i}, (1.2)

and therefore z_h ≤ min_{0≤j≤h} (|G_{h−j}| + 2Σ_{k=1}^{j}|V_k|). Moreover:

- (a) A finite word is *smooth* if one can take run lengths again and again without leaving {1,2}, each time dropping end runs of length 1, until the empty word is reached. If some smooth word does not occur in K, there are constants C and θ < 2 with |V_j| ≤ Cθ^j, and z_h = O(min_j(|G_{h−j}| + θ^j)).
- (b) If every string of j digits begins the column of some cut before N_{D+1}, then 7z_{d+j} − 1 ≥ (2^j − 2)/(D+1) for some d ≤ D.

**Proposition D (words in general).** Let an infinite word be a coding of σ^ω(a) as above, and suppose that there is no nonempty word all of whose powers occur in it. Then its beginnings of length N have parses into O(log N) phrases whose sources end before their targets start.

### 1.3 What this says and what it does not say

- It does not decide whether K is morphic. Whether all smooth words occur in K (Dekking's question) and whether the frequency of 2s is 1/2 or exists at all also stay open.
- Theorem B makes "K is morphic" provable, in principle, from one finite parse. But even for B = 1 the test starts at h = 2^100000000, far beyond any computation. Counts of phrases at sizes that can be reached are evidence for nothing here. Theorem B draws no conclusion in the other direction: a large number of phrases at one size does not show that K is not morphic.
- The theorems use that all the rows of run lengths are the same word K. They are claimed for the alphabet {1,2} only.
- *For general words both directions of "morphic ⇔ O(log N) phrases" are false.* (i) Let w₀ be empty and w_{n+1} = w_n x_n w_n with free letters x_n ∈ {1,2}. Each step doubles the length and adds at most two phrases, so the limits have O(log N) phrases. There are uncountably many of them and only countably many morphic words. (Characteristic Sturmian words are a classical example, see Section 9.) (ii) The word generated by a → ab, b → bc, c → c is a·b·bc·bcc·bccc⋯. For each k the block bc^kb occurs exactly once, so no phrase contains it, and every parse has a phrase border inside it. These places are different for different k. So the number of phrases is at least of the order √N, although the word is morphic.

### 1.4 Plan

Section 2 has the elementary facts, Section 3 the implications 2 ⇒ 1, 2 ⇒ 3, 1 ⇒ 3 ⇒ 4 ⇒ 5. Sections 4 to 6 prove 5 ⇒ 2. A copy in a late generation is read back through many levels of run lengths. It loses at most three letters at each end, and the copies that remain have equal columns. New columns can then appear only in bounded gaps between copies, and only gaps of length four matter. The order of first appearances excludes those. Section 7 proves Proposition C. Section 8 repeats the argument with one parse and finite precision and proves Theorem B.

## 2. Expansion and columns

**Runs.** The letter K_{x+1} after the cut x writes the block K(P(x), P(x+1)], which is a maximal run of K. Its length is K_{x+1} and its letter, the *colour*, is 1 + (x mod 2), since runs alternate and the first has letter 1. For a word W let E_q(W) be the word with run lengths W and first colour q. If a block I = K(x, y] is given, its *image* is K(P(x), P(y)], and its *j-fold image* is K(P^j(x), P^j(y)].

K contains no 111 and no 222, since run lengths are 1 or 2. It contains neither 12121 nor 21212, since the three inner runs would give 111 in the list of run lengths. So three consecutive letters have sum at least 4, and for all cuts x ≤ y

 (y−x) + ⌊(y−x)/3⌋ ≤ P(y) − P(x) ≤ 2(y−x). (2.1)

In particular N_{h+1} − 2 ≥ (4/3)(N_h − 2) for h ≥ 1 and N_h ≤ 2^{h+1}. The generations G₀, G₁, … cover everything after the cut 2, and O(log N) of them meet the first N letters.

**No long periodic blocks.** *For no p ≥ 1 does K contain arbitrarily long blocks of period p.* Otherwise take the smallest such p. Among the finitely many blocks of length p one, say u, occurs in arbitrarily high powers. The periodic word uuu… is not constant and not alternating. So, started at a change of letters, it has t runs in each period, with 1 < t < p. The lengths of the complete runs in the high powers of u form arbitrarily long blocks of K of period t, against the choice of p. In particular no tail of K is periodic.

**Crossing.** Let it denote the column with first digit i and tail t. If the letter after a cut with column it is a, then the next cut has the column

 g_a(it) = (1−i) g_{1+i}^a(t). (2.2)

Indeed the cut moves by one place, and its image moves across a letters of colour 1+i. Formula (2.2) defines g₁ and g₂ on digit strings of every length, by induction on the length, and on infinite strings. By the same induction they are bijections, and *they and their inverses preserve the exact length of the common beginning of two strings*. We call this the isometry property. For a word w write g_w for crossing the letters of w in their order.

**Three moves.** The image P(x) of a cut x is a run border. The run after it has colour 1+i and, for x ≥ 1, the run before it has colour 2−i, where i is the parity of x. So the columns of P(x), P(x)+1 and P(x)−1 are, for C(x) = it,

 t, 𝓡(it) = g_{1+i}(t), 𝓛(it) = g_{2−i}^{−1}(t). (2.3)

Each of the three maps shortens the common beginning of two different columns by exactly one digit if the columns agree in at least one digit. Conversely, two columns with the same first digit whose images under 𝓡 agree in n digits agree in n+1 digits, and the same holds for 𝓛. We write ρ(x) = P(x)+1 and, for x ≥ 1, λ(x) = P(x)−1. Both are strictly increasing.

**Marked letters.** A *marked letter* is a letter of K together with the column of the cut before it. It determines its image as a word of marked letters: the letters are 1+i, the first column is t and the second, if there is one, is g_{1+i}(t). So equal marked letters have equal j-fold images for all j. In the same way the letter and the first j digits of the column determine the j-fold image as a word. If two equal blocks have equal columns at one pair of corresponding cuts, then by crossing they have equal columns at all pairs of corresponding cuts. The same is true for the first n digits.

## 3. The easy implications

**2 ⇒ 1.** Let there be finitely many columns, hence finitely many marked letters. Taking images is a substitution φ on them, and it fixes the sequence of marked letters of K. The first marked letter is its own image. The second one, call it b, has the image bu, where u is the marked third letter of K. Since P^j(2) → ∞, the letters from the second on are b u φ(u) φ²(u) ⋯. Add two new symbols f, e with images fe and u, coded to the letters 1 and 2. The limit from f is f e u φ(u) φ²(u) ⋯, and its coding is K.

**2 ⇒ 3, and z_h is bounded.** Choose m such that every marked letter occurs among the first N_m letters. For h ≥ m, G_h consists of the (h−m)-fold images of the |G_m| letters of G_m. Each of these letters has an equal marked letter among the first N_m letters, and the image of that one is the same word and ends at or before P^{h−m}(N_m) = N_h. So z_h ≤ |G_m| for h ≥ m, with sources that end before G_h starts. The first N letters consist of two letters, O(log N) complete generations and a part of one more. This gives 3.

**Proposition D, and 1 ⇒ 3.** Let σ(a) = aw generate a word as in Proposition D. Drop the letters that do not occur in σ^ω(a). Call a letter c *growing* if |σ^k(c)| is unbounded in k, and *bounded* otherwise. A growing letter has a growing letter in its image, a bounded one does not, and a is growing. In the directed graph of the growing letters, with an arrow to each growing letter in the image, take a strongly connected part that no arrow leaves.

*If some letter of this part has two letters of the part in its image,* counted with multiplicity, then there is a p such that the p-fold image of every letter of the part contains two letters of the part: go to the branching letter and keep one descendant of each branch. So |σ^k(a)| grows at least like a fixed power > 1 to the k.

*Otherwise* the part is one cycle, and a power τ of σ satisfies τ(b) = ubv for a letter b of it, where u and v consist of bounded letters. They are not both empty, because b is growing. Suppose v is not empty. The words τ^k(v) have bounded length, so there are finitely many of them and they are eventually periodic in k. The word τ^k(b) contains v τ(v) ⋯ τ^{k−1}(v), so it contains arbitrarily high powers of one nonempty word. If u is not empty, use τ^{k−1}(u) ⋯ τ(u) u in the same way. The coding keeps these powers. This contradicts the hypothesis of Proposition D.

So the growth is exponential. Choose m such that σ^m(a) contains every letter that occurs. For h ≥ m we have σ^{h+1}(a) = σ^h(a) σ^h(w), and σ^h(w) is divided into the images under σ^{h−m} of the letters of σ^m(w). Each of these images occurs in σ^h(a), before the block σ^h(w) starts. So each step adds at most |σ^m(w)| copies, and O(log N) steps reach the length N. A phrase that is cut off at N is still a phrase. This proves Proposition D. For K the hypothesis holds by Section 2, so 1 ⇒ 3.

**3 ⇒ 4** is trivial. **4 ⇒ 5.** Let N_k ≤ N < N_{k+1}. Since N_{k+1} ≤ 2^{k+2}, we have k > log₂N − 2. Cut a parse of the first N letters into z(N) phrases also at N₀, …, N_k. This adds at most k+1 phrases, so

 Σ_{d<k} z_d ≤ z(N) + k + 1. (3.1)

If z(N) ≤ C log N for infinitely many N, then for the corresponding k → ∞ the mean of z₀, …, z_{k−1} is bounded by a constant A, and at least half of these numbers are at most 2A. So z_h ≤ 2A for infinitely many h.

**Disjoint copies.** If all sources have to end before their targets start, the counts can only become larger. So 3, 4 or 5 in the disjoint form imply the same statement as above, hence 1 and 2 once 5 ⇒ 2 is proved, and the parses constructed from 1 and 2 are disjoint.

It remains to prove 5 ⇒ 2.

## 4. From copies to equal columns, and the gaps between them

### 4.1 Reading a copy back

**Lemma 4.1.** Let I be a block of at least 7 letters of K and j ≥ 1. Suppose that the j-fold image of I is a copy. Then the letters of I, except at most three at each end, form a block that is a copy, and the columns at corresponding cuts of this copy agree in the first j digits. If the columns of the given copy agree in n digits, those of the new copy agree in n + j digits.

*Proof.* Consider any two equal blocks, the second with a later start. In both remove the two outer runs, even if they are complete. The remaining runs are complete runs of K in both places, since the change of letter is visible on both sides. Their lengths form two equal blocks of K, one level down. The source runs start earlier than the corresponding target runs, so they have smaller numbers, and the new source again starts earlier. At a retained letter of the lower level the two runs have the same colour. So the two cuts before these letters have the same parity, and the tails of their columns are the columns of the run starts. So one digit is gained.

*The loss.* Suppose that at some level a block I′ ⊂ K is the parent of an interval of which at most three letters at each end are not covered by the match. Let s letters of I′ be lost at one end. Then the first s−1 runs from this end lie in the at most three letters not covered. Three consecutive runs have at least four letters, as 111 does not occur. So s − 1 ≤ 2 and s ≤ 3. Start with the j-fold image of I and go down level by level. At each level the full block has at least 7 letters, because images are not shorter than the block. The two outer runs are different: if they were the same run, all of I′ would be lost, and I′ would have at most 3 + 3 − 1 = 5 letters. So at most 6 letters are lost, and something remains. ∎

If all columns of the given copy are equal, so are those of the new one. We call a copy with equal columns at all corresponding cuts a *marked copy*.

**Lemma 4.2.** Let 0 ≤ d < h, j = h − d and z_h ≤ B. Then G_d has a division into at most B copies, whose columns agree in j digits at corresponding cuts, and at most 7B − 1 single letters. If z_h ≤ B for infinitely many h, then every G_d has a division into at most B marked copies and at most 7B − 1 single letters.

*Proof.* The j-fold images of the letters of G_d are *tiles* that divide G_h. At most B − 1 tiles are cut inside by a phrase border of a parse with at most B phrases. The other tiles form at most B groups of consecutive tiles, one for each phrase that contains a whole tile. For a group of at least 7 tiles the phrase is longer than one letter, so it is a copy, and the part formed by the group is a copy too. Lemma 4.1 gives a copy in G_d that misses at most six letters of the group. The single letters are these missed letters, the letters of groups with at most six tiles, and those of the cut tiles: at most 6B + B − 1. For the second statement fix d. There are finitely many choices for the intervals and for the sources, which start before N_{d+1}. So one choice occurs for infinitely many h, and for it the columns agree in all digits. ∎

### 4.2 Pieces that continue from level to level

From here to the end of Section 6 assume statement 5. By Lemma 4.2 every block [N_{h−1}, N_{h+2}] of three generations is divided into at most 3(8B − 1) *pieces*, each a marked copy or a single letter. Here and below [x, y] denotes the cuts from x to y. We call the index d of a generation its *date*.

For a cut x let 𝒫(x) = max{y : P(y) ≤ x}. Then 𝒫^k(x) = max{y : P^k(y) ≤ x}, 𝒫(N_h) = N_{h−1}, and 𝒫 increases by at most 1 from a cut to the next. Take the divisions for h → ∞, pass to a subsequence with a constant number and order of kinds of pieces, and send each border at date h to the date d ≥ 1 by 𝒫^{h−d}. For fixed d the results lie in [N_{d−1}, N_{d+2}], so a diagonal choice gives a subsequence for which they are eventually constant at every date d. Call the limits of the two ends of a piece a_d ≤ b_d. For each border x_d we have 𝒫(x_{d+1}) = x_d, so

 x_{d+1} = P(x_d) + e_d, e_d ∈ {0, 1}. (4.1)

So the length l_d = b_d − a_d satisfies l_{d+1} ≥ l_d + ⌊l_d/3⌋ − 1 by (2.1). Hence a piece either has bounded length, or its length tends to infinity. A single letter keeps length at most 1. At least one piece grows, since the number of pieces is bounded.

**Lemma 4.3.** For each growing piece and all large d the block between the cuts a_d + 5 and b_d − 5 has a marked copy whose source lies δ_d > 0 places earlier. The δ_d can be chosen such that, with x = a_d + 10,

 δ_{d+1} = P(x) − P(x − δ_d). (4.2)

*Proof.* Let d be so large that l_d ≥ 30, and take a late date h of the subsequence. Let A, B′ be the ends of the piece at date h. Since a_d = 𝒫^{h−d}(A) and b_d = 𝒫^{h−d}(B′), we have A < P^{h−d}(a_d+1) and P^{h−d}(b_d) ≤ B′. So the (h−d)-fold image of K(a_d+1, b_d] lies in the piece, which is a marked copy. Read the whole piece back to the date d as in Lemma 4.1. Reading back a larger match keeps every run that is kept for a smaller one. So by Lemma 4.1 the result contains the block from a_d + 4 to b_d − 3. The same piece at date h gives the matches at the dates d and d+1, and the match at date d consists of the run lengths of complete runs of the one at date d+1. So their displacements satisfy (4.2), where x is a cut of the first match and P(x) one of the second. For fixed d there are finitely many possible displacements, since the sources start earlier. A second diagonal choice gives displacements for all large dates with (4.2). ∎

By (4.1) and (2.1), P(x) lies between a_{d+1} + 5 and b_{d+1} − 5 as well.

**Maximal matches.** Extend each of these matches, with the displacement δ_d, to both sides as far as the letters agree and the source does not pass the cut 0. Let L_d ≤ R_d be the first and last cut in the target. R_d is finite, since no tail of K is periodic. By crossing, the columns agree at all cuts from L_d to R_d, ends included. We claim that for all large d

 R_{d+1} = P(R_d) + 1; L_{d+1} = P(L_d) − 1 if L_d > δ_d; L_{d+1} = P(L_d) if L_d = δ_d. (4.3)

Indeed the image of the match at date d is a match with displacement δ_{d+1}, by (4.2) and since equal blocks have equal sums. After R_d the two letters are different. The two cuts have the same parity, so the next runs have the same colour and the lengths 1 and 2. So exactly one more letter agrees. The same holds at the left end if the source does not start at the cut 0. (If it starts at the cut 1, the run before it is the first letter of K, and after one more letter the source starts at 0, as the formula says.) If the source starts at 0, its image starts at 0. Both this extended match and the chosen one at date d+1 contain the cut P(x) with the same displacement, so they have the same maximal extension. In the last case of (4.3) the source starts at 0 for all later dates.

**Gaps.** For two consecutive growing pieces let A_d be the right end R_d of the left match and B_d the left end L_d of the right one. If B_d ≤ A_d for one d, then by (4.3) B_{d+1} ≤ P(A_d) < A_{d+1}, so the gap stays closed. If B_d > A_d, then B_d − A_d is bounded, since only pieces of bounded length and two margins of five letters lie between the two chosen blocks. In the same way the parts of [N_{d−1}, N_{d+2}] before the first and after the last match have bounded length, so for large d they do not reach [N_d, N_{d+1}], because the neighbouring generations grow.

Every cut of a maximal match has a strictly earlier cut with the same column. So *for large d every cut in N_d ≤ x < N_{d+1} whose column has not occurred before lies strictly inside one of finitely many gaps A_d < x < B_d that are positive at all dates.*

Gaps whose right match has its source at 0 from some date on can be left out. There C(B_d) = C(0), and the cuts of the gap are reached from B_d by crossing back a bounded number of letters. So only finitely many columns occur there, and each has only one first occurrence. For all other gaps

 A_{d+1} = P(A_d) + 1, B_{d+1} = P(B_d) − 1 (4.4)

for all large d. So the *gap word* W_d = K(A_d, B_d] changes as follows: expand it with the first colour q_d = 1 + (A_d mod 2), and delete one letter at each end.

## 5. Only gaps of length four matter

Let l, l′ be the lengths of W = W_d and W′ = W_{d+1}, and #₂W the number of 2s in W. Then

 l′ = l + #₂W − 2. (5.1)

**Lemma 5.1.** A gap that stays positive and bounded for all dates has from some date on a constant length 3, 4 or 5 and exactly two 2s in every gap word. If the length is 4, every step is one of

 1221 →¹ 2211 →¹ 1221, 1221 →² 1122 →² 1221, (5.2)

where the number above the arrow is the first colour. If the length is 3 or 5, the sequence of first colours is eventually periodic.

*Proof.* A factor of K of length 6 or more has at least two 2s, so from there the length never decreases.

*Length at least 6.* If the length is bounded, it is finally constant and every word has exactly two 2s. If l is even, W′ comes from l/2 runs of colour 2, and one of the two deleted letters is a 2, so #₂W′ ≥ l/2 − 1. If l is odd, then #₂W′ ≥ (l−3)/2, by looking at both first colours. So l ≤ 7. For l = 6, #₂W′ = 2 requires that both 2s of W expand to runs of colour 1. So they stand at places of the same parity. Since there is no 111, they stand at places 2, 4 or at 3, 5, and W = 121211 or 112121. Both contain five alternating letters. For l = 7 the first colour must be 2 and both 2s must stand at even places. Every choice leaves a 111. So lengths 6 and more are impossible. This argument uses the word at two successive dates only, so we note for later: *at a length ≥ 6 there are never two successive steps without change of length.* (5.3)

*Length 5.* The length falls only from a word with at most one 2, that is from 11211. This word is never a W′. Its neighbours in the full expansion would have to be 2s, since there is no 111, and 2112112 has the run lengths 12121, which would be the gap word before. So a gap that has length 5 after its first step does not become shorter. It cannot grow either, by the case above.

*Lengths 1, 2, 3.* Length 1 gives l′ ≤ 0. Length 2 is kept only by 22, which gives 12 or 21, then length 1. Length 3 cannot grow, since 222 does not occur. So the final length is 3, 4 or 5, with exactly two 2s at every date.

The following table lists all words of these lengths with exactly two 2s and without 111, 222, 12121, 21212, and the W′ for both first colours.

| W | colour 1 | colour 2 | | W | colour 1 | colour 2 |
|:--|:--|:--|:--|:--|:--|:--|
| 122 | **221** | 112 | | 11212 | **21121** | 12212 |
| 212 | 121 | **212** | | 11221 | 21122 | **12211** |
| 221 | **122** | 211 | | 12112 | 22121 | **11212** |
| 1122 | 2112 | **1221** | | 12211 | 22112 | **11221** |
| 1212 | 2212 | 1121 | | 21121 | 12122 | **21211** |
| 1221 | **2211** | **1122** | | 21211 | **12112** | 21221 |
| 2112 | 1212 | 2121 | | 2211 | **1221** | 2112 |
| 2121 | 1211 | 2122 | | | | |

For the lengths 3 and 5 at most one colour gives a word with two 2s again (bold). So the word determines the colour and the next word, and both are eventually periodic. For length 4, the words 1212 and 2121 never give two 2s, and 2112 gives only these two words. So these three words do not occur at late dates, and only (5.2) remains. ∎

**Lemma 5.2.** If the colours q_d of a gap are eventually periodic, only finitely many columns occur in the gap.

*Proof.* By (4.4) and (2.3), C(A_{d+1}) = 𝓡(C(A_d)). If two columns have the same first digit and their images under 𝓡 agree in n digits, they agree in n+1 digits. So a column is determined by the first digits of its iterates under 𝓡. For C(A_d) these are q_d − 1, q_{d+1} − 1, …. An eventually periodic sequence has finitely many different tails. So there are finitely many columns C(A_d), and the gap has bounded length. ∎

So if K has infinitely many columns, then there is a finite, nonempty family of gaps (A^j_d, B^j_d), 1 ≤ j ≤ J, of length four, defined from a common date on, with (4.4) and (5.2), whose colours are not eventually periodic, such that

 every late first occurrence of a column, in N_d ≤ x < N_{d+1}, is a cut x = A^j_d + r with 1 ≤ r ≤ 3. (5.4)

## 6. The order of first occurrences

Assume that such a family exists. We derive a contradiction. Fix a member i and put V_d = C(B^i_d) and Z^j_e = C(A^j_e). By (4.4) V_{d+1} = 𝓛(V_d). The columns V_d are pairwise different: a repetition would make the sequence of their first digits eventually periodic, and since B^i_d − A^i_d = 4 these digits give the colours of the gap i.

Let x_d be the first cut of K with the column V_d. These cuts are different, so x_d → ∞. Let e_d be the generation of x_d, N_{e_d} ≤ x_d < N_{e_d+1}. The cut λ(x_d) has the column V_{d+1}. So for all large d

 x_{d+1} ≤ λ(x_d), e_{d+1} ≤ e_d + 1, e_d ≤ d + O(1). (6.1)

By (5.4) there are j_d, r_d with x_d = A^{j_d}_{e_d} + r_d. So V_d = g_w(Z^{j_d}_{e_d}) with a word w of length r_d ≤ 3.

**Lemma 6.1 (two clocks).** Let H, M ≥ 1. There are only finitely many d for which, with some 1 ≤ k ≤ H, some |l| ≤ M with l ≠ k, some j, and words w, w′ of length at most 3, both V_d = g_w(Z^j_e) and V_{d+k} = g_{w′}(Z^j_{e+l}) hold for some e.

*Proof.* Fix k, l, j, w, w′. If l ≥ 0, then Z = Z^j_e satisfies 𝓛^k g_w(Z) = g_{w′} 𝓡^l(Z). Suppose that two different solutions agree in exactly t ≥ max(k, l) digits. By the isometry property and (2.3) the left sides agree in exactly t − k digits and the right sides in exactly t − l, a contradiction. So there is at most one solution for each beginning of max(k, l) digits. If l < 0, then Z = Z^j_{e+l} satisfies 𝓛^k g_w 𝓡^{−l}(Z) = g_{w′}(Z), and the same argument works with k − l digits. So there are finitely many Z, hence finitely many V_d, and the V_d are different. ∎

**Lemma 6.2.** For a set of dates d of natural density one there is a k ≥ 2 with

 (j_{d+k}, r_{d+k}) = (j_d, r_d) and e_{d+k} = e_d + k. (6.2)

*Proof.* Let M ≥ H ≥ 2. Divide the dates into blocks of H consecutive ones. In a block each of the 3J labels (j, r) has a last occurrence. Every other occurrence, except perhaps the one a single date before the last, has a later occurrence of the same label in the block at a distance k ≥ 2. Choose one such k for each date that has one. The dates without k have upper density at most 6J/H. By (6.1) and e_d ≥ 0 the sum of the downward steps max(0, e_d − e_{d+1}) up to the date D is at most D + O(1). Each downward step lies in at most H of the chosen intervals [d, d+k], and an interval with |e_{d+k} − e_d| > M contains downward steps of total size more than M, because upward steps have size at most 1 and k < H ≤ M. So such d have upper density at most H/M. For all other d with a chosen k, Lemma 6.1 gives e_{d+k} − e_d = k with finitely many exceptions. So the exceptions to (6.2) have upper density at most 6J/H + H/M. Property (6.2) does not mention H and M. Let first M and then H tend to infinity. ∎

**The offset.** Let d satisfy (6.2), and write e, j, r for e_d, j_d, r_d. By (6.1)

 A^j_{e+k} + r = x_{d+k} ≤ λ^k(x_d) = λ^k(A^j_e + r). (6.3)

Follow the cut on the right from date to date by its offset from A^j. By (4.4), if the offset is s ∈ {1, 2, 3}, then λ(A^j_e + s) = A^j_{e+1} + s′, where s′ is the sum of the first s letters of the gap word minus 2:

| gap word | s = 1 | s = 2 | s = 3 |
|:--|--:|--:|--:|
| 1221 | −1 | 1 | 3 |
| 2211 | 0 | 2 | 3 |
| 1122 | −1 | 0 | 2 |

So the offset never increases. Once it is ≤ 0 it stays negative, since λ is increasing and λ(A^j_e) = A^j_{e+1} − 2. By (6.3) the offset after k steps is at least r, so it is r all the time. This is impossible for r = 1. For r = 2 the gap word would be 2211 at two successive dates, as k ≥ 2, against (5.2). So r = 3, and neither of the first two gap words is 1122. By (5.2) the first colour at the date e is 1, that is, A^j_e is even.

Then x_d = A^j_e + 3 is odd. Its column is that of B^i_d, so B^i_d and A^i_d = B^i_d − 4 are odd, and the gap i has the colour **2** at the date d.

**End of the proof.** By Lemma 6.2 each gap i of the family has the colour 2 at a set of dates of density one. So the number of pairs (j, e) with e ≤ D + O(1) for which the gap j has colour 1 at the date e is o(D). But for one fixed i, D − o(D) dates d ≤ D each need such a pair (j_d, e_d), with e_d ≤ d + O(1). All of them have offset 3, and the cuts x_d are different, so the pairs are different. This is a contradiction. So K has finitely many columns, and 5 ⇒ 2 is proved. This completes the proof of Theorem A. ∎

## 7. Proof of Proposition C

**(1.1).** For d = h there are at most two types of depth 0, and 7z_h − 1 ≥ 6. For d < h use Lemma 4.2 with B = z_h. A letter of G_d in one of the copies has an equal letter at an earlier cut whose column agrees in the first h − d digits. So only the at most 7z_h − 1 single letters can stand at a cut with a new type of depth h − d.

**(1.2).** Start with the (h−d)-fold images of the letters of G_d. They divide G_h into |G_d| blocks. Go through the dates i = d, d+1, …, h. At the date i every block that is still to be treated is the (h−i)-fold image of one letter of G_i. If the type of depth h − i of this letter has occurred at an earlier cut, the block is a copy of the image there. Source and target are disjoint, since the two letters are different and P is increasing. If not, divide the block into the images of the one or two letters of its image one level up, or write it as a single letter if i = h. Each division adds at most one block, and different blocks at the date i belong to different cuts of G_i. So there are at most Σ b_{i,h−i} additional blocks, d ≤ i < h. This proves (1.2). A type occurs for the first time at one cut only, and there are at most 2|V_k| types of depth k. With h − d = j and k = h − i we get the last bound.

**(a).** *Every smooth word occurs inside an iterated expansion of one letter, for a suitable sequence of first colours.* Four expansions of the letter 2 with first colour 1 give 11, 12, 122, 12211. Here both letters have inner places. So any iterated expansion of one letter a can be put inside a longer iterated expansion of 2 with nonempty margins on both sides: start at an inner place of 12211 with the letter a, and choose the first colour at each further step such that the block in question starts with the colour it needs. Margins stay nonempty. Now use induction on the length of the smooth word u. If its list of run lengths, without end runs of length 1, is empty, then u is 1, 2, 12 or 21, and u occurs in 12211. Otherwise this list is a shorter smooth word. Put it with nonempty margins into an iterated expansion, and expand once more with the first colour for which the first retained run has the right letter. The neighbouring runs supply the dropped single letters. This proves the claim.

Suppose the smooth word u does not occur in K. Let u occur in the k-fold expansion of the letter a with first colours 1+s₁, …, 1+s_k. Then no column begins with the digits (a−1)s₁…s_k. Otherwise let C(x) be such a column. The letter after the cut P(x) has colour a, and the column of P(x) begins with s₁…s_k, so the k-fold image of this letter contains u. Put m = k + 1 ≥ 2. So |V_m| ≤ 2^m − 1. The tail of C(x) after n digits is C(P^n(x)), so |V_{n+n′}| ≤ |V_n||V_{n′}|. With θ = (2^m − 1)^{1/m} < 2 this gives |V_j| ≤ Cθ^j. As θ > 1, the sum in the last bound of Proposition C is O(θ^j). ∎

**(b).** Each of the 2^j strings has a first cut at which it begins a column. At most two of these cuts are 0 or 1. The others lie in G₀, …, G_D, so some G_d contains at least (2^j − 2)/(D+1) of them. At these cuts the type of depth j is new. Use (1.1) with h = d + j. ∎

*Remarks.* The bound in (a) with θ = 2 holds without any assumption. So if z_h is not O(min_j(|G_{h−j}| + θ^j)) for any θ < 2, all smooth words occur in K. We do not claim the converse. We do not know a D for which the assumption of (b) holds for large j.

## 8. Proof of Theorem B

In this section we write X ≡_n Y if two digit strings agree in the first n digits. A cut is *first at precision n* if the first n digits of its column begin the column of no earlier cut, the cuts 0 and 1 included. It is *fresh at precision n* if it is ≥ 2 and these digits occur at no earlier cut ≥ 2. A cut that is first, or fresh, at precision n is so at every larger precision.

### 8.1 A finite certificate

**Lemma 8.1.** Let d ≥ 1 and k ≥ 2, and let X_j be the set of the first j digits of C(x) for 2 ≤ x < N_d. Suppose that

1. for N_d ≤ x < N_{d+2} the first k digits of C(x) are in X_k, and
2. |X_p| = |X_{p+1}| for some 1 ≤ p < k.

Then K has at most |X_p| + 2 columns, and K is morphic. Condition 2 holds if |X_k| < k.

*Proof.* Call the elements of X_p *states*. By 2 and 1, at every cut 2 ≤ x < N_{d+2} the state, that is the first p digits, determines the digit p+1. For a state u take a cut x < N_d, x ≥ 2, with this state, and let Lu, Su, Ru be the first p digits of the columns of P(x)−1, P(x), P(x)+1. These cuts lie in [2, N_{d+2}), since P(2) − 1 = 2 and P(N_d − 1) + 1 ≤ N_{d+1}. So Lu, Su, Ru are states, and by (2.3) they depend only on the first p+1 digits of C(x), hence only on u. Let i be the first digit of u. Record the two edges

 Lu —(2−i)→ Su —(1+i)→ Ru,

which are actual letters between neighbouring cuts of [2, N_{d+2}).

*The recorded edges expand into recorded edges.* Let u —a→ v be recorded, between the cuts y and y+1. Their first digits are opposite. If a = 1, then P(y)+1 = P(y+1), so Ru = Sv. If a = 2, then P(y)+1 = P(y+1)−1, so Ru = Lv. (These cuts may lie outside the interval, but their first p digits are given by the first p+1 digits at y and y+1.) So Su is joined to Sv by a recorded edges with the letter 1+i: the edge Su → Ru and, if a = 2, the edge Lv → Sv, whose letter is 2 − (1−i) = 1+i.

*From finite to infinite.* Let û be the infinite string of the first digits of u, Su, S²u, …. Then v̂ = g_a(û) for every recorded edge u —a→ v. This holds in the first digit. If it holds in n digits for all recorded edges, apply it to the a edges from Su to Sv and use (2.2). It follows in n+1 digits.

So, by the recorded edges at u, the strings of Su, Ru and Lu are the tail of û, 𝓡(û) and 𝓛(û). For the state u of the cut 2 we have Lu = u, since P(2) − 1 = 2. So û = 𝓛(û), and û begins with 0. The column C(2) has the same two properties, and by (2.3) there is only one such string. So û = C(2). Every cut y ≥ 3 is P(x) or P(x)+1 with x = 𝒫(y), and 2 ≤ x < y. By induction the column of every cut y ≥ 2 is one of the strings û. The cuts 0 and 1 add at most two columns. By Theorem A, 2 ⇒ 1 (Section 3), K is morphic. Finally |X₁| ≤ … ≤ |X_k| and |X₁| ≥ 1, so |X_k| ≥ k if all these steps are strict. ∎

### 8.2 One parse, read back

**Lemma 8.2.** Let z_h ≤ B, m = ⌊h/2⌋ ≥ 2 and U = 960B. For each date 1 ≤ d ≤ m there are *large pieces* in [N_{d−1}, N_{d+2}], in order, each with a maximal match as in Section 4 whose columns agree in h − d − 1 digits at corresponding cuts, such that the following holds.

(i) Over all dates there are at most 48B different pairs of neighbouring large pieces. Each pair exists on an interval of dates. If its gap is positive, it is at most U long. Once closed it stays closed.

(ii) If |G_{d−1}| > U and |G_{d+1}| > U, then every cut N_d ≤ x < N_{d+1} lies in a maximal match or strictly inside a positive gap. So every cut of G_d that is first at some precision ≤ h − d − 1 lies strictly inside a positive gap.

(iii) For each pair the dates with positive gap consist of

- at most one final portion on which the source of the right match starts at 0; for a fixed precision n ≤ h − d − 1 the first n digits of the columns inside the gaps of all such portions together take fewer than 2^{U+1} values;
- at most 2U + 40 exceptional dates;
- at most two *periodic portions*, on which word and colour repeat with a period at most 6;
- at most one portion, called a *track*, on which the gap word has length four and every step inside the portion is one of (5.2).

All portions are intervals. In all but the first, (4.4) holds.

(iv) Let an interval of dates lie in a periodic portion that continues for at least n more dates after it. Then the cuts inside the gap at these dates have at most 24 different beginnings of n digits.

*Proof.* Apply Lemma 4.2 with the one given parse to each of the generations m−1, m, m+1. (If h ≥ 4, then m + 1 < h.) This gives at most 3(8B−1) ≤ 24B pieces in [N_{m−1}, N_{m+2}], each a single letter or a copy with h − m − 1 agreeing digits. Send the borders to the dates d < m by 𝒫^{m−d}. Then (4.1) holds. Call a piece large at the date d if its length there is at least 30. By the inequality after (4.1) it stays large at all later dates up to m. The proof of Lemma 4.3 applies with m in place of the late date. It gives the match on [a_d+5, b_d−5] with the displacement (4.2), no choice being needed, and m − d more digits, so h − d − 1 in all. Since h − d − 1 ≥ 1, corresponding cuts have the same parity, so (4.3) holds for the maximal matches, with h − d − 1 agreeing digits at all cuts by crossing.

(i) When a new large piece appears, at most two new neighbouring pairs arise, and a pair that it separates never comes back. So there are at most 2·24B pairs. Small pieces have length below 30, so a positive gap has length at most 29·24B + 10 ≤ U. Closed gaps stay closed as in Section 4.

(ii) All small pieces together have length less than U, so there is a large piece. The parts of [N_{d−1}, N_{d+2}] before the first and after the last chosen block have length at most 29·24B + 5 < U. A cut of a maximal match has an earlier cut with the same h − d − 1 digits.

(iii) If the source of the right match starts at 0, it does so at all later dates, and C(B_d) ≡ C(0) to h − d − 1 digits. The cuts inside are reached by crossing back fewer than U letters, and there are fewer than 2^{U+1} words of this length. At all other dates with a positive gap (4.4) holds. Count the exceptional dates with the proof of Lemma 5.1.

- Lengths ≥ 6: the length never decreases, and by (5.3) it increases at least at every second step. So there are at most 2(U − 5) + 2 such dates.
- A step from 5 to 4 needs the word 11211, which is only possible at the first date. Remove this date.
- Length 3 never grows, and the lengths 1 and 2 take at most three dates together. After removing these, length 4 can only be left, to 3 or 5, and not be entered again. Length 5 can only be left upwards. So each of the lengths 3, 4, 5 occupies one interval of dates. Remove the last date of each. Then all words that remain have exactly two 2s.
- On the intervals of length 3 and 5 remove one more last date. Then the word determines the colour and the next word by the table. There are at most six words, so after at most six dates word and colour are periodic with period at most 6.
- On the interval of length 4 the words 1212 and 2121 can occur only at the last remaining date, and 2112 only at the last two. Remove at most three dates. Then every step is one of (5.2).

Altogether at most (2U − 8) + 1 + 3 + 3 + 2·7 + 3 < 2U + 40 dates are removed.

(iv) The place in the period determines the gap word and the next n colours. By the proof of Lemma 5.2 these determine the first n digits of C(A_d), and by crossing those of the at most four cuts inside the gap. There are at most 6 places in the period. ∎

### 8.3 First occurrences with decreasing precision

Use the tracks of Lemma 8.2. Let a ≥ 3 and a ≤ T ≤ m, and restrict the tracks to the dates a ≤ d ≤ T. Assume |G_{d−1}|, |G_{d+1}| > U for these d. Let Q > T be an integer with Q ≤ h − T − 1, and put n_d = Q − d. A track is *active* at the date d if one of the three cuts inside its gap is fresh at precision n_d. Let D be the number of pairs (track, date) with an active track, and S the sum of the first dates of all nonempty restricted tracks.

**Lemma 8.3.** (i) The active dates of a track form an initial interval of its dates, possibly empty.

(ii) Write V^i_d = C(B^i_d) for the track i. For any infinite string v there are at most 27 active pairs (i, d) with V^i_d ≡ v to n_d digits.

(iii) For an active pair (i, d) let x_d be the least cut ≥ 2 with C(x_d) ≡ V^i_d to n_d digits, e_d its generation and f_d = min(e_d, d). On the active dates of the track i

 x_{d+1} ≤ λ(x_d), f_{d+1} ≤ f_d + 1,

and the sum of all downward steps of f, over all tracks, is at most D + S. If f_d ≥ a, then one of the following holds: x_d lies inside the gap of a track at the date f_d, and this track is active there; x_d lies inside another positive gap at the date f_d; or V^i_d agrees in n_d digits with C(0) or C(1).

*Proof.* (i) Let x run through the three cuts inside the gap at the date d. The cuts P(x)−1, P(x), P(x)+1 together contain all cuts inside the gap at the date d+1: the triples of neighbouring x meet or touch, the first starts at or before A_{d+1} + 1, because P(A_d+1) − 1 ≤ P(A_d) + 1, and the last ends at or after B_{d+1}. If x has an earlier cut x′ ≥ 2 with the same n_d digits, then the corresponding neighbour of P(x′) is ≥ 2, is earlier than that of P(x), and has the same n_d − 1 = n_{d+1} digits. So if a cut inside the next gap is fresh at precision n_{d+1}, its parent x is fresh at precision n_d.

(ii) Select one fresh cut for each active pair. There are three possible gap words and three offsets. Fix one of the nine combinations. Then the first n_d digits of the selected cut are determined by v, by crossing back from B^i_d. At one date there is at most one such fresh cut, and it lies in one gap only, because positive gaps of different pairs are separated by the chosen blocks. The gaps at the date d lie in [N_{d−1}, N_{d+2}). If two dates differ by at least 3, the selected cut of the earlier date is earlier in K, and both agree with v to the smaller precision, that of the later date. So the later cut is not fresh. Hence at most three dates occur, and there are at most 9·3 pairs.

(iii) We have x_d ≥ 2, so λ(x_d) ≥ 2, and C(λ(x_d)) ≡ V^i_{d+1} to n_d − 1 digits. This is the first inequality. It gives e_{d+1} ≤ e_d + 1, and then the second. On the active dates of one track f starts at most at the first date, rises by at most one in each step and is ≥ 0. This gives the bound D + S. Now let f_d ≥ a. The cut x_d is fresh at precision n_d, hence at precision n_{f_d} ≥ n_d. If f_d = e_d, then x_d lies in G_{f_d}. If not, then f_d = d < e_d, and x_d ≤ B^i_d < N_{d+2}, so x_d lies in G_{d+1}, but not after B^i_d, the start of a maximal match. In both cases, by Lemma 8.2(ii) and its proof, x_d lies in a maximal match at the date f_d or strictly inside a positive gap. In a maximal match there is an earlier cut with the same h − f_d − 1 ≥ n_d digits. Since x_d is fresh, this is the cut 0 or 1. ∎

### 8.4 Counting

**Lemma 8.4.** In the situation of Section 8.3 let there be at most J tracks. Let F be at least the number of cuts that are first at precision Q and lie in [2, N_a) or strictly inside a positive gap other than a track at some date in [a, T]. Then for every integer H ≥ 2

 D ≤ 28 [ 27(F+2) + 6J² + (6J/H)(2D + S) + 5292·H(2H+1)·2^{2H} ]. (8.1)

*Proof.* For each active pair (i, d) look at x_d.

*No track receives x_d.* If V^i_d agrees in n_d digits with C(0) or C(1), then (i, d) is one of at most 2·27 pairs by Lemma 8.3(ii). Otherwise x_d is first at precision n_d, hence at precision Q. If f_d < a, then f_d = e_d and x_d < N_a. If f_d ≥ a, then x_d lies inside another positive gap. So x_d is one of at most F cuts, and each one, with v = C(x_d), belongs to at most 27 pairs. Together these are at most 27(F+2) pairs.

*Comparisons.* In all other cases x_d = A^j_{f_d} + r for a track j and r ∈ {1, 2, 3}. Call (j, r) the label of (i, d); there are at most 3J labels. Divide the active dates of each track i into blocks of H dates, the last one possibly shorter. There are at most D/H + J blocks. In each block look for the next date d + k, k ≥ 2, with the same label, with the smallest possible k. As in Lemma 6.2 at most 6J dates of a block have none. This costs at most 6J(D/H + J) pairs. Put l = f_{d+k} − f_d ≤ k. For a fixed label the chosen k leads to the next or the next but one occurrence, so each step of dates is covered at most twice for each label, hence at most 6J times. So at most 6J(D+S)/H comparisons have l < −H.

*Unequal advance, −H ≤ l < k.* Put s = max(0, −l), and let Z be C(A^j_{f_d}) if l ≥ 0 and C(A^j_{f_d+l}) if l < 0. With the words w, w′ of length at most 3 that lead from A^j to the two cuts,

 V^i_d ≡ g_w 𝓡^s(Z) to n_d digits, 𝓛^k g_w 𝓡^s(Z) ≡ g_{w′} 𝓡^{l+s}(Z) to n_d − k digits. (8.2)

Fix k, l, w, w′ and the first k+s ≤ 2H digits of Z. We claim that all V^i_d of this kind are, to their precisions n_d, beginnings of one string. Take two of them, with Z, Z′, and let n be the smaller of the two n_d. Let Z, Z′ agree in exactly t digits, t ≥ k+s, and suppose t < n+s. Then the left sides of the second relation agree in exactly t−k−s < n−k digits. The right sides agree in t−l−s > t−k−s digits. By (8.2) the left sides then agree in at least min(n−k, t−l−s) > t−k−s digits, a contradiction. So t ≥ n+s, and g_w𝓡^s(Z), g_w𝓡^s(Z′) agree in n digits. This proves the claim. By Lemma 8.3(ii) each choice belongs to at most 27 pairs. There are at most H values of k, 2H+1 values of l, 14² pairs of words and 2^{2H} beginnings, and 27·14² = 5292.

*Equal advance, l = k.* Let E be the sum of the four bounds so far, the bracket in (8.1). For the other active pairs f_{d+k} = f_d + k, and x_{d+k} ≤ λ^k(x_d). The argument on the offset in Section 6 applies and gives r = 3, the colour 1 for the receiving track j at the date f_d, and the colour 2 for the track i at the date d. By Lemma 8.3(iii) the pair (j, f_d) is active. Its colour is 1, so it is not one of these other pairs. Hence it is one of the at most E exceptional pairs. It determines x_d = A^j_{f_d} + 3, and by Lemma 8.3(ii) x_d belongs to at most 27 pairs. So D ≤ E + 27E. ∎

### 8.5 The choice of the horizon

Let z_h ≤ B, h ≥ 2^(10⁸B), and suppose that K is not morphic. Use Lemma 8.2 for one parse of G_h and put

 J = 48B, U = 20J = 960B, a = 10U, H = 10⁴J, R = 10⁶J, T_i = 2^{5H+i} for 0 ≤ i < R.

We have 5H + R + 3 < 10⁸B, so 8T_i ≤ h for all i. There are at most J tracks and at most 2J periodic portions. By (2.1), N_i ≥ 2 + (4/3)^{i−1} for i ≥ 1 and |G_i| ≥ ⌊N_i/3⌋, so all generations from a − 1 on are longer than U.

*Choice of T.* For each track that meets [a, m] let s be its first date there. For each periodic portion let b be its last date. These numbers are fixed before T is chosen. Put

 A(T) = Σ_{s≤T} s + 4Σ_{b<3T} b.

In the sum of A(T_i)/T_i over i, one s contributes at most 2 and one b at most 4·3·2 = 24, by geometric series. So the whole sum is at most 2J + 24·2J = 50J, and for some T = T_i

 A(T) ≤ 50JT/R = 5·10⁻⁵T. (8.3)

Take this T and Q = 2T. Then Q ≤ h − T − 1 and 3T ≤ m. So Sections 8.3 and 8.4 apply, and S ≤ A(T).

*The number F.* We can take

 F = 2 + 7Ba + J(2U+40)U + 2^{U+1} + 48J + A(T).

The cuts in [2, N_a) that are first at precision Q number at most 7Ba by (1.1), because h − d ≥ Q for d < a. The next two terms count the cuts at exceptional dates and, by Lemma 8.2(iii), the portions with source 0. A periodic portion with b ≥ 3T continues for at least 2T = Q dates after every date d ≤ T, so by Lemma 8.2(iv) it gives at most 24 first cuts at precision Q. A periodic portion with b < 3T has at most b dates and at most 4b cuts. All terms before A(T) together are less than 2^{2U}. With T ≥ 2^{5H} and (8.3) we get F ≤ 6·10⁻⁵T.

*Many first occurrences.* Consider the first T digits of the columns of the cuts 2 ≤ x < N_{T+1}. We claim that at least T/2 − 2 of these cuts are first at precision T. If at least T different strings occur, then at least T − 2 cuts are first. Otherwise let d = 1, 3, 5, …, T−1. For each such d condition 2 of Lemma 8.1 holds with k = T, since |X_T| < T. As K is not morphic, condition 1 fails. So there is a cut in [N_d, N_{d+2}) whose first T digits occur at no cut from 2 to N_d − 1, and the earliest such cut is fresh at precision T. This gives T/2 different fresh cuts. At most two of them repeat the digits of the cut 0 or 1.

These cuts are also first at precision Q = 2T. At most F of them lie before N_a or inside positive gaps that are not tracks. By Lemma 8.2(ii) all others lie inside the gap of a track at their own date d ∈ [a, T]. There they are fresh at precision n_d = 2T − d ≥ T, so the track is active. Each active pair has at most three cuts, so

 D ≥ (T/2 − 2 − F)/3 > T/7.

*Contradiction.* In (8.1) the coefficient of D on the right is 28·12J/H = 0.0336. The term with F is at most 756·6·10⁻⁵T < 0.0454T, and the term with S at most (168J/H)·5·10⁻⁵T < 10⁻⁵T. The remaining terms, 28(54 + 6J² + 5292H(2H+1)2^{2H}), are less than 2^{3H} < T/1000, since H = 10⁴J ≥ 480000. So D < 0.034D + 0.05T, hence D < T/7. This contradiction proves that K is morphic.

*The lower bounds.* Let K be not morphic. With B = z_h the first part gives h < 2^(10⁸z_h), that is z_h > 10⁻⁸log₂h, for every h ≥ 1. Let N_k ≤ N < N_{k+1}. By (3.1)

 z(N) ≥ Σ_{1≤d<k} z_d − k − 1 ≥ 10⁻⁸ log₂((k−1)!) − k − 1 = 10⁻⁸ k log₂k − O(k),

and k > log₂N − 2. This proves Theorem B. ∎

*On the size of the constants.* The bound for z(N) beats the trivial loss k+1 only when log₂k is larger than about 10⁸. So the second statement is asymptotic, and it is empty for every N that can be written down. We made no effort to improve the constant 10⁸.

## 9. Earlier work

*Phrase counts.* The number of phrases is the complexity of Lempel and Ziv, here in the form with overlapping copies. Constantinescu and Ilie [CI] determined its growth for fixed points of substitutions without empty images: bounded for eventually periodic words, of order log N if the iterates grow exponentially, and of order N^{1/k} if they grow polynomially of degree k ≥ 2. We know their theorem from the account in [Ko, Theorem G.2] and have not seen the original. Proposition D is contained in it in substance; we give a proof because the one above is short. The direction from few phrases to a substitution is false in general, as the examples in Section 1.3 show. Characteristic Sturmian words are a known family of this kind: they all have O(log N) phrases, and they are morphic only for quadratic slopes [Ko, Section G.3]. (That section bounds the size of the smallest straight-line program. The number of phrases is at most this size.) *String attractors* and other measures of repetition were studied for fixed points and for automatic words in [RRS] and [SS]. There, too, the results go from rules to short descriptions. We found no statement that characterizes morphic words, or the words equal to their own run lengths, by a number of phrases, an attractor or a macro scheme. [St] counts the words of small complexity with a lemma of Lempel–Ziv type; its subject is different.

*The Kolakoski sequence.* That morphicity of K is the same as finiteness of the set of columns, and the same as a *parity lock*, is in [PL]; the substitution used there is that of Cassaigne and Henry [CH], who relate the morphicity of K to its set of factors under a recurrence hypothesis. We do not use [PL] in a proof. By [PL, Theorem D] a K that is not morphic has more than n log₂n − 2.028n factors of each length n. Counts of factors and counts of phrases are related, since a factor that occurs for the first time lies across a phrase border, but neither result follows from the other, because one needs to know how late the factors appear. The embedding of smooth words in Section 7 is in the style of our note [OM].

**Search.** *Searched:* Lempel–Ziv complexity (LZ76, LZ77), number of phrases or factors in a parse, copied phrases, string attractor, macro scheme and bidirectional parse, grammar compression and L-systems, substring complexity δ, repetitiveness measure, "logarithmic complexity implies morphic", finitely many parity columns, each alone and with "Kolakoski", "morphic", "automatic" or "run-length"; the web, arXiv, recent preprint listings, and all notes of this repository. *Found:* the works named above; no earlier form of Theorem A or Theorem B. This does not prove that none exists.

## 10. Checks

`check.sh` runs `code/check.py` (Python 3, standard library, a few seconds) and compares the output with `expected/`. It prints the table of Section 5 and the table of offsets of Section 6, generated from the definitions, and verifies the statements of Lemma 5.1 on them. As a test only, it also compares the rules (2.2), (2.3), the loss of at most three letters in Lemma 4.1 and the inequality (1.1) with the first letters of K, and prints z_h for h ≤ 24. No proof uses these tests.

## References

- [CH] J. Cassaigne, R. Henry, *The complexity of smooth words over binary alphabets*, arXiv:2603.10733 (preprint).
- [CI] S. Constantinescu, L. Ilie, *The Lempel–Ziv complexity of fixed points of morphisms*, SIAM J. Discrete Math. 21 (2007); conference version in Lecture Notes in Comput. Sci., 2006. Not opened; quoted from [Ko].
- [Ko] V. Kosoy, *Stringological sequence prediction I: efficient algorithms for predicting highly repetitive sequences*, arXiv:2603.26852 (preprint), Appendix G.
- [OM] J. Paglino, *Omission markers*, this repository, [structure/omission-markers](../../structure/omission-markers/NOTE.md).
- [PL] J. Paglino, *Parity lock is equivalent to morphicity for the Kolakoski word*, this repository, [structure/parity-lock-morphicity](../../structure/parity-lock-morphicity/NOTE.md).
- [RRS] A. Restivo, G. Romana, M. Sciortino, *String attractors and infinite words*, arXiv:2206.00376.
- [SS] L. Schaeffer, J. Shallit, *String attractors for automatic sequences*, arXiv:2012.06840.
- [St] N. Stucky-Mack, *Counting words of polynomially bounded complexity*, arXiv:2611.35538 (preprint). Abstract read only.
