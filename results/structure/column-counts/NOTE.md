# What the parity columns of a stretch say about its images, and how often one column can come back

**Author:** Johnny Paglino

*Version 1 (28 December 2026).*

**Abstract.** The *column* of a cut x of the Kolakoski sequence K lists the parities of x, P(x), P²(x), …, where P(x) is the sum of the first x letters. Take a stretch of K and count how often each column of k digits stands in it, without looking at the letters. Do the same in the image of the stretch, with k−1 digits. We show two things. (1) These two tables, with the two end columns of the stretch, determine exactly by how much the 2s lead over the 1s in the images 2, 3, …, k of the stretch, even inside each class of the remaining digits. This rewrites the lead in terms of other counts and gives no bound for it. The tables determine the length of the image j modulo 2^{k−j+1}·3^{j−2}, and for words over {1,2} in general not modulo any number that does not divide this one. For each r with 1 ≤ r ≤ k−1 there is a linear estimate of the letter counts of the stretch from the same tables, with a total error of at most 3·(2/3)^{r+1} times the length of the image r+2. This is of use only if the images grow more slowly than by the factor 3/2 per step; for balanced images it is worse than no estimate at all. (2) On any stretch the commonest k-digit column stands at most 3(e+1) times, where e is the number of places whose letter is not the usual one for their column. Part (1) holds for every finite word over {1,2} and part (2) for every such word without cubes. So both hold for all smooth words over {1,2}, not only for K, and **neither says anything about the share of the 2s in K or about missing words by itself.**

**Status.** All proofs are by hand. (2) uses Carpi's theorem that smooth words contain no cubes; we know it at second hand. One AI reader went through the proofs of Theorems 1, 3 and 4 line by line and found no gap; a second AI reader redid Theorem 4. One independent blind AI referee then rebuilt every proof in the present text, found no false step and asked for nine repairs, which are applied. They concern the abstract, credits, a warning after Theorem 3 and wording, and have not been read again. The finite statements were also tested by short programs on small words; no proof depends on them.

**Disclosure.** These results were discovered with AI research tools, directed by the author.

---

## 1. Setting

**Images and columns.** Let W = W₁…W_n be a finite word over {1,2} and c ∈ {0,1}^k a string of k ≥ 1 digits, the *start column*. We read W from left to right. Before the first letter the column is c. Crossing the letter a changes the column by the map T_a, where

  T_a(e, z) = (1−e, T_{1+e}^a z),  e ∈ {0,1}, z ∈ {0,1}^{k−1},                (1.1)

and T_a does nothing to the empty string. So the first digit flips, and the tail is moved by a crossings of the letter 1+e. By induction on k, T_a is a bijection of {0,1}^k. Its first i digits depend only on the first i digits of the argument.

The *image* of (W, c) is the pair (W′, c′). Here W′ is obtained from W by replacing each letter W_i, standing after the column (e, z), by W_i copies of the letter 1+e, and c′ is c without its first digit. As the first digit flips at each letter, W′ has W₁, W₂, … as run lengths and its letters alternate from run to run. By (1.1) the column of W′ before the copies of W_i is z. The j-th image is defined for j ≤ k. It has columns of k−j digits. W is the image 0.

**The case of K.** Let K = 1221121221… be the sequence over {1,2} that begins with 1 and equals its own run lengths, and P(x) = K₁+…+K_x. The *cut* x is the place after x letters. The run of K that begins at the cut P(x) has length K_{x+1} and the letter 1 + (x mod 2). Let c(x) = (x, P(x), P²(x), …, P^{k−1}(x)) mod 2. Crossing K_{x+1} flips x mod 2 and crosses, one level down, K_{x+1} copies of 1 + (x mod 2). So c(x+1) = T_a c(x) with a = K_{x+1}. If W = K(s, t] = K_{s+1}…K_t is read from c(s), its j-th image is K(P^j(s), P^j(t)] with its true columns. We put ℓ_j = P^j(t) − P^j(s).

**Smooth words.** A word over {1,2} is smooth if all its successive derivatives (run lengths, short end runs left out) are over {1,2}. All finite parts of K are smooth. The same rule (1.1) describes the columns of any two-sided word over {1,2} together with its images, for any choice of the first colours. So all statements below hold for all smooth words, read from any start column.

**Counts.** A site of W is a letter with the cut before it. For a column (e, z), z ∈ {0,1}^{k−1}, let

- n_e(z) = number of sites of W with the column (e, z) before them,
- n′_e(z) = the same with the column *behind* the site.

The table n′ comes from n by adding 1 at the end column of W and subtracting 1 at the start column. Let m(z) be the number of sites of the first image W′ with the column z before them. **The data are n, the two end columns, and m.** No letter is counted in them.

The *typed* counts, which we do not assume to be known, are

- u_e(z) = number of sites of W with column (e, z) and the letter 2,
- r_e(z) = number of sites of W′ with column z and the letter 1+e.

**Transitivity.** The group generated by T₁ and T₂ acts transitively on {0,1}^i for every i ≥ 0 [Sh2, Theorem 2.3], [WF, §5]. *Proof.* Let i ≥ 1. By (1.1), T₁^{−1}T₂(e, z) = (e, T_{1+e}z). So R = T₁^{−1}T₂ acts on the strings (0, z) by T₁ on the tail. And T₁RT₁^{−1} acts on them by T₂ on the tail: T₁^{−1}(0, z) = (1, T₂^{−1}z), R gives (1, z), and T₁ gives (0, T₂z). By induction the strings with first digit 0 lie in one orbit. T₁ exchanges the two first digits. ∎

## 2. Two tables without letters

> **Theorem 1.** Let k ≥ 2 and let W be a finite word over {1,2} read from a start column of k digits.
> - (a) The data determine the typed counts u_e(z), r_e(z) up to one integer c: any two solutions differ by adding −c to u₀(z) and r₀(z) and c to u₁(z) and r₁(z), with the same c for all z ∈ {0,1}^{k−1}.
> - (b) For every 2 ≤ j ≤ k and every string y of k−j digits, the data determine, by an integer linear map, the number of 2s minus the number of 1s among the sites of the j-th image with the column y. In particular they determine #2 − #1 in each image j = 2, …, k.
> - (c) They determine the length of the j-th image modulo 2^{k−j+1}·3^{j−2}.

For K and W = K(s, t] this says: the k-digit column counts of the stretch and the (k−1)-digit column counts of K(P(s), P(t)] give the lead of the 2s in K(P^j(s), P^j(t)] for j = 2, …, k.

*Proof.* **Two counting identities.** Put g = T_{1+e}, acting on k−1 digits. A site with the column (e, y) and the letter a has the column (1−e, g^a y) behind it. This is (1−e, gz) if a = 1 and y = z, or if a = 2 and y = g^{−1}z. So n′_{1−e}(gz) = (n_e(z) − u_e(z)) + u_e(g^{−1}z), that is

  u_e(z) − u_e(g^{−1}z) = n_e(z) − n′_{1−e}(gz).                (2.1)

A site of W′ with the letter 1+e comes from a site of W with first digit e. It is the first child of a site with the column (e, z), or the second child of a letter 2 with the column (e, g^{−1}z), because the first child is a letter 1+e and moves the column by g. So r_e(z) = n_e(z) + u_e(g^{−1}z), and with (2.1)

  r_e(z) = n′_{1−e}(gz) + u_e(z).                (2.2)

As m = r₀ + r₁, we know the sum

  S(z) := u₀(z) + u₁(z) = m(z) − n′₁(T₁z) − n′₀(T₂z).                (2.3)

**(a)** By (2.1) with e = 1 we know u₁(z) − u₁(T₂^{−1}z) for all z. By (2.1) with e = 0 we know u₀(z) − u₀(T₁^{−1}z), and with (2.3) also u₁(z) − u₁(T₁^{−1}z). By transitivity every z is joined to the string 0^{k−1} by a path of steps T₁^{±1}, T₂^{±1}. So the data determine u₁(z) − u₁(0^{k−1}) for every z. Hence two solutions u₁ differ by a constant c, and by (2.3) the solutions u₀ differ by −c. By (2.2) the same holds for r₁ and r₀. The solution with u₁(0^{k−1}) = 0 is an integer linear function of the data.

**(b), (c)** Let r^{(j)}_e(y) be the number of sites of the j-th image with the column y (k−j digits) and the letter 1+e. So r^{(1)} = r. The counting for (2.2), in the form "first children plus second children of doubles", gives for 1 ≤ j < k

  r^{(j+1)}_e(y) = r^{(j)}_0(e, y) + r^{(j)}_1(e, y) + r^{(j)}_1(e, g^{−1}y),  g = T_{1+e}.                (2.4)

This is linear and holds for formal integer tables as well. Change the solution by c. Then r^{(1)}₀ changes by −c everywhere and r^{(1)}₁ by +c. In (2.4) with j = 1 the first two terms change by 0 together and the third by c. So r^{(2)}_e(y) changes by c for both e and all y. If all entries of r^{(j)} change by the same number δ, then all entries of r^{(j+1)} change by 3δ. So for 2 ≤ j ≤ k all entries of r^{(j)} change by 3^{j−2}c. The difference r^{(j)}₁(y) − r^{(j)}₀(y) does not change. This is (b). The j-th image has 2·2^{k−j} entries in its table, so its length changes by 2^{k−j+1}3^{j−2}c. This is (c). ∎

**The case k = 2, and a check.** Here z is one digit, T₁ and T₂ both flip it, and (2.1) to (2.4) give

  (#2 − #1 in the second image) = m(1) − m(0) + n₁(1) − n′₀(1).                (2.5)

Take K = 1221121221…, s = 0, t = 3. The cuts 0, 1, 2 have the columns (0,0), (1,1), (0,1). The cut 3 has (1,1), since P(3) = 5. So n₁(1) = 1 and n′₀(1) = 1. The first image is K₁…K₅, with the cuts 0 to 4, so m(1) = 2, m(0) = 3. The formula gives −1. The second image is K₁…K₇ = 1221121, with three 2s and four 1s. ✓

> **Remark 2 (the integer c is really free).** For every k ≥ 2 there are two finite words over {1,2} with the same start column, the same end column and the same tables n and m, whose j-th images have lengths that differ by exactly 2^{k−j+1}·3^{j−2}, for every j with 2 ≤ j ≤ k.

*Proof.* Let Γ be the directed graph on {0,1}^k with an edge from x to T_a x for a = 1, 2. A word read from a start column is a walk in Γ. Every vertex has two edges out and, as T₁ and T₂ are bijections, two edges in. For the first flow f let each edge have the multiplicity 2. For the second flow f′ change the multiplicities: at the columns (1, z) the letter 2 gets 3 and the letter 1 gets 1, and at the columns (0, z) the letter 2 gets 1 and the letter 1 gets 3. By (2.1), with u_e constant in z, the number of arrivals at each vertex is still 4. So both flows are balanced and positive on every edge. Γ is connected as an undirected graph by transitivity, and a balanced connected directed graph has a closed Euler walk from each of its vertices. Take both walks from the same vertex. They have the same n, and n′ = n. By (2.2) the table m = r₀ + r₁ is the same. The number c is 1, so by the proof of (c) the j-th lengths differ by 2^{k−j+1}·3^{j−2}. ∎

These words are not claimed to be smooth or to occur in K.

## 3. The letters themselves, with a controlled error

If one column is absent from the stretch, the number c is fixed. More generally a rare beginning of columns fixes it nearly. For e ∈ {0,1} and a string v of r digits let n(ev) be the number of sites of W whose column begins with e, v.

By the *typed tables* we mean the six tables u₀, u₁, n₀ − u₀, n₁ − u₁, r₀, r₁: the counts of 2s and of 1s per column in W, and the counts per column and letter in W′. By the *error* of an estimate of them we mean the sum of the absolute errors of all entries of the six tables.

> **Theorem 3.** Let r ≥ 1, k ≥ r+1, and let W be a finite word over {1,2} read from a start column of k digits.
> - (a) For each (e, v), v of r digits, there is an integer linear map from the data (n, n′, m) to typed tables, which does not depend on W, whose error is at most 6·2^r·n(ev). In particular, if no column of W begins with e, v, the map gives the typed tables exactly.
> - (b) There is one linear map, with rational coefficients, which does not depend on W, whose error is at most 3·(2/3)^{r+1}·ℓ_{r+2}, where ℓ_{r+2} is the length of the (r+2)-th image of W.
> - (c) If the three tables n, n′, m are given with errors of total absolute size ε, the outputs of all these maps change by at most 32·2^r·ε.

The length ℓ_{r+2} is the letter sum of the (r+1)-th image, so it is defined for k ≥ r+1. For K and W = K(s, t] it is P^{r+2}(t) − P^{r+2}(s). Compare with the size of the tables: as ℓ_{j+1} ≤ 2ℓ_j, and ℓ_{j+1} is about (3/2)ℓ_j when the image j is balanced, the bound in (b) is of the order (2/3)^{r+1}(3/2)^{r+2}ℓ₀, which is no gain, when all images are balanced. The six tables together have the size ℓ₀ + ℓ₁, so for balanced images the bound is larger than the tables themselves. It is a gain only if ℓ_{r+2} is much smaller than (3/2)^{r+2}·ℓ₀, that is, if the images grow more slowly than by the factor 3/2 over many steps. We do not know that this happens in K.

The estimates in (a) and (b) are tables of numbers which may be negative and need not satisfy (2.1). The exact lead of Theorem 1(b) is to be computed from an exact solution of (2.1) to (2.3), not from these estimates.

> **Corollary.** Suppose that K omits some smooth word (it is not known whether it does). Then there is an r such that for every k ≥ r+1 the typed tables of every stretch of K are given exactly by one integer linear map of the data (n, n′, m), which multiplies errors by at most 32·2^r, whatever k is.

*Proof.* If K omits a smooth word, then there are r ≥ 1, a letter 1+e and a string v of r digits such that no cut y of K has at the same time the column v (in r digits) and the letter K_{y+1} = 1+e behind it [OM, Corollary 0.3]. Then no column of K begins with e, v: at a cut x with this column the cut y = P(x) would have the column v and the letter 1+e behind it. Use (a) and (c). ∎

*Proof of (a).* Fix e and v. On the undirected graph on {0,1}^r with the edges p — T_a p, a = 1, 2, choose for every string p a path without repeated vertices from p to v. This is possible by transitivity. Lift it to {0,1}^{k−1}: apply the same steps T_a^{±1} to a string pw. As the first r digits move by themselves, the lifted path ends at some string vw′, and for fixed p the map w ↦ w′ is a bijection.
Define the estimate û as follows. On the strings vw put û_e(vw) = 0 and û_{1−e}(vw) = S(vw), with S from (2.3). For z = pw, follow the lifted path from z to vw′ and compute û₁(z) from û₁(vw′) with the known differences of u₁ along the steps, see the proof of Theorem 1(a). Put û₀ = S − û₁. Compute the other four tables from û₀, û₁ and n, n′, by n_e − û_e and (2.2). All this is integer linear in the data.
*Error.* At vw′ the true value of u_e is u_e(vw′), and the estimate is 0. The estimate of u_{1−e} is wrong by the same amount with the other sign. The differences along the path are exact. So |û₁(z) − u₁(z)| = |û₀(z) − u₀(z)| = u_e(vw′). For each of the 2^r strings p, the sum over w is Σ_{w′} u_e(vw′) ≤ n(ev). So û₀ and û₁ each have the error at most 2^r·n(ev). The other four tables have the same errors entry by entry, up to a permutation of the entries. Together this is at most 6·2^r·n(ev). ∎

*Proof of (b).* For a letter a and a string x of digits let L_h(a, x) be the length of the h-th image of the one-letter word a read from x. It depends only on the first h−1 digits of x, because the last colour does not change the length. So L_{r+2}(1, ev) is defined.

*The mean.* The claim is

  Σ_{x ∈ {0,1}^{h−1}} L_h(1, x) = 3^{h−1}  for h ≥ 1.                (3.1)

More generally, let V be a word over {1,2} with letter sum σ(V), read from a column with h−1 independent fair digits. Then the h-th image has the mean length (3/2)^{h−1}σ(V). For h = 1 the length is σ(V). For h > 1 let V₀, V₁ be the first images for the first digit 0 and 1. They have the same length σ(V), and they arise from each other by exchanging 1 and 2. So σ(V₀) + σ(V₁) = 3σ(V), and the mean of σ(V_i) is (3/2)σ(V). The remaining digits are fair and independent of the first one. Use induction for V₀ and V₁. For V = 1 this gives (3.1), since there are 2^{h−1} strings.

So the numbers p(ev) = L_{r+2}(1, ev)/3^{r+1} are positive and have the sum 1. Take the average of the maps in (a) with the weights p(ev). It is linear. Its error is at most

  Σ_{ev} p(ev)·6·2^r·n(ev) = 6·2^r·3^{−(r+1)} · Σ_{ev} n(ev)·L_{r+2}(1, ev).

The (r+2)-th image of W is the union of the (r+2)-th images of its letters. The image of a letter 2 read from x begins with the image of a letter 1 read from x, since the first image of 2 begins with the first image of 1. So a site with a column beginning with ev has an image of length at least L_{r+2}(1, ev), and the last sum is at most ℓ_{r+2}. This gives the bound 3·(2/3)^{r+1}·ℓ_{r+2}. ∎

*Proof of (c).* The maps are linear, so it is enough to bound the output for data (n, n′, m) of total absolute size ε. Let d₁(z), d₂(z) stand for the computed values of u₁(z) − u₁(T_a^{−1}z), a = 1, 2. By (2.1), Σ_z |d₂(z)| ≤ ε. By (2.3), Σ_z |S(z)| ≤ ε. And d₁(z) = S(z) − S(T₁^{−1}z) − (n₀(z) − n′₁(T₁z)), so Σ_z |d₁(z)| ≤ 3ε.
Fix a starting string p. Its path uses each edge of the graph on {0,1}^r at most once. For fixed step, the lifted path is a bijection in w. So each of the numbers d₁(z), d₂(z) is used at most once, over all w. The end values are 0 or S(vw′). So Σ_w |û₁(pw)| ≤ 5ε. Sum over p: û₁ has size at most 5·2^r·ε, and û₀ = S − û₁ at most (5·2^r + 1)ε. The six tables together have at most three times these two sizes, plus the sizes of n and n′: at most (30·2^r + 3)ε + ε ≤ 32·2^r·ε. An average of such maps has the same bound. ∎

## 4. How often one column can come back

Here the letters are counted. For a word W over {1,2} read from a column of k digits let n(a, c) be the number of sites with the letter a and the column c before them. For each column c call the letter that stands more often behind it the *usual* letter of c; at a tie choose one. Let

  m = max_c [n(1, c) + n(2, c)],  e = Σ_c min(n(1, c), n(2, c)).

So m is the number of visits of the commonest column, and e is the number of places whose letter is not the usual one for their column.

> **Theorem 4.** Let W be a word over {1,2} that contains no cube uuu with u nonempty, read from any start column of k ≥ 1 digits. Then
>
>   m ≤ 3(e + 1).
>
> By Carpi's theorem [Ca] smooth words contain no cubes. So this holds for every smooth word W, in particular for every stretch K(s, t] of K with its true columns, and for every k.

*Proof.* Call a site *wrong* if its letter is not the usual one for its column. There are e wrong sites. Divide the sites of W into successive stretches, each of which ends with a wrong site or at the end of W. There are at most e+1 stretches, and in each of them all sites but perhaps the last one are right.
Consider one stretch, and let c₀, c₁, …, c_q be the columns before its sites. For i < q the site i is right, so its letter is f(c_i), where f(c) is the usual letter of c. So c_{i+1} = T_{f(c_i)}c_i = F(c_i), with the map F(c) = T_{f(c)}c, which is the same for the whole word W.
Suppose that a column c stands four times in the stretch, and let i₁ < i₂ < i₃ < i₄ be four successive visits. From i₁ on, the columns are c, F(c), F²(c), …, until the first return to c, and the same from i₂ and from i₃ on. So the three trips have the same length and pass the same columns. All sites i₁, …, i₄ − 1 are right, since they are not the last site of the stretch. So the letters on the three trips are the same word u. Then uuu occurs in W, a contradiction.
So every column stands at most three times in each stretch, and at most 3(e+1) times in W. ∎

> **Corollary 5.** On a stretch of N letters of K, or of any smooth word, every rule that guesses each letter from the k-digit column before it, by one fixed map from columns to letters, makes at least N/(3·2^k) − 1 mistakes.

*Proof.* The rule that guesses the usual letter makes the fewest mistakes, namely e. Some column stands at least N/2^k times. So N/2^k ≤ 3(e+1). ∎

**What this says.** Theorem 4 says something only for columns that stand often. For fixed k it gives a positive share of mistakes, but this share is only of the order 2^{−k}. If k grows with N so that no column stands more than three times, it says nothing.

## 5. Which words satisfy this, and what does not follow

- Theorems 1 and 3 hold for every finite word over {1,2} read from any column. They use only that a run has the length prescribed by a letter and that the colour of a run is the parity of its number. Theorem 4 needs in addition that the word has no cubes. So all statements hold for all smooth words over {1,2}. They are facts about K, but they do not distinguish K from other smooth words.
- Theorem 1 gives the exact lead of the 2s in later images from counts of columns. It gives no bound for this lead. It does not show that the 2s have a limit share, or that the share is 1/2.
- Nothing here answers the question whether K contains every smooth word. The corollary in Section 3 has a missing word as a hypothesis and gives no contradiction.
- For letters above 2, (2.1) and (2.2) change, since a letter then has more than two children. We make no claim there.

## 6. Older results near these

- **Columns as states.** That the letters act on the k-digit columns by bijections, and that a word is a walk on 2^k states, is known: Shen [Sh1, Propositions 2.4 and 3.1]. The transitivity is [Sh2, Theorem 2.3]. The parity columns also occur in Chvátal's work [Ch] and in [DC]. Conjecture 2.1 of [Sh2] says that each pair of a letter and a k-digit column has the density 2^{−k−1} in K. It is about the same counts as Theorem 4, but it is asymptotic and open.
- **The lead of the 2s from parity classes.** Hammam [Ha, Theorem 2] gave exact formulas, with explicit bounded corrections, for #2 − #1 up to P(n), P²(n) and P³(n) by counts of *letters* in classes of parities of j, P(j), P²(j). So the direct direction, from typed counts to the lead in later images, is his: explicitly for the first three levels, and in general form, with coefficients that are not written out, for every level [Ha, Corollary 3]. The first level is also in Bordellès and Cloitre [BC, Corollary 11]. What is different in Theorem 1 is that no letters are counted. We know [BC] from detailed notes and did not reopen it.
- **Parities that determine residues.** MacAulay [Ma, Section 3.1, equations (1)–(3)] shows for a word read from *all* start columns that the parities of the lengths of all images determine their letter sums modulo a power of 2. This is close in kind to Theorem 1(c). His data are different: all start columns of one word, and parities instead of counts per column. He obtains residues, not the exact lead.
- **No cubes.** Carpi [Ca], and for squares and cubes also Lepistö [Le]. We could not open these two papers. We quote the result from Sing's survey [Si, p. 10 and Table 1].
- *Search.* We searched our own files and notes and the web (27 December 2026, in English) for: counts without letters, bare tables, untyped counts; parity-class formulas for iterated sums; state counts of a transducer, inverse of the transfer matrix; coboundary and permutation automaton; majority letter, minority count, prediction of the next letter from the column; commonest column, largest class of a parity vector; visits of a column and cubes. We found the statement that the tables without letters suffice, the error bounds of Theorem 3 and the bound of Theorem 4 nowhere. This is a statement about our search and no claim of priority. As [Ca] and [Le] were not opened, a remark like Theorem 4 in them is not excluded.

## References

- [BC] O. Bordellès, B. Cloitre, *Bounds for the Kolakoski sequence*, J. Integer Seq. 14 (2011), Article 11.2.1.
- [Ca] A. Carpi, *On repeated factors in C^∞-words*, Inform. Process. Lett. 52 (1994), 289–294. (Not opened.)
- [Ch] V. Chvátal, *Notes on the Kolakoski sequence*, DIMACS Technical Report 93-84, 1993. (Not opened.)
- [DC] A. Della Corte, *Kolakoski sequence: links between recurrence, symmetry and limit density*, Open J. Discrete Appl. Math. 4 (2021), 29–44; [arXiv:2002.08306](https://arxiv.org/abs/2002.08306).
- [Ha] A. Hammam, *Some new formulas for the Kolakoski sequence A000002*, Turkish J. Anal. Number Theory 4(3) (2016), 54–59.
- [Le] A. Lepistö, *Repetitions in Kolakoski sequence*, in: Developments in Language Theory (Turku, 1993), World Scientific, 1994, 130–143. (Not opened.)
- [Ma] N. MacAulay, *Group theory of the Kolakoski sequence*, [arXiv:2605.14234](https://arxiv.org/abs/2605.14234) (preprint, 2026).
- [OM] J. Paglino, *If the Kolakoski sequence misses a phase type, every ergodic law or its derivative has a parity marker*, [structure/omission-markers](../omission-markers/NOTE.md).
- [Sh1] B. Shen, *The Kolakoski sequence and related questions about orbits*, [arXiv:1702.08156](https://arxiv.org/abs/1702.08156) (preprint, 2017).
- [Sh2] B. Shen, *A uniformness conjecture of the Kolakoski sequence, graph connectivity, and correlations*, [arXiv:1703.00180](https://arxiv.org/abs/1703.00180) (preprint, 2017).
- [Si] B. Sing, *More Kolakoski sequences*, [arXiv:1009.4061](https://arxiv.org/abs/1009.4061).
- [WF] J. Paglino, *Explicit bounds for the frequency of every word of length up to 38 in the Kolakoski sequence*, [density/word-frequencies](../../density/word-frequencies/NOTE.md).
