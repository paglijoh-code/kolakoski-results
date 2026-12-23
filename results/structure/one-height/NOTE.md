# One height controls the balance of all long smooth words

**Author:** Johnny Paglino

**Abstract.** Expand the letter 2 over {1,2} m times: each letter becomes a run of that length, the runs alternate, and the first letter of each new row is free. Let δ_m be the largest value of |#2−#1|/length among the 2^m words that arise. We prove that one height m bounds the balance of all long smooth words: for every m ≥ 3 and every smooth word u, |#2−#1| ≤ (7/3)·δ_m·|u| + 3·2^m. With two heights the constant is 1: |#2−#1| ≤ max(δ_m, δ_{m+1})·|u| + 2^m for m ≥ 2. So long smooth words are uniformly balanced if and only if liminf δ_m = 0, and then δ_m → 0. If they are not, δ_m stays above a positive constant at every height m ≥ 3. The height m = 2 must be excluded from the first bound, since δ₂ = 0. All statements are worst case over all smooth words. **Whether liminf δ_m = 0 is open. For the density of 2s in the Kolakoski sequence nothing unconditional follows, except a band much wider than the known one. Nothing follows for Dekking's conjecture that the sequence contains every smooth word.** The exact values of δ_m for m ≤ 25 give a certified density bound, but a weak one: about 30 times weaker than the best bound known for all smooth words.

**Status.** Theorems 1 and 2 and Corollaries 3 and 4 are proved by hand. Corollary 4 uses two lemmas of [LC]. The table in §6 is an exact computation. The remark at the end of §6 is computer-assisted, through [DB]. The certificate of [DB] was not rerun for this note.
- *Where the results come from.* An earlier, unpublished write-up passed from single heights to all long words, with three consecutive heights and the constant 3. A referee of that write-up proved the two-height bound with constant 1, gave the one-height bound with constant 5 with the last case analysis in outline, and saw that m = 2 must be excluded. The full case analysis is in §4. Two further readers proved one-height bounds independently, one by hand with constant 9 and one with a finite certificate and constant 47. The second of them also found the two-height bound and Corollary 3(a). The proof of Lemma 1 printed here and the argument on odd lengths in §5 are taken from the first.
- *What is new in this text.* The writer of this note rebuilt all proofs. The three cuttings in the proof of Theorem 2, Lemma 3 with its proof, the constant 7/3, and the remark at the end of §6 are the writer's. They were not in the write-ups that the earlier referees read, and were checked in the reading described next.
- *Reading of this text.* An independent blind AI referee read the whole note once, line by line, and rebuilt every proof in it, with most care Lemma 3, the constant 7/3 and the remark at the end of §6. The referee ran `check.sh` and `long.sh`, recomputed δ_m for m ≤ 16 and tested every step of §4.3 with a separate program. No step of a proof was found wrong. The repairs from that reading concern wording and labels; they were not read again.

**Disclosure.** These results were discovered with AI research tools, directed by the author. The proofs were checked by independent AI referees; see the status.

---

## 1. Setting and results

### 1.1 Words, rows, tiles

Words are over {1,2}. |w| is the length of w and disc(w) = #2−#1. The *bias* of w is disc(w)/|w|.

*Smooth words.* The derivative of a word is its sequence of run lengths, where an end run of length 1 is deleted. A word is *smooth* if all its iterated derivatives are words over {1,2}. Factors of smooth words are smooth [DB, Lemma 1]. Reversed words, and words with 1 and 2 exchanged, are smooth too. All factors of the Kolakoski sequence K are smooth. X is the set of two-sided sequences all of whose factors are smooth. We use two facts [DZO, §0.1]: every smooth word is a factor of some x ∈ X [MWW, Lemma 2.3], and the sequence of run lengths of a point of X is again in X.

*Expansions.* For i ∈ {1,2} let E_i(w) be the word whose runs have lengths w₁, w₂, … and alternate in letter, the first run having the letter i. The *n-fold expansion of w with first letters y* = y₁…y_n is

  ⟨w; y⟩ = E_{y_n}(…E_{y₁}(w)…).

Each letter has at most 2ⁿ letters below it. An *m-tile* is a word ⟨2; y⟩ with |y| = m. Tiles are smooth, since the derivative of E_i(w) is a factor of w. Put

  **δ_m = max{ |disc(t)|/|t| : t an m-tile }.**

*Rows.* Let x ∈ X. The row n levels above x is the n-fold sequence of run lengths, x^{(n)} ∈ X. Each letter of x^{(n)} has an n-fold expansion in x, and these words tile x. For a factor v of x^{(n)} let x[v] be the word below it. It is ⟨v; y⟩, where y₁, …, y_n are the first letters in the rows x^{(n−1)}, …, x^{(0)} at the cut to the left of v.

*Balance.* Let Δ_X be the limsup, as N → ∞, of the largest |disc(u)|/N over smooth words u of length N. *Uniform balance* means Δ_X = 0. (This is weaker than "balanced" in the sense of bounded discrepancy, which is false here by [RT, Theorem 1].) It is an open conjecture [CH, Remark 1.37]. It would imply that K has density ½ of 2s, because the prefixes of K are smooth words.

### 1.2 Results

> **Theorem 1 (two heights).** For every m ≥ 2 and every smooth word u,
>
>   |disc(u)| ≤ max(δ_m, δ_{m+1})·|u| + 2^m.
>
> So Δ_X ≤ max(δ_m, δ_{m+1}).

> **Theorem 2 (one height).** For every m ≥ 3 and every smooth word u,
>
>   |disc(u)| ≤ (7/3)·δ_m·|u| + 3·2^m.
>
> So Δ_X ≤ (7/3)·δ_m for every m ≥ 3.

> **Corollary 3.** (a) limsup δ_m = Δ_X.
> (b) These are equivalent: uniform balance; liminf δ_m = 0; lim δ_m = 0.
> (c) If uniform balance fails, then δ_m ≥ (3/7)·Δ_X > 0 at every height m ≥ 3.

**Why m = 2 is excluded in Theorem 2.** The 2-tiles are 12, 21, 1122 and 2211. So δ₂ = 0. With any constant in place of 7/3, the first form of Theorem 2 at m = 2 would say that all smooth words have bounded discrepancy. This is false: already the discrepancy of the prefixes of K is unbounded [RT, Theorem 1]. The second form would say Δ_X = 0. This is uniform balance itself. In Theorem 1 the height m = 2 is allowed, since δ₃ = 1/3. The height 2 is the only one with δ_m = 0 (§5).

For the next statement let r(w) be the bias of the (m+1)-tile with first letters w2, |w| = m, and let e_m be the maximum of |r(w)+r(w̄)| over |w| = m, where w̄ is w with 1 and 2 exchanged. So e_m compares the two sides of a cut; it is the e_m of [LC, §9].

> **Corollary 4 (three quiet levels).** There is a constant c such that for every m ≥ 3
>
>   Δ_X ≤ c·m·2^{√m}·(e_{m−1}+e_m+e_{m+1}).
>
> So uniform balance holds if liminf m·2^{√m}·(e_{m−1}+e_m+e_{m+1}) = 0.

[LC, Theorem 9] needs m·2^{√m}·e_m → 0 along all m. Here it is enough that the weighted sum over three consecutive levels tends to 0 along some sequence of heights m → ∞.

### 1.3 What is not said

- *Law.* There is no probability in this note. δ_m, e_m, Δ_X and all inequalities are **worst case**, over all smooth words and all first letters. A bound for all smooth words is applied to single words, such as the prefixes of K. So there is no change of law. The bounds quoted in §6 for K count letters in prefixes of K. This is a different and smaller class of words, and §6 keeps the two apart.
- *Open.* We do not know whether liminf δ_m = 0. By Corollary 3 this is uniform balance in other words. It is not an easier target. The gain is that the conjecture can be tested at one height at a time.
- *Keane's question and Dekking's conjecture.* For the density of 2s in K nothing unconditional follows, except bands wider than the known one (§6). Nothing at all follows for Dekking's conjecture.

## 2. Tools

**The words W_k.** Let W_k be the set of k-tiles. Three expansions of a 2 give

  2 → 11, 22;  11 → 12, 21; 22 → 1122, 2211;
  12 → 122, 211; 21 → 112, 221; 1122 → 121122, 212211; 2211 → 112212, 221121.

So

  W₂ = {12, 21, 1122, 2211}, W₃ = {112, 122, 211, 221, 121122, 212211, 112212, 221121}.

**Principle.** *Let k ≤ m, w ∈ W_k and |y| = m−k. Then ⟨w; y⟩ is an m-tile. So |disc⟨w; y⟩| ≤ δ_m·|⟨w; y⟩|.*

Indeed w = ⟨2; z⟩ with |z| = k, and ⟨w; y⟩ = ⟨2; zy⟩. Nothing is asked of y. So if w stands anywhere in the row x^{(m−k)}, then x[w] is an m-tile. It does not matter whether w comes from a 2 in the rows of x.

**Cuts.** Fix a cut in a row and the first letters y at this cut in the n rows below. Let v be the word that stands to the right of the cut. The word below v depends on v and y only. If v = v′v″, then ⟨v; y⟩ = ⟨v′; y⟩⟨v″; y′⟩, where y′ depends on v′ and y only. So we may also write a word v at the cut that does not stand there in the row. We call it *virtual*. The virtual word and the word of the row have the same expansions as far as their letters agree, and at the place where they first differ they have the same first letters.

**Lemma 1 (one 2 against three letters).** *Let w be a word of three letters other than 111. Then |⟨1; y⟩| ≤ |⟨2; y⟩| ≤ |⟨w; y⟩| for all n ≥ 0 and |y| = n.*

*Proof.* If v is a prefix of v′, then E_i(v) is a prefix of E_i(v′). For n ≥ 1, E_i(1) = i is a prefix of E_i(2) = ii. So ⟨1; y⟩ is a prefix of ⟨2; y⟩, and the first inequality holds; for n = 0 both lengths are 1.

If w begins with 2, the second inequality is clear. Let w ∈ {112, 121, 122} and use induction on n. For n = 0 it says 1 ≤ 3. Let n ≥ 1.
- *y₁ = 1.* The 2 becomes 11, and w becomes 1211, 1221 or 12211. These begin with 12. The first letters of 11 and 12 have the same word below them. For the second letters use the first inequality, at height n−1 and at the cut between them.
- *y₁ = 2.* The 2 becomes 22, and w becomes 2122, 2112 or 21122. Remove the common first letter 2. At the cut after it we have to compare a 2 with 122, 112 or 1122. For the first two this is the induction hypothesis, and 1122 begins with 112. ∎

This is [LC, Lemma 3].

**Reflection.** The reverse of E_i(w) is E_j(w reversed), where j is the last letter of E_i(w). So the reverse of x ∈ X is in X, its rows are the reversed rows of x, and the lengths and discrepancies of the words below single letters do not change. Every statement about words to the right of a cut gives one about words to the left of a cut.

## 3. Two heights: proof of Theorem 1

Let m ≥ 2, let u be a smooth word and x ∈ X a sequence that contains it. Let r₁…r_p be the letters of the row x^{(m−2)} whose expansions meet u. All of these expansions, except perhaps the first and the last, lie in u.

Read r₂…r_{p−1} from left to right and cut off words as follows. If the next two letters differ, cut off these two: 12 or 21. If they are equal, the third letter is different, because no row contains 111 or 222. Then cut off these three: 112 or 221. Stop when this is not possible. Then at most two letters are left.

The words 12 and 21 are in W₂, so the words below them are m-tiles. The words 112 and 221 are in W₃, so the words below them are (m+1)-tiles, by the Principle at height m+1. Together they contribute at most max(δ_m, δ_{m+1})·|u| to |disc(u)|. The letters r₁ and r_p and the at most two letters that are left contribute at most 4·2^{m−2} = 2^m. ∎

*A variant.* In the row m−1 levels above, every pair of letters is a tile: 11 and 22 are in W₁, and 12 and 21 are in W₂. Cutting this row into pairs leaves at most one letter over. This gives the same constant 1 with 3·2^{m−1} in place of 2^m, for every m ≥ 1.

## 4. One height: proof of Theorem 2

Let m ≥ 3, n = m−3 and δ = δ_m. Let x ∈ X and let r = x^{(n)}. For a word v at a given place of r let μ(v) = |x[v]| be the number of letters below it. By the Principle, |disc(x[v])| ≤ δμ(v) if v ∈ W₃.

A row contains neither 111 nor 222. It contains neither 12121 nor 21212, because the three inner letters would be runs of length 1 and the row above would contain 111. So a word of three letters in r is in W₃, or it is 121 or 212. We call 121 and 212 *bad*.

### 4.1 A bad triple costs a few letters beside it

**Lemma 2.** *(a) Let r contain 121·121·de, with letters d, e. Then the first 121, called T, satisfies |disc(x[T])| ≤ δ(μ(T)+2μ(121de)), where 121de are the five letters after T.*
*(b) Let r contain 212·212. Then the first 212, called T, satisfies |disc(x[T])| ≤ δ(μ(T)+2μ(T′)), where T′ is the second 212.*
*(c) The mirror images hold: the second triple of the square is paid by the five letters before it in (a), and by the three letters before it in (b).*

*Proof.* (a) Write a virtual 122 at the cut after T, and let V be the number of letters below it. Both 121122 and 122 are in W₃. So the word below T·122 and the word below the virtual 122 are m-tiles, of lengths μ(T)+V and V. The discrepancy is additive. Hence

  |disc(x[T])| ≤ δ(μ(T)+V)+δV = δ(μ(T)+2V).

The letters after T in r are 121de. The virtual 122 agrees with them in its first two letters. Its third letter is a 2, placed at the cut where r has the three letters 1de. These are not 111. By Lemma 1 the 2 has at most μ(1de) letters below it. So V ≤ μ(121de).

(b) Write a virtual 211 at the cut after T. Both 212211 and 211 are in W₃, so again |disc(x[T])| ≤ δ(μ(T)+2V). The letters after T in r are 212. The virtual 211 agrees with them in its first two letters. Its third letter is a 1, placed where r has a 2 with the same first letters. By Lemma 1, V ≤ μ(T′).

(c) Reflection. ∎

We say that the triple in question *charges* these five or three letters.

### 4.2 Squares are rare

By a *square* we mean an occurrence of 121121 or of 212212 in r. Consider a square that starts at the letter r_s. By Lemma 2, in 121121 the first triple charges r_{s+3}, …, r_{s+7} and the second charges r_{s−2}, …, r_{s+2}. In 212212 the first charges r_{s+3}, r_{s+4}, r_{s+5} and the second charges r_s, r_{s+1}, r_{s+2}. So

- the square 121121 charges the ten letters r_{s−2}, …, r_{s+7}, each once;
- the square 212212 charges its own six letters r_s, …, r_{s+5}, each once.

**Lemma 3.** *(a) r contains neither 121121121 nor 212212212.*
*(b) The starts of two different squares 121121 are at least 9 apart. The same holds for 212212.*
*(c) If two squares 121121 start at s and s+9, then no square 212212 starts at s+2, …, s+7.*
*(d) Every letter of r is charged by at most two squares.*

*Proof.* (a) The inner runs of 121121121 have lengths 1, 2, 1, 2, 1. So the row above would contain 12121. The other word is the same with 1 and 2 exchanged.

(b) By exchange it is enough to treat 121121. Let the squares start at s and s+h, 1 ≤ h ≤ 8.
- *h = 1, 2, 4.* On the overlap a 1 would be equal to a 2. For h = 1 compare the second letter of the first square with the first letter of the second one. For h = 2 compare the fourth with the second. For h = 4 compare the fifth with the first.
- *h = 3, 6.* r contains 121121121, against (a).
- *h = 5.* The word is 12112121121. It contains 12121.
- *h = 7.* One letter stands between the squares. If it is 1, there is a 111. If it is 2, then the last three letters of the first square, this 2 and the next 1 form 12121.
- *h = 8.* Two letters stand between the squares. If they are 11, there is a 111. If they are 12, then with the next three letters they form 12121. If they are 21, then with the last three letters of the first square they form 12121. If they are 22, the word is 121121·22·121121, and its inner runs have lengths 1, 2, 1, 1, 2, 1, 1, 2, 1. So the row above contains 121121121, against (a), which holds in every row of x.

(c) The letters r_s, …, r_{s+5} and r_{s+9}, …, r_{s+14} are 121121 and 121121. A square 212212 has the letter 2 at its places 1, 3, 4, 6 and the letter 1 at its places 2, 5.
- It does not start at s+2, s+3 or s+5, since these letters are 1.
- If it starts at s+4, its sixth letter is r_{s+9} = 1. If it starts at s+6, its fourth letter is r_{s+9} = 1. If it starts at s+7, its third letter is r_{s+9} = 1. In each case this letter should be a 2.

(d) The squares 121121 that charge r_i start at one of the ten places i−7, …, i+2. By (b) there are at most two, and if there are two, they start at i−7 and i+2. The squares 212212 that charge r_i start at one of the six places i−5, …, i. By (b) there is at most one. If there are two squares of the first kind, put s = i−7. Then the places i−5, …, i are s+2, …, s+7, and by (c) there is none of the second kind. ∎

### 4.3 Three cuttings

Let u be a smooth word. Choose x ∈ X that contains u, and let r₁…r_p be the letters of r = x^{(n)} whose expansions meet u. All of these expansions, except perhaps the first and the last, lie in u. So μ(r₂)+…+μ(r_{p−1}) ≤ |u|. Each letter has at most 2ⁿ letters below it.

For o = 0, 1, 2 cut r₂…r_{p−1} into consecutive triples, starting with the letter r_{2+o} and going on as long as a whole triple is left. We call a triple *inner* if it is neither the first nor the last one of its cutting. For a fixed o we bound |disc(u)| as follows.

1. *Good triples.* An inner triple in W₃ has discrepancy at most δ times its mass.
2. *Merged triples.* Let T = 121 be an inner bad triple. One of the two letters next to it is a 1, since r does not contain 21212.
   - If the letter after T is a 1, then the next triple is 12c, because there is no 111. If c = 2, we merge T with it: 121122 ∈ W₃. If c = 1, then T and the next triple form a square.
   - If the letter before T is a 1, then the triple before is c21. If c = 2, we may merge T with it: 221121 ∈ W₃. If c = 1, then the two form a square.

   For T = 212 exchange 1 and 2 throughout: the words are 212211 and 112212, both in W₃.

   We merge T whenever one of these is possible, with one neighbour only. A merged pair has discrepancy at most δ times its mass. No triple is used twice: 122 and 211 can be merged only with the triple before them, 221 and 112 only with the triple after them.
3. *Other bad triples.* If T is inner, bad and not merged, then by step 2 it forms a square with one of its neighbours. It is the first or the second triple of the square. By Lemma 2 its discrepancy is at most δ times its mass, plus 2δ times the mass of the letters it charges. By Lemma 3(a) only one of the two cases occurs, and T charges once.
4. *The rest.* These are r₁, r_p, at most o ≤ 2 letters before the first triple, at most 2 letters after the last one, and the first and the last triple. Together they are at most 12 letters and contribute at most 12·2ⁿ. If the cutting has fewer than three triples, there is no inner one, and this is the whole bound.
5. *Charges outside.* An inner triple charges letters of the next two triples on one side only, and in the second of these at most two letters. So at most two letters on each side of the triples are charged, once each. Those among them that are not in r₂…r_{p−1} cost at most 2δ·4·2ⁿ ≤ 8·2ⁿ.

*The sum.* Every square consists of two triples of exactly one of the three cuttings. Add the bounds for o = 0, 1, 2. A letter r_i with 2 ≤ i ≤ p−1 is counted at most 3 times as a member of a triple, and with weight 2 for each square that charges it. By Lemma 3(d) its total weight is at most 3+2·2 = 7. Hence

  3·|disc(u)| ≤ 7δ·|u| + 3·20·2ⁿ, and |disc(u)| ≤ (7/3)δ·|u| + 20·2^{m−3}.

As 20/8 < 3, this proves the first claim. Divide by |u| and let |u| → ∞ at fixed m. ∎

*Remarks.*
- *One cutting only* gives the weight 1+2·2 = 5, that is |disc(u)| ≤ 5δ_m|u|+3·2^m. The average over three cuttings is what lowers 5 to 7/3.
- *The best constant* is not known to us. By Corollary 3(a), an inequality Δ_X ≤ cδ_m with c < 1 for all large m would give Δ_X ≤ cΔ_X, so Δ_X = 0. So a constant below 1 would prove uniform balance.
- *What the proof uses.* Besides Lemma 1 and the list W₃, it uses only that the row r and the three rows above it contain neither 111 nor 222.

## 5. Proof of the corollaries, and the height 2

*Corollary 3.* An m-tile is a smooth word. The shortest m-tile gets arbitrarily long: 3-tiles have at least 3 letters, and a word of l ≥ 3 letters without 111 contains at least ⌊l/3⌋ ≥ 1 letters 2, so its expansion is longer by at least 1. Hence limsup δ_m ≤ Δ_X. By Theorem 1, one of any two consecutive δ_m is at least Δ_X. So limsup δ_m ≥ Δ_X. This is (a). Theorem 2 gives (c). For (b): if Δ_X = 0, then lim δ_m = 0 by (a), so liminf δ_m = 0. If liminf δ_m = 0, then Δ_X = 0 by Theorem 2. ∎

*Corollary 4.* The m-tiles with first letters w2 and w1, |w| = m−1, have the biases r(w) and −r(w). So δ_m = max |r(w)| over |w| = m−1. By [LC, (9.2)],

  δ_m ≤ ½·D_m·(5e_{m−1}+5e_m+2e_{m+1}),

where D_m is the diameter of the graph on the strings of length m whose edges join the first letters before and after crossing one letter. By [LC, Lemma 8], D_m ≤ B·m·2^{√m}. Now use Theorem 2; c = 6B is enough. ∎

*Only the height 2 has δ_m = 0.* We have δ₁ = 1. For m ≥ 3 there is an m-tile of odd length, so its discrepancy is odd and not 0. For m = 3 take 122. Let t be an m-tile of odd length. The word t̄ (1 and 2 exchanged) is also an m-tile. The expansions of t and t̄ are (m+1)-tiles of lengths |t|+#2(t) and |t|+#1(t). Their sum 3|t| is odd, so one of them has odd length.

## 6. Values of δ_m, and what they give for the density

The following values are exact. They come from an enumeration of all 2^m strings of first letters (`code/delta.cpp`).

| m | δ_m | | m | δ_m | | m | δ_m | |
|---|---|---|---|---|---|---|---|---|
| 1 | 1 | 1 | 10 | 2/19 | .10526 | 19 | 3/206 | .014563 |
| 2 | 0 | 0 | 11 | 1/11 | .09091 | 20 | 9/901 | .009989 |
| 3 | 1/3 | .33333 | 12 | 5/83 | .06024 | 21 | 27/2765 | .009765 |
| 4 | 1/2 | .50000 | 13 | 1/17 | .05882 | 22 | 7/964 | .007261 |
| 5 | 1/4 | .25000 | 14 | 3/80 | .03750 | 23 | 41/6343 | .006464 |
| 6 | 3/11 | .27273 | 15 | 1/31 | .03226 | 24 | 41/8511 | .004817 |
| 7 | 1/5 | .20000 | 16 | 3/115 | .02609 | 25 | 51/12673 | .004024 |
| 8 | 3/19 | .15789 | 17 | 2/97 | .02062 | | | |
| 9 | 3/31 | .09677 | 18 | 2/135 | .01481 | | | |

The fractions are in lowest terms, the decimals are rounded. The sequence is not monotone: δ₂ < δ₃ < δ₄, δ₅ < δ₆ and δ₉ < δ₁₀. From m = 15 to m = 25 it falls by a factor of about .81 per level on average. **This is a trend in finite data. It is no evidence for a rate, and it proves nothing about larger m.**

**A certified bound.** Theorem 1 at m = 24 gives, for every smooth word u,

  |#2−#1| ≤ (41/8511)·|u| + 2^24.

So in every long smooth word the share of 2s differs from ½ by at most .00241, up to an error that tends to 0 with the length. Theorem 2 at m = 25 gives .0047. (The share is ½ + bias/2.)

**Comparison.** These bounds are weak.

| Bound for the distance of the share of 2s from ½ | Words covered | Source |
|---|---|---|
| .00241 | all long smooth words (worst case) | Theorem 1, m = 24 |
| .00008 | all long smooth words (worst case) | [CH, Proposition 5.1], a preprint that quotes machine computations |
| .000075 | all long factors of K (worst case) | [BD, Lemma 3], computer-assisted |
| .000025 | long prefixes of K only | [DB, Theorem B], computer-assisted |

For the same class of words the new bound is about 30 times weaker than the known one. It is about 100 times weaker than our band for K, but that band is for prefixes of K and not for all smooth words. If the factor .81 continued, Theorem 1 would reach the level of [CH] near m = 41, with 2^42 strings. This is an extrapolation and not a result. So the enumeration of δ_m is not a way to a better density bound.

**Remark (computer-assisted).** In the other direction, the certificate of [DB] bounds δ_m at all large heights. Let L_i and D_i be the length and the discrepancy of the i-tile with first letters y₁…y_i, and let b = 1/20000. By [LC, (7.2)], for every T ≥ 28,

  |Σ_{j=0}^{14} D_{T−j}| ≤ b·Σ_{j=0}^{14} L_{T−j}+3600.

A change of y_T changes the sign of D_T and nothing else. So |D_T| is at most the right-hand side. For large T, uniformly in y, L_{T−j} ≤ 1.0012·(2/3)^j·L_T for j ≤ 14 [LC, §7, Step 2]. Divide by L_T; the term 3600/L_T tends to 0 uniformly in y, since the shortest T-tile gets arbitrarily long. The sum of (2/3)^j over j ≤ 14 is less than 2.9932. So limsup δ_m ≤ 1.0012·2.9932·b < .00015. By Corollary 3(a), Δ_X < .00015. So in all long enough smooth words, and not only in factors of K, the share of 2s is within .000075 of ½. This is slightly better than the bound .00008 in the table.

## 7. Relation to earlier results, and credit

- **From single heights to all words.** An earlier, unpublished write-up proved Δ_X ≤ 3·max(δ_{m−1}, δ_m, δ_{m+1}) for every m ≥ 2, by writing a virtual letter in place of the next letter of the row. It asked whether one height is enough. The passage from single heights to all long words is due to that write-up. For the later steps see the status.
- **One height before.** [TT, Theorem T] also bounds all long smooth words from one height. Let F_j be the largest discrepancy among the j-fold expansions of single letters, 1 or 2. Then Δ_X ≤ F_j/(3/2−Δ_X/2)^j for every j. Theorem T is stated for invariant laws on X, that is for a uniformly chosen site; the supremum over these laws is the worst case Δ_X, by compactness. It compares the largest discrepancy with the *mean* length of an expansion, the mean taken over the starts of blocks. Theorems 1 and 2 compare each tile with its *own* length.
  - *As numbers* the two are close. With F₂₅ = 110 and the bound .00016 for Δ_X from [CH], Theorem T gives Δ_X ≤ .0044, and Theorem 1 at m = 24 gives .0048. The value F₃₀ = 379 of [TT, §4] gives .0020.
  - *As criteria* they differ. Theorem T has no converse that we know of: uniform balance gives δ_m → 0, but for F_j/(3/2)^j → 0 one would also need a bound for (longest tile)/(3/2)^j, and none is known. Lengths at height j are only known to agree up to a factor C·e^{0.000034j} [LC, Theorem 8]. Theorems 1 and 2 have no such factor, and Corollary 3 is an equivalence.
- **All heights.** That uniform balance is equivalent to δ_m → 0 along *all* m is in [OR, §1.2]. [LC, Theorem 9 and §9.2, Step 4] uses this. New here is that one sequence of heights suffices, with an inequality at each single height.
- **Chvátal** [Ch] bounded the upper density of each letter, for all sequences that are smooth to depth d, by walks in a finite graph of depth d. This is also a bound from one depth, and the source of the numerical bounds of this kind.
- **Other systems.** For words generated by sequences of substitutions there are criteria for bounded discrepancy by a sum over all levels of norms of matrix products [BeD, Theorem 5.8]. Here the expansions are not substitutions, because the image of a letter depends on its place.

We did not find Theorem 1, Theorem 2 or Corollary 3 in a short search (web searches, and our reading notes on the literature on K). The proofs are elementary.

## 8. What is open

- *Is liminf δ_m = 0?* By Corollary 3 this is the conjecture of uniform balance.
- *The best constant in Theorem 2.* We only know that 7/3 is enough, and that a constant below 1, for all large m, would prove uniform balance.
- *The factor m·2^{√m} in Corollary 4.* Is δ_m ≤ c(e_{m−1}+e_m+e_{m+1}) with a constant c for all m ≥ 3? Then uniform balance would be equivalent to liminf(e_{m−1}+e_m+e_{m+1}) = 0. For 3 ≤ m ≤ 25 the quotient δ_m/e_{m−1} lies between .58 and 1 (rounded data, no proof).

## 9. Checks

`check.sh` takes a few seconds. No proof in §§2–5 rests on it.
- `code/delta.cpp` computes δ_m, e_{m−1} and the shortest and longest m-tile, here for m ≤ 20. `long.sh` does this for m ≤ 25 and compares with `expected/long.out` (about 5 seconds and 1 GB). The quotients are compared in integers; e_{m−1} is rounded.
- `code/words.py` works with literal words. It recomputes W₂ and W₃, and δ_m for m ≤ 12. It tests Lemma 1 and the facts on cuts for n ≤ 7, and the inequalities of Lemma 2 for all first letters with n ≤ 4 in the middle of all smooth words of 13 letters. On all smooth words of 24 letters it finds the least distance 9 of Lemma 3(b), and that the largest weights in §4.3 are exactly 7 for three cuttings and 5 for one. It tests Theorem 1 for 2 ≤ m ≤ 11 and Theorem 2 for 3 ≤ m ≤ 11 on all smooth words of at most 40 letters and on all windows of twelve longer ones.

## References

- [BD] J. Paglino, *Block discrepancy of the Kolakoski sequence: any o(N) cutting has mean |#2 − #1| at most 82.09 ppm* (84.81 ppm in versions 1 and 2), this repository, [density/block-discrepancy](../../density/block-discrepancy/NOTE.md).
- [BeD] V. Berthé and V. Delecroix, *Beyond substitutive dynamical systems: S-adic expansions*, arXiv:1309.3960.
- [CH] J. Cassaigne and R. Henry, *The complexity of smooth words over binary alphabets*, preprint, arXiv:2603.10733.
- [Ch] V. Chvátal, *Notes on the Kolakoski sequence*, DIMACS Technical Report 93-84, 1993.
- [DB] J. Paglino, *The frequency of 2s in the Kolakoski sequence lies in [0.499975, 0.500025]*, this repository, [density/density-bound](../../density/density-bound/NOTE.md).
- [DZO] J. Paglino, *A zero-one law for opposite-parity repeats, and Dekking's conjecture*, this repository, [structure/dekking-zero-one](../dekking-zero-one/NOTE.md).
- [LC] J. Paglino, *Comparing the two sides of a cut in iterated run-length expansions*, this repository, [structure/local-comparison](../local-comparison/NOTE.md).
- [MWW] A. C. Mitchell, J. J. Walton and M. F. Whittaker, *Self-similarity and chain mixing of the full Kolakoski shift*, preprint, arXiv:2611.06878.
- [OR] J. Paglino, *Balance along one tower of the Kolakoski recursion*, this repository, [measures/one-ray](../../measures/one-ray/NOTE.md).
- [RT] J. Paglino, *The 1s–2s discrepancy of the Kolakoski sequence is unbounded*, this repository, [discrepancy/range-theorem](../../discrepancy/range-theorem/NOTE.md).
- [TT] J. Paglino, *A growth criterion for smooth tiles that implies Keane's conjecture*, this repository, [density/tile-theorem](../../density/tile-theorem/NOTE.md).
