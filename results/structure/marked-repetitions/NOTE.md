# Marked repetitions in smooth two-letter words

**Author:** Johnny Paglino

**Abstract.** Attach to each cut n of the Kolakoski sequence K (the place after its first n letters) its *column* c(n) = (n, P(n), P(P(n)), …) mod 2, where P(n) is the sum of the first n letters. This is Della Corte's "history of parity of the integrals" [DC]: two cuts have equal columns exactly when the factor between them is ∞-regular in his sense, and his open Conjectures 1 and 2 predict that this never happens. The column is defined in the same way for every two-sided smooth (C^∞) word over {1,2} once its future expansions are fixed. A *marked word* is a word together with the columns at its cuts. We prove four exclusions for marked words, in every such word and in K. (1) No marked square uu occurs. (2) Two distinct cuts with equal columns are at least 10 apart, by a hand proof from parity counts; a computer-assisted exhaustive search raises this to **16**. In particular, every ∞-regular factor of K has length at least 16; in fact the columns of two cuts less than 16 apart already differ among their first 18 entries. (3) Two distinct marked equal occurrences, in one row, of a word of length w at distance D have gap g = D − w ≥ 9 (≥ 15 computer-assisted), and w ≤ 5(g − 8)^{1.776} − 4. (4) Let U ≠ V be marked words of equal length h ≥ 5 whose left ends have equal columns and whose right ends have equal columns. After any number d of expansions, no marked match between them leaves at most two letters uncovered at each end. If h ≥ 10 and d ≥ 6, every marked match leaves at least 5 + (4/3)^{d−6} letters uncovered at one end. Della Corte's conjectures remain open; the results are partial steps towards them. Theorems 1–4 fail for the analogous sequence over {1,3}, and we say where each argument breaks; for Theorem 5 only the argument is shown not to transfer.

**Status:** proved. Theorems 1–5 in their original setting (rows of a returning tower, constant 10) were refereed by independent blind referees; the extension to all rows and to K, the constants from δ = 16, Remark 3.2 and the finite-depth remark of §7 were checked by a second blind check. Computations rerun; computer-assisted where stated: Theorem 2(b), the δ = 16 constants of Theorem 3, and the entry counts in §7, which use the table of §4.2. The bound 16 was found by the referee's exhaustive search and is reproduced here by an independent program.

**Prior art.**
- *The column.* c(n) is the sequence P_k of Della Corte [DC, Definition 7] ("history of parity of the integrals"). Two cuts of K have equal columns if and only if the factor between them is an ∞-regular subrow [DC, Definition 3]. Della Corte conjectures that K has no ∞-regular subrow [DC, Conjecture 1], and that two subrows with the same parity history are equal [DC, Conjecture 2]. Both are open, and nothing here settles them. Theorem 2 is a minimum-length statement for ∞-regular subrows. Theorems 1 and 4 exclude special configurations of the kind those conjectures forbid. All of our statements hold in every smooth row, a larger class than the factors of K. The same identification of the column is used in our earlier note [R].
- *Squares.* The squares occurring in C^∞ words over {1,2} are classified: their periods are 1, 2, 3, 9 and 27, and there are 46 square words in all (Sing [S, p. 10 and Table 1], citing Lepistö [Le] and Carpi [C2]; Huang [H] also counts 46). For K itself, Brent [B, slide 12] credits Carpi with squares of lengths 2, 4, 6, 18 and 54 only. Our proof of Theorem 1 does not use these results: it goes through Theorem 3. The classification gives a second proof (Remark 3.2), and `code/squares.py` lists the 46 squares. We found no marked or column version of the square results in the literature. We have not read the primary papers of Carpi or Lepistö.
- *Repeats with a gap.* Carpi [C2] shows that for each k there are only finitely many smooth words uzu with |z| ≤ k. Carpi and D'Alonzo [CD] study the repetitivity index of smooth words: the least gap |z| of a repetition uzu with |u| = n. As reported by Fédou and Fici [FF, pp. 2, 20], they show that this index is eventually bounded below by a linear function. They define the index by the gap |z| > 0 [FF, p. 20], which is our g when g > 0. So, if this report is exact, g is eventually at least a constant times w for all repeats with a positive gap, marked or not, and this beats the exponent 1.776 of Theorem 3 asymptotically. (On p. 2 they describe the index as a minimal distance between occurrences; we have not seen the original definition.) We know both results only second-hand, through [FF], and have not read [C2] or [CD]. Theorem 3 is therefore not claimed to be new or best possible. Its value is that it is explicit, has small constants, covers occurrences that overlap, and has a short self-contained proof. The decoding method (differentiate uzu to u′z′u′ and follow the gap) is the method Carpi and Lepistö use for squares, as described by Sing [S, p. 10].
- *Searches.* We found no lower bound on the spacing of equal columns (Theorem 2) and no near-containment result (Theorems 4, 5). The closest related notion is the vertical representation of Fédou and Fici [FF2], whose left and right frontiers record the first and last letters of the iterated derivatives; it carries no parity or spacing statement. Searches: the arXiv API for "kolakoski" (21 hits, abstracts read); a full-text search of 25 arXiv papers on the topic for square, repetit, D'Alonzo, parity, frontier and column; web searches for Carpi's square theorem and for the Carpi–D'Alonzo repetitivity index; and OEIS for Kolakoski parity. Full texts consulted for the statements quoted above: [DC], [S], [FF]. The others ([H], [FF2], [B]) are cited from their abstracts or from our earlier reading notes. MacAulay [M] uses parities of lengths in run-length decoding trees to count orbits; it has no spacing statement. Not read: [C2], [CD], [Le]; the claims attributed to them above are second-hand.

**Disclosure.** This result was discovered with AI research tools, directed by the author. The proof was checked by an independent blind AI referee and all computations were rerun.

---

## 1. Definitions

**Words.** Words are over {1,2}. A *run* is a maximal block of equal letters. For a word w = w₁w₂… and a colour c ∈ {1,2}, the *run-length expansion* E_c(w) is the word with runs of lengths w₁, w₂, … and letters c, c̄, c, c̄, …, where c̄ = 3 − c. So |E_c(w)| = S(w), the sum of the letters of w. The *derivative* ∂w of a finite word is its list of run lengths, after deleting the first run and the last run if they have length 1 (such a run may be incomplete). For a two-sided word no runs are deleted, and ∂ is defined up to translation.

**Smooth words.** A finite word w is *smooth* (C^∞) if ∂w, ∂²w, … are all words over {1,2} until the empty word is reached. A two-sided word x is *smooth* if ∂x, ∂²x, … are all two-sided words over {1,2}. In particular, smooth words contain no 111 and no 222. A word of length a without 111 and without 222 has at least ⌊a/3⌋ letters 2 and at most a − ⌊a/3⌋, so

    a + ⌊a/3⌋ ≤ S(w) ≤ 2a − ⌊a/3⌋,   hence  (4a − 2)/3 ≤ S(w) ≤ (5a + 2)/3.          (1)

**K.** The Kolakoski sequence K = K₁K₂… = 1221121221… is the word over {1,2} that starts with 1 and equals its own run-length sequence: K = E₁(K). A *cut* n ≥ 0 is the place after the first n letters. Put P(n) = K₁ + … + K_n. Run number n of K (counting from 0) occupies [P(n), P(n+1)) and has letter 1 + (n mod 2).

**Rows.** A *row* is a two-sided smooth word x = x⁽⁰⁾ together with a chosen sequence of expansions x⁽¹⁾, x⁽²⁾, …, where x⁽ᵏ⁺¹⁾ is the run-length expansion of x⁽ᵏ⁾. Each expansion is fixed by the colour of one of its runs, so every two-sided smooth word has rows, and every x⁽ᵏ⁾ is again smooth (its derivative is x⁽ᵏ⁻¹⁾). The letter in position m of x⁽ᵏ⁾ becomes a run of x⁽ᵏ⁺¹⁾. Let f send a cut m of x⁽ᵏ⁾ to the cut of x⁽ᵏ⁺¹⁾ where that run begins; f is strictly increasing and f(m+1) − f(m) = x⁽ᵏ⁾_m. Positions are numbered so that the letter x⁽ᵏ⁾_m lies between cuts m and m + 1. K is the one-sided analogue: x⁽ᵏ⁾ = K for every k and f = P, with K_{m+1} between cuts m and m+1. No proof below uses letters to the left of a cut 0, except that in (4) the left half of the patch at cut 0 is absent, which does not affect the gap. Everything below applies to rows and to K, with the same proofs.

**Columns.** The *column* of a cut m of x⁽⁰⁾ is the sequence col(m) = (b₀, b₁, b₂, …) of bits for which the run of x⁽ᵏ⁺¹⁾ beginning at fᵏ⁺¹(m) has letter 1 + b_k. It is the ray of future run colours of the cut. For K this is

    c(n) = (Pᵏ(n) mod 2)_{k ≥ 0},

since run Pᵏ(n) of K has letter 1 + (Pᵏ(n) mod 2). Successive runs alternate in colour, so for a word w = x[m, m′) between two cuts,

    col(m′)_k ≡ col(m)_k + |Eᵏ(w)|  (mod 2),                                          (2)

where Eᵏ(w) is the k-fold expansion of w with the colours 1 + col(m)₀, …, 1 + col(m)_{k−1}. Eᵏ(w) is the factor of x⁽ᵏ⁾ between fᵏ(m) and fᵏ(m′).

**Transport.** By (2), the column at one end of an occurrence of w, together with the spelling of w, determines the columns at all its cuts. (From the right end, solve (2) for col(m)₀, col(m)₁, … in turn.) So *two occurrences of the same word with equal columns at one end have equal columns at every cut.*

**Marked words.** A *marked word* is a word together with the columns at its cuts; by transport, the column at the left end is enough. Two occurrences are *marked equal* if they are spelled alike and have the same column at the left end. Marked equal occurrences have marked equal expansions at every depth.

**Loops.** Two distinct cuts m < m′ have equal columns exactly when |Eᵏ(w)| is even for every k ≥ 0, where w = x[m, m′) and the colours come from col(m). This is (2). For K this says that w is an ∞-regular subrow in the sense of Della Corte [DC]. Their columns agree in the first J + 1 entries exactly when |Eᵏ(w)| is even for k = 0, …, J.

**Parallel words.** Two marked words U, V (in the same row or in different rows) are *parallel* if their left ends have equal columns and their right ends have equal columns. Then the expansions EᵈU and EᵈV use the same colours and are again parallel. A *marked match* between them is a nonempty word F that occurs marked equal in both; its *margins* in EᵈU are the numbers of letters of EᵈU to the left and to the right of F.

## 2. Statements

**Theorem 1 (no marked square).** No marked square occurs in a row: there is no nonempty word u such that uu occurs at cuts m, m + |u|, m + 2|u| with col(m) = col(m + |u|). Consequently, if two marked equal occurrences of a word of length w start at distinct cuts at distance d in one row, then d > w.

**Theorem 2 (spacing of equal columns).** Let m < m′ be cuts of a row, or of K, with col(m) = col(m′).
- (a) m′ − m ≥ 10.
- (b) (Computer-assisted.) m′ − m ≥ 16. More precisely, if 1 ≤ m′ − m ≤ 15, the columns of m and m′ differ among their first 18 entries.

For K: every ∞-regular subrow has length at least 10, and in fact at least 16. More precisely, every 17-regular subrow has length at least 16. We do not know whether 16 is attained (Section 4.3).

**Theorem 3 (every marked repeat).** Let a marked word W of length w ≥ 1 occur marked equal at two cuts of one row at distance D > 0, and put g = D − w; its sign is not assumed. Decode both occurrences (Section 5) until the common word has length 0 or 1; let j be the number of steps. Let δ be a lower bound for the distance between two distinct cuts with equal columns: δ = 10 by Theorem 2(a), or δ = 16 by Theorem 2(b). Then

    g ≥ 8 + (δ − 9)(4/3)^j,     w + 4 ≤ 5(5/3)^j,     w ≤ 5((g − 8)/(δ − 9))^γ − 4,     (3)

with γ = log(5/3)/log(4/3) ≈ 1.7757. If the final word is empty, (δ − 9) improves to (δ − 8) in the first bound and the factor 5 to 4 in the second. Moreover, if two distinct cuts have equal columns and are D₀ apart, then after j expansions their images are D_j apart, and the two forced patches of length w_j around them (Section 5.2) satisfy

    D_j − w_j ≥ 8 + (D₀ − 8)(4/3)^j,   D₀ ≥ δ.                                         (4)

| constant | from Theorem 2(a) (hand) | from Theorem 2(b) (computer-assisted) |
|---|---|---|
| least gap g between marked equal occurrences | 9 | 15 |
| (3), first bound | 8 + (4/3)^j | 8 + 7(4/3)^j |
| (3), empty final word | 8 + 2(4/3)^j | 8 + 8(4/3)^j |
| (3), third bound | w ≤ 5(g − 8)^γ − 4 | w ≤ 5((g − 8)/7)^γ − 4 |
| (4) | D_j − w_j ≥ 8 + 2(4/3)^j | D_j − w_j ≥ 8 + 8(4/3)^j |

In particular g ≥ 9 always. This is how we prove Theorem 1 (Section 3), without Carpi's bound. We do not claim that Theorem 3 is new or best possible. It is an explicit bound with small constants for marked repeats, including overlapping ones. For repeats with a positive gap, marked or not, a linear lower bound is reported from Carpi and D'Alonzo [CD]; it would be stronger asymptotically. We know it only second-hand (see Prior art).

**Theorem 4 (no near-containment).** Let U ≠ V be parallel marked words of equal length h ≥ 5. For every d ≥ 0, no marked match between EᵈU and EᵈV leaves at most two letters of EᵈU uncovered at each end. The same holds with U and V exchanged. In particular neither of EᵈU, EᵈV contains the other as a marked factor, even though their lengths may be very different.

**Theorem 5 (growing margins).** Under the hypotheses of Theorem 4, assume also h ≥ 10 and d ≥ 6. Then every marked match between EᵈU and EᵈV leaves a margin of length at least

    5 + (4/3)^{d−6}

at one end of EᵈU, and also at one end of EᵈV (the two ends may differ).

Two loops of equal length based at the same column are parallel, and by Theorem 2 they have h ≥ 10 (h ≥ 16, computer-assisted). So the hypothesis h ≥ 10 always holds for them.

## 3. Proof of Theorem 1

The proof uses Theorem 3, whose proof (Section 5) uses only (1), decoding and Theorem 2(a); Theorem 2(a) is proved in Section 4.1 from smoothness and parity counts. Neither uses Theorem 1 or Carpi's bound, so there is no circularity.

Suppose uu occurs marked at cuts m, m + p, m + 2p, with p = |u|. Then u occurs marked equal at the distinct cuts m and m + p, with w = p and D = p, so g = 0. Theorem 3 (with δ = 10) gives g ≥ 9, a contradiction. For the consequence, two marked equal occurrences at distance d ≤ w have g = d − w ≤ 0 < 9, which Theorem 3 also excludes. ∎

**Remark 3.0 (via Carpi's bound).** The original argument uses Carpi's theorem [C2] that a smooth (C^∞) word over {1,2} contains no square of length greater than 54. We know it second-hand: Sing [S, p. 10 and Table 1] lists the squares of C^∞ words over {1,2} (46 words, periods 1, 2, 3, 9, 27), citing Lepistö and Carpi; Brent [B, slide 12] credits Carpi with the corresponding statement for K (squares of lengths 2, 4, 6, 18, 54 only). Granting it, suppose uu occurs marked, with |u| = p. By (2) p is even, and expanding with the common colours gives a marked square E(u)E(u) in the next row, of period S(u). p = 2 is impossible: the roots 11 and 22 give a triple, and 12, 21 have S(u) = 3, which is odd. For p ≥ 3, (1) gives S(u) > p, so the periods of the expanded marked squares grow without bound, contradicting the bound.

**Remark 3.1 (the {1,3} control).** Let O = 1333111333131… be the sequence over {1,3} that starts with 1 and equals its own run-length sequence, with columns defined by the same formula. All its letters are odd, so P(n) ≡ n (mod 2), and the column of a cut depends only on the parity of the cut. Hence 3131, which occurs at cuts 9, 11, 13, is a marked square. Its expansions are marked squares of periods 4, 10, 22, 48, …, so O contains arbitrarily long squares. The proof above fails because Theorem 2 fails in O (Remark 4.1), and the route of Remark 3.0 fails because Carpi's bound is special to {1,2}.

**Remark 3.2 (via the classification).** If every square in a C^∞ word over {1,2} has period 1, 2, 3, 9 or 27, as listed in [S, p. 10 and Table 1], Theorem 1 also follows directly. Odd periods are excluded by the first column entry, and period 2 by Theorem 2(a). `code/squares.py` enumerates all smooth squares with root length at most 50 and finds exactly 46, with these periods. It checks that none can be marked: the two roots of period 2 already fail in the second column entry.

## 4. Proof of Theorem 2

Let w = x[m, m′) with col(m) = col(m′), and n = |w|. Every expansion Eᵏ(w) is again a factor of a row between two cuts with equal columns (the images of m, m′), so all the facts below apply to it too. Every Eᵏ(w) has even length, so w has even numbers of 1s and 2s. The sum of the letters of w in odd positions (one-based) is the number of letters c in E_c(w), and the sum in even positions is the number of letters c̄. Both counts are even because E_c(w) is itself a word between equal columns. Since n is even, this reads

    #{i odd : w_i = 2} ≡ #{i even : w_i = 2} ≡ n/2  (mod 2).                          (5)

Rule (5) does not depend on the colour. It is invariant under cyclic rotation of an even-length word, since an even rotation keeps the two position classes and an odd one swaps them. It is invariant under exchanging the letters 1 ↔ 2 when n/2 is even, and changes the answer when n/2 is odd. Expanding a rotation of an even-length word gives a rotation of an expansion, possibly with the other colour. So, when *all* colour choices are tested, rotations may be identified. Smoothness of w itself is not rotation invariant and is used only for w as it stands.

### 4.1 The hand proof of (a)

Odd n is impossible. We exclude n = 2, 4, 6, 8.

*n = 2.* Only 22 passes (5). Its expansions 1122 and 2211 fail (5).

*n = 4.* Only 1212 and 2121 pass (5) (the counts on both classes must be even, and 1111, 2222 have triples). Their expansions have length 6, so they are excluded once n = 6 is.

*n = 6.* The counts in (5) are odd on both classes, so there are two or four 2s.
- Four 2s: the two 1s lie in one parity class. At distance 4 the three letters between them are all 2, a triple. At distance 2, only the position pairs (2,4) and (3,5) avoid a triple, and both give an alternating factor of length 5 (12121 or 21212). Its three inner runs are singletons, so its derivative contains 111: impossible in a smooth word.
- Two 2s: they lie in opposite classes, so they are separated by an even number of 1s: zero or two (four would give 111).
  - With zero, the word is 112211. Its expansions 12112212 and 21221121 fail (5).
  - With two, it is a rotation of 211211. Its expansions are 11212212 and 22121121. Their expansions with colour 1 are 121121122122 and 112212212112. Each has three 2s in each class, and so do their complements; at length 12, (5) asks for an even number.

*n = 8.* The counts in (5) are even.
- Two 2s would lie in one class, at distance 2 by no-triples. The remaining five 1s would form the two outer runs, so one of them would have length at least 3. Six 2s are excluded in the same way, with the letters exchanged.
- So there are four 2s, two in each class. Four in one class would make the word alternating.

Read the word cyclically and list the numbers of 1s between successive 2s. These four numbers sum to 4.
- (4,0,0,0): there are cyclic triples of both letters. A single cut of the cycle breaks at most one of them.
- Parts 3,1,0,0: the two zeros are not adjacent, since that gives a cyclic 222 as well as the 111. This leaves (3,0,1,0).
- Parts 2,2,0,0: the alternating order is a rotation of 11221122. However it is cut, three consecutive complete runs of length 2 remain, so the derivative has 222. This leaves (2,2,0,0) in cyclic order.
- Parts 2,1,1,0: the parity of the position changes from one 2 to the next exactly across an even gap. If the gaps 2 and 0 are adjacent, the 2s split 1 + 3 between the classes. So the order is (2,1,0,1).
- (1,1,1,1): the word is alternating.

Representatives of the three surviving cyclic classes, and their expansions with colour 1:

| input | image | 2s on odd sites |
|---|---|---|
| 11221221 | 121122122112 | 2 |
| 22112112 | 112212112122 | 3 |
| 21121221 | 112122122112 | 3 |

At length 12, (5) needs an even count. The last two rows fail with both colours, since the complement has 6 − 3 = 3. For the first class, write E_c for expansion with colour c; a string of colours means successive expansions of 11221221 in the written order. For a word A let s = S(A), and let o be the number of 2s on odd sites of E₁(A). By addition,

    o = Σ_{i even} ( 1[A_i = 2] + 1[A_i = 1 and A₁ + … + A_{i−1} even] ).                 (6)

(A run from an even position i has colour 2. A run of length 2 always puts one letter on an odd site. A run of length 1 does so exactly when the preceding sum is even.) For E₂(A) the count is s/2 − o. A next colour is permitted when its count has the parity s/2 required by (5).

| colours so far | input length | s | o | permitted next colours |
|---|---:|---:|---:|---|
| 1 | 12 | 18 | 6 | 2 |
| 2 | 12 | 18 | 4 | 2 |
| 12 | 18 | 26 | 7 | 1 |
| 22 | 18 | 28 | 6 | 1, 2 |
| 121 | 26 | 40 | 11 | none |
| 221 | 28 | 42 | 11 | 1 |
| 222 | 28 | 42 | 10 | 2 |
| 2211 | 42 | 64 | 17 | none |
| 2222 | 42 | 64 | 15 | none |

Every colour path dies, so the first class is excluded. The other members of all three classes are excluded by rotation invariance. This proves (a). ∎

`code/ten.py` reruns the table and the expansions above, checks (6) against direct counts, and lists every word without 111 or 222 of length 2, 4, 6, 8 that passes (5), together with the reason it is excluded.

### 4.2 The computation for (b)

If m′ − m = n with col(m) = col(m′), then w = x[m, m′) is a smooth word of length n, and |Eᵏ(w)| is even for all k along the colour path read from col(m). `code/sixteen.py` takes every word of length n ≤ 15 over {1,2}, keeps the smooth ones, and searches the binary tree of colour paths. It prunes a branch exactly when an expansion length becomes odd. For each n it reports the largest J such that some path keeps |Eᵏ(w)| even for k = 0, …, J:

| n | 2 | 4 | 6 | 8 | 10 | 12 | 14 | odd |
|---|---|---|---|---|---|---|---|---|
| largest J | 2 | 4 | 3 | 6 | 16 | 5 | 15 | none (n odd) |

Every tree is finite (no path reaches the cap of 40), so this is a complete case analysis over finitely many cases. No word of length n < 16 survives to depth 17. By (2), the columns of two cuts at distance 1 to 15 therefore differ among their first 18 entries, and in particular are unequal. This proves (b). The proof uses only that w is smooth, which holds for every factor of a row and every factor of K. The hand proof of (a) is not used. The deepest survivors are 2112122122 and its three variants at n = 10 (16 levels) and 11221211211221, 12211211212211 at n = 14 (15 levels). These numbers were first found by the referee's search; `code/sixteen.py` is an independent program and reproduces them.

### 4.3 Is 16 attained?

We do not know. At n = 16 the same search, capped at depth 30, leaves four words alive: 2112112212112122, 2121121221121122, 2211211221211212 and 2212112122112112. Each has 128 colour paths along which all lengths through E³⁰ are even. So no search of this kind to depth 30 rules out distance 16. Survival of a colour path does not show that the word occurs in a row with that column, so attainment is not shown either. In K the nearest equal-column pairs found are much farther apart: among the cuts 0 to 4000, columns agreeing on their first 12 entries occur at distance 10 (cuts 1266 and 1276, word 2112122122), on 16 entries at distance 122, on 17 and 18 entries at distance 368, and on 20 entries not at all (`code/kcheck.py`).

**Remark 4.1 (the {1,3} control).** In O the columns of two cuts are equal whenever the cuts have the same parity, so equal columns occur at distance 2. Rule (5) has no content there: an expansion of a word of odd letters has the parity of the word's length, whatever the letters. The exclusions of alternating factors and of three doubles use the absence of triples in the derivative, which also fails over {1,3}.

## 5. Proof of Theorem 3

### 5.1 Decoding

Let W = x[s, s+w) be an occurrence in a row with w ≥ 2. Delete the first run of W if it has length 1, and the last run if it has length 1. The remaining runs are complete runs of x: inner runs are bounded by letter changes inside W, and a run of length 2 cannot extend. They are the images of a block W′ of consecutive letters of the derivative x′, so

    W = c_L E(W′) c_R,   |c_L|, |c_R| ≤ 1.

If W is 12 or 21, W′ is empty and stands for the cut of x′ at the run boundary inside W. The derivative x′, with expansions x, x⁽¹⁾, …, is a row. The column of a cut m of x′ is (x_{f(m)} − 1, col(f(m))): the colour of the run beginning at f(m) is the letter there. So the decoded marked word depends only on the marked word W. Each step shortens W, because a word of length l ≥ 2 decodes to a word of length k < l, by (1). We also say that a word of length 1 decodes to the empty word. A word of length ≥ 3, or 11 or 22, always decodes to a nonempty word, since it contains a complete run.

### 5.2 Proof

Decode both occurrences together. At each step the two decoded left cuts are distinct, because f is strictly increasing and their images s + |c_L| and s + D + |c_L| are distinct. Their columns are equal, because they are computed from the same marked data. After j steps the common word has length 0 or 1, at two distinct cuts with equal columns. Their distance is at least δ, so the final gap is at least δ − 1, or at least δ if the word is empty.

Now go back down. If at some level the two copies do not overlap, with gap word Q of length a, then one level lower the gap is S(Q) − |c_L| − |c_R| ≥ (4a − 2)/3 − 2 by (1). That is,

    a_new − 8 ≥ (4/3)(a − 8).

Starting from a ≥ 9 this keeps the gap at least 9, so at every level the copies are disjoint and the step applies. This gives the first bound in (3). For the arm, l_new ≤ S(W′) + 2 ≤ (5l + 2)/3 + 2, so l_new + 4 ≤ (5/3)(l + 4). The final length is at most 1, which gives the second bound. The third bound follows by eliminating j. The improvements for an empty final word use the final gap ≥ δ and the final length 0. Nothing assumes that the original occurrences are disjoint: g < 9 is excluded by the argument itself.

*Forced patches and (4).* Let a cut have column z. After one expansion, the two letters on either side of its image are fixed by z₀: the run beginning there has letter 1 + z₀, and the one before it has the other letter. Inductively, after k expansions a block of w_k letters around the image, with its columns, is fixed by z alone. Here w₀ = 0, w₁ = 2, and w_{k+1} = S(patch_k) + 2: the block expands, and one fixed letter is added at each end. Two cuts with equal columns D₀ apart therefore carry identical forced patches after j expansions. The gap between the patches begins at D₀ ≥ δ ≥ 10, and goes from a to S(Q) − 2 ≥ (4a − 8)/3. Iterating gives (4). ∎

**Remark 5.1 (the {1,3} control).** The final step needs Theorem 2. In O, the word 31 occurs marked equal at cuts 9 and 11, with gap 0, and the argument has nowhere to start.

## 6. Proofs of Theorems 4 and 5

**Lemma 6.1 (short parallel words).** Let A, A′ be parallel marked words.
- (i) If |A| = 2, A′ is not empty: a loop of length 2 is excluded by Theorem 2(a).
- (ii) If |A| = |A′| ≤ 2, then A = A′. Length 1: different letters give different second column entries by (2). Length 2: only {11, 22} and {12, 21} have sums of equal parity. For 11 and 22 the second expansion lengths are 3 and 6. For 12 and 21 they are 5 and 4 with colour 1, and 4 and 5 with colour 2. Either way the third column entries differ.
- (iii) Lengths 3 and 1 are impossible. If A′ = 1, then S(A) is odd, so A has two 2s. Removing the common first letter of E(A) and E(A′) leaves a loop of length 4. If A′ = 2, then A has one 2, and E(A) begins and ends with the same colour as E(A′) = cc. Removing one letter at each end leaves a loop of length 2. Both are excluded by Theorem 2(a).
- (iv) Distinct parallel words of length 3 both have two 2s. Their numbers of 2s have equal parity. If each has one 2, the class sums of the next expansion force the 2 into positions of the same parity, so the pair is 112, 211. Expanding and removing the common end letters gives the parallel pair 12, 21, which (ii) excludes.

**Lemma 6.2 (decoding near an end).** Let a marked match F in EᵈU have left margin a, and let a′ be the left margin of its decoding in Eᵈ⁻¹U. Then a′ + ⌊a′/3⌋ ≤ a + 1, since the a′ letters before the decoded word expand to at most a + 1 letters. In particular a ≤ 2 implies a′ ≤ 2. The same holds on the right.

The decoding of a match stays inside Eᵈ⁻¹U and Eᵈ⁻¹V, because EᵈU is a union of complete runs that are images of letters of Eᵈ⁻¹U. The two decodings are marked equal.

**Proof of Theorem 4.** Suppose a match leaves at most two letters at each end of EᵈU. Decode it d times. By Lemma 6.2 both margins on the U side stay at most 2. Every level has |EᵏU| ≥ 5, and |EᵏU| ≥ 6 for k ≥ 1 by (1). So the decoded word is never empty, since that would leave at most four letters in all. At a level k ≥ 1 it never has length 1 either, since that would leave at most five letters. So decoding continues down to level 0. At level 0 write U = A D B and V = A′ D B′, with |A|, |B| ≤ 2 and |A| + |B| = |A′| + |B′|. The pairs (A, A′) and (B, B′) are parallel, so |A| ≡ |A′| and |B| ≡ |B′| (mod 2). If |A| ≠ |A′|, one pair has lengths 2 and 0, which Lemma 6.1(i) excludes. So the lengths agree, and A = A′, B = B′ by Lemma 6.1(ii). Hence U = V, a contradiction. ∎

**Proof of Theorem 5.** Follow a margin of the U side from level 0 upwards. If it has letters A at one level, at the next level it has at least S(A) − 1 letters, since the match extends into it by at most one letter. By (1),

    a_new ≥ a + ⌊a/3⌋ − 1 ≥ (4/3)a − 5/3,   that is,   a_new − 5 ≥ (4/3)(a − 5).              (7)

*The match survives to level 0.* Write U = A D B, V = A′ D B′ as before.
- If both U margins have length at most 3, the pairs cannot differ in length: one pair would have lengths (2,0) or (3,1), which Lemma 6.1(i) and (iii) exclude. Since U ≠ V, Lemma 6.1(ii) and (iv) give a U margin of length 3 with two 2s. Its sum is 5, so one level up it has at least 4 letters.
- Otherwise a U margin already has length at least 4.

A margin of length 4 can stay at length 4 only if it contains one 2, that is, 1121 or 1211. Their retained prefixes are 1211 and 1221 with colour 1, and 2122 and 2112 with colour 2. Only 1211 again has a single 2, and its retained prefixes 1221 and 2112 have two. So length 5 is reached within three steps. A margin of length 5 stays at 5 only as 11211, whose retained prefixes 12112 and 21221 have two or three 2s. So length 6 is reached within two more steps. Right margins are the same after reversal, with either colour.

Hence some margin has length at least 6 by level 6. From there, (7) gives a_d − 5 ≥ (4/3)^{d−6}.

*The match dies.* Let j ≥ 1 be the last level at which the decoded match is nonempty. Its length there is at most 2. By (1), |EʲU| − 2 ≥ (4/3)^j(h − 2) ≥ 8(4/3)^j, so the larger U margin has at least 4(4/3)^j letters. For j ≥ 1, 4(4/3)^j − 5 ≥ ¼(4/3)^j. By (7), a_d − 5 ≥ ¼(4/3)^d ≥ (4/3)^{d−6}, since ¼ > (3/4)^6.

The V side is the same argument with U and V exchanged. ∎

**Remark 6.3 (the {1,3} control).** In O take U = 133311 (cuts 0 to 6) and V = 331113 (cuts 2 to 8). Their end columns agree, since columns there depend only on parity, and U ≠ V. The common factor 3311 occurs in U with margins (2, 0) and in V with margins (0, 2), so Theorem 4 fails at d = 0. The step that fails is the parity bookkeeping of Lemma 6.1: over {1,3}, loops of length 2 exist. Theorem 5 rests on Lemma 6.1 in the same way, so its argument does not transfer either. We have not examined whether its conclusion fails in O.

## 7. Remarks and limits

- **What is open.** Della Corte's conjectures [DC] are open: we do not show that equal columns never occur in K, and we do not show that equal parity histories force equal words. Theorem 2 bounds only the length of a hypothetical ∞-regular subrow. Theorems 1, 4 and 5 exclude particular configurations.
- **Sharpness.** The constant 16 in Theorem 2(b) is the best that this search to depth 30 can give (Section 4.3); whether it is attained is open. On the "two" in Theorem 4: among 905 parallel pairs in K (starts below 1500, 5 ≤ h ≤ 20, columns compared on their first 8 entries), some marked match at d = 0 leaves at most three letters at each end. This suggests that "two" cannot be raised to three, but with columns cut at 8 entries it is not a proof. Theorem 5 is far from sharp on the same pairs: the least largest margin found at d = 6 is 21, against the bound 6.
- **Finite depth.** Every proof above reads only finitely many column entries. Theorem 4 uses only the first 4 entries, and Theorem 5 only the first 7 (a loop of length 4 one level up needs 6 entries there), at the level-0 ends of U, V and of the decoded match, together with the first d entries at the left ends, which fix the common colours of Eᵈ. The counts 4 and 6 are the depths for n = 2 and 4 in §4.2. So the tests of `code/kcheck.py`, which compare 8 entries, test true statements.
- **Unmarked repeats.** Theorem 3 says nothing about ordinary repetitions uzu without the columns. For those, see Carpi [C2] and Carpi–D'Alonzo [CD] (second-hand, via [FF]).

## 8. Computation

All programs are Python 3 with the standard library only, and deterministic. `check.sh` runs each with `python3 -I -B` and compares its output with `expected/` (about 1.5 minutes in all).
- `code/ten.py` (under 1 second): the table and expansions of Section 4.1, a check of (6) against direct counts, and the full list of candidates of length 2, 4, 6, 8 with the reason each is excluded. Its first part is the original verifier of the table, unchanged.
- `code/sixteen.py 30` (about 70 seconds): the exhaustive search of Section 4.2 for all smooth words of length 1 to 15, and the depth-30 survivors of length 16 of Section 4.3. This is the computer-assisted part of Theorem 2(b).
- `code/squares.py 50` (about 18 seconds): all smooth squares uu with |u| ≤ 50 (46 of them, with periods 1, 2, 3, 9, 27), and the column entry at which each period fails to be marked. This checks the cited classification up to that size; it does not prove it.
- `code/kcheck.py` (about 7 seconds): checks on a prefix of K, which prove nothing:
  - every square in the first 200,000 letters, with periods up to 300 (only periods 1, 2, 3, 9, 27 occur). For each, the columns at its two halves agree on at most 1 of 8 entries, so no square is marked to depth 8;
  - the least distance between equal columns among cuts 0 to 4000, for 4 to 20 entries;
  - 905 parallel pairs and their marked matches up to d = 6: no near-containment, and the least largest margin at each depth;
  - the {1,3} control (columns depend only on parity, the marked square 3131 and its expansions, the example of Remark 6.3).

## References
- [B] R. P. Brent (with J. Osborn), Fast algorithms for the Kolakoski sequence, talk slides, UNSW, 16 November 2016.
- [C2] A. Carpi, On repeated factors in C^∞-words, Inform. Process. Lett. 52 (1994), 289–294 (cited via [S], [B], [FF]; not read).
- [CD] A. Carpi, V. D'Alonzo, On the repetitivity index of infinite words, Internat. J. Algebra Comput. 19 (2009), 145–158 (known via [FF]; not read).
- [DC] A. Della Corte, Kolakoski sequence: links between recurrence, symmetry and limit density, Open J. Discrete Appl. Math. 4 (2021), 29–44; arXiv:2002.08306.
- [FF] J.-M. Fédou, G. Fici, Automata and differentiable words, Theoret. Comput. Sci. 443 (2012), 46–62; arXiv:1102.0913.
- [FF2] J.-M. Fédou, G. Fici, Vertical representation of C^∞-words, arXiv:1202.5154.
- [H] Y. Huang, The powers of smooth words over arbitrary 2-letter alphabets, arXiv:0904.0562.
- [Le] A. Lepistö, Repetitions in Kolakoski sequence, in Developments in Language Theory (G. Rozenberg, A. Salomaa, eds.), World Scientific, 1994, 130–143 (cited via [S]; not read).
- [M] N. MacAulay, Group theory of the Kolakoski sequence, arXiv:2605.14234.
- [R] J. Paglino, Long complementary factor pairs would make the Kolakoski word non-morphic, this repository, [results/structure/reversal-obstruction](../reversal-obstruction/NOTE.md).
- [S] B. Sing, More Kolakoski sequences, Integers 11B (2011), A14; arXiv:1009.4061.

---

Text: CC BY 4.0 (see `LICENSE-text` at the repository root). Code: MIT (see `LICENSE-code`).
