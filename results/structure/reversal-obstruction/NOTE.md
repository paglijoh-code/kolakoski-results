# Long complementary factor pairs would make the Kolakoski word non-morphic

**Author:** Johnny Paglino

**Abstract.** Let K = 1,2,2,1,1,2,1,2,2,1,… be the Kolakoski sequence. Attach to each cut i of K (the place after its first i letters) its *parity column*: the parities of i, P(i), P(P(i)), …, where P(i) is the sum of the first i letters. We show that if only V distinct columns occur, then:
- K has no pair of factors w and its reversed complement with |w| ≥ 4^{V+1};
- K has no pair w and its complement with |w| ≥ 2^{V+2}.

Only finitely many columns occur exactly when K is morphic (a [released result](../parity-lock-morphicity/NOTE.md)). So a single long complementary, or reversed-complementary, pair of factors at each of infinitely many lengths would prove that K is not morphic. No closure property is needed: one pair per length suffices. Closure under complementation was already known to imply non-morphicity, by a complexity argument (see Prior art). The bounds and the one-pair-per-length form, for both kinds of pair, appear to be new. Closure under w ↦ CRw also implies that K is not morphic; this too follows from known results by a short reduction (see Prior art). Every closure property mentioned here is open, and nothing here proves that K is not morphic.

**Status.** Proved. The argument was refereed blind. The repair that referee asked for (writing out case (b)) is included, and the full text of this note was then checked by a second blind referee, with its wording repairs applied. The reduction of closure under w ↦ CRw in Prior art was added in version 1.1, after these reports, and was proved again by two further readers. A short program checks the parity pattern of the proof on 2^16 letters of K and on a control sequence.

**Prior art.**
- Dekking [D, Propositions 1–2] showed that K's factor set is closed under complementation iff it is the set of all smooth (C^∞) words. That set has complexity at least of order n^{2.3} (Weakley's lower bound [W]), while morphic words have complexity O(n²) (Pansiot [P]; Devyatov [Dv]). So complement-closure implies that K is not morphic; Cassaigne and Henry state this as [CH1, Theorem 1.40(i)].
- The argument here needs no closure and no complexity estimate: one long pair per length suffices.
- Closure under w ↦ CRw reduces to the same case. Write θ = CR; it reverses products, and θθw = w. Suppose the factor set is closed under θ. If u is a factor, so is (θu)z for some z of any length, hence so is θ((θu)z) = (θz)u: every factor occurs arbitrarily far to the right. So a nonempty factor u is the list of lengths of consecutive runs of K that do not include the first run. Take these runs with one more letter on each side and apply θ: between the two end letters we see complete runs of K with lengths Ru, so Ru is a factor. (This step is also Della Corte's theorem that recurrence implies reversal invariance [DC, Theorem 3].) Then Cu = θ(Ru) is a factor, and Dekking's criterion applies. So for full closure the complexity route covers both cases. It does not apply to one pair per length.
- A related "no long complementary pairs" property is proved by Cassaigne and Henry for alphabets whose two letters have the same parity, with no morphic hypothesis [CH2, Proposition 1.33].
- The parity column of §1 is Della Corte's "history of parity of the integrals" [DC, Definition 7].
- Closure of K under complementation and under reversal, and non-morphicity of K, are all open [MWW], [DK].

**Disclosure.** This result was discovered with AI research tools, directed by the author. The proof was checked by an independent blind AI referee and all computations were rerun.

---

## 1. Notation

K = K₁K₂K₃… = 1221121221… is the unique sequence over {1,2} that starts with 1 and equals its own run-length sequence. Its t-th maximal run has length K_t and letter 1 if t is odd, 2 if t is even.

A *cut* c ≥ 0 is the place after the first c letters. K(c, c′] denotes the factor K_{c+1}…K_{c′}, of length c′ − c. P(c) = K₁ + … + K_c, so the cut P(c) of K is the end of run c.

Two colour rules follow from the run letters:
- (R1) The letter just right of the cut P(c) is the first letter of run c+1, namely 1 + (c mod 2).
- (R2) The letter just left of the cut P(c) is the last letter of run c, namely 2 − (c mod 2).

The *column* of the cut c is x(c) = (c mod 2, P(c) mod 2, P²(c) mod 2, …) ∈ {0,1}^ℕ. It satisfies x(P(c)) = σx(c), where σ deletes the first bit. C exchanges the letters 1 ↔ 2 of a word, and complements every bit of a column. R reverses a word.

Let V ∈ ℕ ∪ {∞} be the number of distinct columns x(c), c ≥ 0. By [Theorem A and its column formulation](../parity-lock-morphicity/NOTE.md), V < ∞ if and only if K has a parity lock, if and only if K is morphic.

## 2. Two lemmas

**Lemma 1 (prefix separation).** Let S be a finite set of 0/1 sequences with σS ⊆ S, and |S| = M. Two distinct elements of S differ in one of their first M − 1 bits.

*Proof.* Let p(n) be the number of distinct length-n prefixes of elements of S. Then p(0) = 1, p is nondecreasing and p ≤ M. Suppose p(n) = p(n+1) for some n. Then the length-n prefix of an element y ∈ S determines its bit n. Apply this to σy ∈ S: the bits 1, …, n of y determine bit n+1. Hence the length-n prefix determines the length-(n+2) prefix, and inductively the whole sequence. So p increases strictly until it reaches its final value, which is |S| = M because elements that agree on every prefix are equal. Therefore p(M−1) = M. ∎

**Lemma 2 (trimming).** Let u = K(s, e] be a factor whose maximal runs, as a word, number at least three. Delete its first and last maximal run. What remains consists of complete runs of K, say runs α+1, …, β, so it equals K(P(α), P(β)]. The list of their lengths is the factor u′ = K(α, β] of K, with |u′| = β − α ≥ |u|/2 − 2.

*Proof.* An interior maximal run of u is bounded inside u by letters different from its own, so it is a complete run of K. Runs of K have length at most 2, so u has at least |u|/2 maximal runs. ∎

Call u′ the *trim* of u. Lemma 2 records it by its two end cuts α, β at the level of run indices.

Suppose u = K(s,e] and v = K(s̄,ē] satisfy v = Ru or v = CRu. Their maximal runs then correspond in reverse order with equal lengths; complementation does not change lengths. So the trims satisfy v′ = Ru′. The cuts are mirrored too: if u′ = K(α,β] and v′ = K(ᾱ,β̄], then for 0 ≤ k ≤ β − α the cut α + k of u′ corresponds to the cut β̄ − k of v′. Summing equal lengths,

  P(α+k) − P(α) = P(β̄) − P(β̄−k).    (1)

So mirrored cuts at the level of u′ go to mirrored cuts at the level of u. If instead v = u or v = Cu, the runs correspond in the same order, v′ = u′, and corresponding cuts are α+k and ᾱ+k.

## 3. The theorem

**Theorem.** Suppose V < ∞.
- (a) If w and CRw are both factors of K, then |w| < 4^{V+1}.
- (b) If w and Cw are both factors of K, then |w| < 2^{V+2}.
- (c) If w has even length, and w and Rw are both factors of K occurring right after cuts of the same parity, then |w| < 4^{V+1}.

The two occurrences may be anywhere, and they may overlap.

*Proof of (a).* Put u₀ = w and v₀ = CRw (as occurrences). For k ≥ 0 let u_{k+1}, v_{k+1} be the trims of u_k, v_k. By Lemma 2 and the remark after it, v_k = Ru_k for every k ≥ 1. Let h be such that |w| ≥ 4·2^h. By induction on k, the trims exist and |u_k| + 4 ≥ (|w| + 4)/2^k. For k < h this gives |u_k| ≥ 5, so u_k has at least three maximal runs (runs have length ≤ 2) and Lemma 2 applies to it. For k = h it gives |u_h| ≥ 1. We show h ≤ 2V − 1, which proves (a): taking h = 2V shows |w| ≥ 4^{V+1} is impossible.

Let a be the left end cut of u_h and d the right end cut of v_h. For 0 ≤ j ≤ h−1, the cuts P^j(a) and P^j(d) are mirrored cuts of the pair (u_{h−j}, v_{h−j}). This holds at j = 0 by definition, and inductively by (1).

Fix j ≤ h−1 and put k = h − j ≥ 1, c = P^j(a), c̄ = P^j(d). These are mirrored cuts of (u_k, v_k), and c is not the right end of u_k (for j = 0 because u_h is nonempty; for j ≥ 1 because c is the left end of the nonempty part of u_k that is expanded from u_{k+1}). By (R1), the letter just right of P(c) is the first letter of run c+1, and it is 1 + (c mod 2). This run is the first run of the part of u_{k−1} that begins at P(c). By (1) and the reversal of runs, its mirror in v_{k−1} is the run c̄. By (R2), the last letter of run c̄ is 2 − (c̄ mod 2). These two letters are mirrored letters of the pair (u_{k−1}, v_{k−1}).
- If k − 1 ≥ 1, then v_{k−1} = Ru_{k−1}, so the letters are equal: 1 + (c mod 2) = 2 − (c̄ mod 2), that is, c + c̄ is odd.
- If k − 1 = 0, then v₀ = CRu₀, so the letters are complementary: 1 + (c mod 2) = 1 + (c̄ mod 2), that is, c + c̄ is even.

Since bit j of x(a) is P^j(a) mod 2: x(a) and Cx(d) agree on bits 0, …, h−2 and differ at bit h−1.

Now let S = {x(c)} ∪ {Cx(c)}. It is σ-closed and |S| ≤ 2V. The elements x(a) and Cx(d) of S are distinct and agree on their first h − 1 bits. By Lemma 1, h − 1 ≤ |S| − 2 ≤ 2V − 2. ∎

*Proof of (b).* Run the same construction with u₀ = w and v₀ = Cw (the trims exist up to level h for the same reason as in (a)). By the remark after Lemma 2, v_k = u_k for k ≥ 1, and corresponding cuts are in the same order. Let a, ā be the left end cuts of u_h, v_h; then P^j(a), P^j(ā) are corresponding cuts of (u_{h−j}, v_{h−j}). By (R1) the letters just right of P^{j+1}(a) and P^{j+1}(ā) are 1 + (P^j(a) mod 2) and 1 + (P^j(ā) mod 2). They are corresponding letters of (u_{h−j−1}, v_{h−j−1}): equal if h − j − 1 ≥ 1, complementary if h − j − 1 = 0. So x(a) and x(ā) agree on bits 0, …, h−2 and differ at bit h−1. Both lie in the σ-closed set of V columns, so by Lemma 1, h − 1 ≤ V − 2. With |w| ≥ 4·2^h this gives |w| < 4·2^V = 2^{V+2}. ∎

*Proof of (c).* Let w = K(α, β] and Rw = K(ᾱ, β̄] with α ≡ ᾱ (mod 2) and |w| = β − α even. Expand both to the level below: K(P(α), P(β)] and K(P(ᾱ), P(β̄)]. Their runs have lengths w and Rw, so they correspond in reverse order with equal lengths, and both expansions have the same length, which is at least |w|.
- By (R1), the first letter of the first expansion is 1 + (α mod 2).
- By (R2), the last letter of the second is 2 − (β̄ mod 2) = 2 − (ᾱ mod 2) = 2 − (α mod 2), since β̄ − ᾱ = |w| is even.

These letters are complementary. Runs alternate letters, so the second expansion is the reversed complement of the first. By (a), |w| ≤ P(β) − P(α) < 4^{V+1}. ∎

**Corollary.** If for infinitely many n the word K has a factor w of length n with CRw also a factor, or with Cw also a factor, then V = ∞, so K is not morphic. In particular, if the set of factors of K is closed under complementation, or under w ↦ CRw, then K is not morphic.

*Proof.* By the Theorem and §1. ∎ (For closure under complementation or under w ↦ CRw the conclusion also follows from known results; see Prior art.)

## 4. Remarks

1. The existence of arbitrarily long complementary factor pairs is equivalent to the existence of arbitrarily long common factors starting after cuts of opposite parity. Trimming a pair w, Cw gives equal words at opposite-parity cuts. Conversely, expanding a common factor at opposite-parity cuts gives two complementary words, by (R1). By Theorem A of the cited note (condition 1 there), the latter holds iff K is not morphic. So the complement half of the Corollary is an equivalence: K is not morphic iff K has arbitrarily long factor pairs w, Cw.
2. Bound (a) needs only one pair of occurrences per length. It does not assume recurrence, positive frequency, or minimality.
3. The theorem says nothing about words w with Rw a factor at cuts of opposite parity, which is the other orientation in (c).

## 5. Computation

`code/verifyreverse.py` (Python 3, about 1 second) takes the first 2^16 letters of K and, for m = 8, 16, …, 256, finds pairs of length-m factors with Rw at the same parity. For each pair whose full expansion fits in the sample, it checks:
- that the expansions are reversed complements (proof of (c));
- after each trimming round, that the trims are reversals;
- for every j, the parity pattern "c + c̄ odd for levels ≥ 2, even at level 1" of the proof of (a).

It prints the maximal symbol, m, the number of pairs checked, and the deepest level reached. The same code runs on the control sequence over {1,3} (the self-reading sequence 1,3,3,3,1,1,1,3,3,3,…). There every letter is odd, so P(c) ≡ c (mod 2) and only two columns occur. The program finds no pairs there. `check.sh` compares the output with `expected/verifyreverse.out`.

The computation checks the parity pattern on actual data. The theorem itself does not depend on it.

## References
- [CH1] J. Cassaigne, R. Henry, The complexity of smooth words over binary alphabets, arXiv:2603.10733.
- [CH2] J. Cassaigne, R. Henry, Smooth sequences over two letters of same parity, arXiv:2611.38850.
- [D] F. M. Dekking, On the structure of self-generating sequences, Séminaire de Théorie des Nombres de Bordeaux, 1980–81, exposé 31.
- [DC] A. Della Corte, Kolakoski sequence: links between recurrence, symmetry and limit density, Open J. Discrete Appl. Math. 4 (2021), 29–44; arXiv:2002.08306.
- [DK] M. Dekking, M. Keane, Two-block substitutions and morphic words, arXiv:2202.13548.
- [Dv] R. Devyatov, On subword complexity of morphic sequences, arXiv:1502.02310.
- [MWW] A. C. Mitchell, J. J. Walton, M. F. Whittaker, Self-similarity and chain mixing of the full Kolakoski shift, arXiv:2611.06878.
- [P] J.-J. Pansiot, Complexité des facteurs des mots infinis engendrés par morphismes itérés, ICALP 1984, Lecture Notes in Comput. Sci. 172, 380–389.
- [W] W. D. Weakley, On the number of C^∞-words of each length, J. Combin. Theory Ser. A 51 (1989), 55–62.
