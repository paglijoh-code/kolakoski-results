# Does almost every smooth sequence contain every smooth word?

**Author:** Johnny Paglino

*Version 1 (24 December 2026).*

**Abstract.** *In plain words.* Take a row of 1s and 2s and replace each letter by a run of that length, with 1s and 2s in turn. Do this again and again. Sequences that can be read backwards through all these steps are called smooth; the words in them are the smooth words. The Kolakoski sequence is one of them. Dekking conjectured that it contains every smooth word. Here we ask an easier question that is also open: *does a random smooth sequence contain every smooth word?* Call such a sequence full.

There are only two cases: almost every sequence is full, or almost none is. We give tests that decide between them. They ask whether the first n letters occur again, or whether their mirror image occurs, somewhere in the sequence. **If the mirror image of the first n letters occurs in the sequence with a probability that does not tend to 0, then almost every sequence is full** (Theorem 1). A second test looks at how copies of the first n letters lie to each other (Theorem 2). For sequences built with fair coins we reduce the question to a statement about parities: **it is enough that one parity keeps more than 2/5 of a bit of uncertainty when all colours and all other parities are known** (Theorem 3). We prove one step towards this (Theorem 4) and name the two gaps that remain.

**What this note does not give.** It does not answer the question: no lower bound that holds for all n is proved for any of these probabilities or entropies. It says nothing about the Kolakoski sequence, which is one single sequence. Dekking's conjectures stay open, and so does the question whether Dekking's law is ergodic.

**Status.** All four theorems are proved by hand, from results of our earlier notes that are named where they are used. *Reading.* The source texts of the four theorems were each checked by at least one AI reader other than the author of the text; these readers were not blind. The present text was then read in full by a blind AI referee, who rebuilt every proof, including Lemma 5 and the single-row forms of Theorems 1 to 3, opened the cited statements in our own notes, and tested Lemma 2, formula (1) and the formula for the flips on small cases with a program. No false step was found. The referee asked for additions, mainly a proof that expansions of rows are rows, the readability arguments in Lemma 5, and a new argument in the paragraph on the letters 1 and 3. These additions were then checked, each in its place, by a second AI reader, who also read Lemma 5 with its proof and the proof of Theorem 3(a) in full. This reading was not blind: the reader knew the referee's report, and had earlier refereed a version of [FL], from which Lemmas 2 and 5 come. No false step was found. The reader also compared the later remarks on our own notes with these notes. The small corrections of wording that this reader asked for were not read again. The paper [De] was not opened. A short search on arXiv and in our own notes was made on 24 December 2026; several older papers could not be opened (named in Section 7).

**Disclosure.** This result was discovered with AI research tools, directed by the author.

---

## 1. Definitions

**Expansions and tiles.** All words and sequences are over {1,2}. For a word or sequence w let E_c(w) be the sequence of runs with the lengths w₀, w₁, … and with alternating letters, the first one c. Write c̄ = 3 − c, and w̄ for w with 1 and 2 exchanged. Then E_{c̄}(w) is the complement of E_c(w). For a word V and v = v₁…v_n let W_n(V; v) be the result of n expansions, the j-th with first letter v_j. If V is a single letter this is a *tile* of height n.

**Smooth sequences.** X is the set of two-sided sequences x whose sequence Δx of run lengths, that of Δx, and so on, are all over {1,2}. The run that contains site 0 gets the index 0 in Δx. The words that occur in points of X are the *smooth words*. Every tile is smooth, and every smooth word occurs in a tile [OM, Lemma 0.2]. A sequence is *full* if it contains every smooth word. So it is full if and only if it contains all tiles. If it contains all tiles of height h + 1, it contains all tiles of height h, since W_{h+1}(1; cv) = W_h(c; v).

**Dekking's law** ν [De] is the shift-invariant probability on X for which, for every h, the tile of height h that covers site 0 and the place of site 0 in it are uniform on all 2·3^h pairs. It is invariant under complement and under the reflection R, (Rx)_i = x_{−1−i}. Every smooth word has positive ν-probability. Let Q be the law with the density 2x₀/3 with respect to ν. Then Q is the law of Δx if x has the law ν. The map Δ preserves Q and is ergodic for Q [UR, §1], [KC, proof of Theorem 6]. Q and ν have the same null sets. As the densities at x and x̄ add up to 2, **Q(A) = ν(A) for every event A that does not change under complement.**

If ν is ergodic, or if X is minimal, then almost every x is full. Both hypotheses are open; Dekking conjectured that X is minimal and that ν is the only invariant law. A hypothesis that minimality implies, also open, is alternative I of [DZ, Theorem 1]. Equivalently, every Δ-invariant probability on X, and so also Q, is carried by full sequences [DZ, Corollary 1.1]. We know no converse.

**Fair colours.** Let β = (β₁, β₂, …) be independent fair letters. For fixed β the words W_n(1; β_n…β₁) are beginnings of each other: if β_{n+1} = 1 the next word is the same, and if β_{n+1} = 2 it is W_n(2; β_n…β₁), which begins with W_n(1; β_n…β₁). Almost surely their lengths tend to infinity. Let Φ(β) be their limit, a one-sided sequence. So Φ(β) = E_{β₁}(Φ(σβ)) with σβ = (β₂, β₃, …), and β_i is the first letter of the i-th row from below. Exchanging β₁ gives the complement of Φ(β). The Kolakoski sequence without its first letter 1 is Φ(2,2,2,…), one single point; nothing below says anything about single points.

**Flips.** Write a second letter 1 behind the first one: W_n(11; v) = W_n(1; v)W_n(1; Av). This defines a map A of {1,2}ⁿ. The first letter of row j changes if and only if the number of runs passed in this row, |W_{j−1}(1; v)|, is odd. This number depends on v₁, …, v_{j−2} only. So A is a bijection. Counted from below, with v = β_n…β₁, the letter β_i changes if and only if τ_i = 1, where

τ_i = τ_i^{(n)} = |W_{n−i}(1; v)| mod 2 for i ≤ n, and τ_i = 0 for i > n.

We write β + τ for the sequence in which β_i is exchanged where τ_i = 1. Since A is a bijection, β + τ^{(n)} is again fair. A *limit law* Λ is a limit of the laws of (β, τ^{(n)}) along some n → ∞, or of their averages over n ≤ N along some N → ∞ (then we call it an *averaged* limit law). Under every limit law β is fair and β + τ is fair.

## 2. Results

> **Theorem 1 (mirror test).** Either ν-almost every x is full, or ν-almost no x is. Let m_n be the ν-probability that the mirror image x_{n−1}…x₁x₀ of the first n letters occurs somewhere in x. In the first case m_n = 1 for all n. In the second case m_n → 0.

So one constant c > 0 with m_n ≥ c for infinitely many n would prove that almost every x is full. The copy may be at any distance.

For two sites i < j of a row the *label difference* is (number of 1s, number of 2s) in x_i…x_{j−1}, modulo 2, an element of F₂².

> **Theorem 2 (label test).** Let V_n be the event that the word x₀…x_{n−1} has two further copies in x such that the three copies have pairwise different label differences from site 0. Let O_n be the event that it has a copy at an odd distance from site 0. If ν-almost every x is full, then ν(V_n) = ν(O_n) = 1 for all n. If not, then ν(V_n) → 0 and lim ν(O_n) ≤ 1/2.

> **Theorem 3 (fair colours).** (a) Let Λ be a limit law with H_Λ(τ₁ | β, τ₂, τ₃, …) > 2/5, entropy in bits. Then Φ(β) is full for almost every β.
> (b) Such a law exists if there is a c > 2/5 such that for every k the inequality H(τ₁^{(n)} | β₁…β_k, τ₂^{(n)}…τ_k^{(n)}) ≥ c holds for infinitely many n.
> (c) If Φ(β) is full for almost every β, then for any two smooth words u and w some smooth word contains u and, to the right of it, w. That is, X is topologically transitive.

The conclusion of (c) also holds if ν-almost every x is full: such an x contains u, and by Poincaré recurrence it contains w again and again to the right of it.

The fair law on colours is not the law ν, and we do not know whether one of the two answers implies the other.

> **Theorem 4 (flips that are read off from the colours).** (a) Let Λ be an averaged limit law under which τ is a function of β. Then τ = 0 almost surely.
> (b) If the averages (1/N)·Σ_{n≤N} Pr(|W_n(1; v)| is odd), v fair, do not tend to 0, then some averaged limit law has H_Λ(τ₁ | β) > 0.

**The two gaps.** To use Theorem 3 one would have to

1. exclude the law without flips: show that |W_n(1; v)| is odd with a probability that does not tend to 0;
2. pass from "τ₁ is not a function of β" to "τ₁ is not a function of β and the higher flips τ₂, τ₃, …", with more than 2/5 of a bit.

Both are open. Gap 1 cannot be avoided: if the probability in 1 tends to 0, then τ₁ = 0 under every limit law, and the entropy in Theorem 3 is 0.

## 3. Locks

A *row* is here a one-sided or two-sided sequence that contains both letters and in which every word occurs infinitely often to the right. ν-almost every x is a row (Poincaré). Let α, ϑ and λ = α + ϑ be the three nonzero linear functions on F₂²: number of 1s, number of 2s, length, all modulo 2. A word v of a row y is an *ℓ-marker* if ℓ = 0 for the label difference of any two copies of v in y. Let F(y) consist of 0 and of the ℓ that have a marker. A word that contains an ℓ-marker is an ℓ-marker; so F(y) is a subspace. Its *type* is one of

0 = {0}, A1 = {0, α}, A2 = {0, ϑ}, P = {0, λ}, T = {0, α, ϑ, λ}.

The type depends only on the set of words of y. Complement exchanges A1 and A2 and keeps the other types. A row is *closed* if with every word u it contains ū.

> **Lemma 1 (no lock).** If a row y has type 0, then every row obtained from y by h expansions contains all tiles of height h, for every h.

*Proof.* Let B₀ be the set of words that contain both letters. Let B_{s+1} be the set of words that contain two pairs of copies of words of B_s, each pair two copies of one word, with linearly independent label differences. By [DZ, Lemma 0.5], if a word V ∈ B_{2^h−1} occurs in y, then every row obtained from y by h expansions contains all tiles of height h. Now y has a word in B₀. Let v ∈ B_s be a word of y. If all label differences between copies of v were on one line of F₂², some ℓ ≠ 0 would vanish on them, and F(y) ≠ {0}. So there are two pairs of copies with independent label differences, and a word of y that contains both pairs is in B_{s+1}. By induction y has words in all B_s. ∎

For a word v of y let v^c be the word E_c(v) with one more letter at each end, different from its neighbour. The two outer letters show where the first and the last run end. So the copies of v^c in x = E(y) correspond to the copies of v in y whose first run in x has the letter c. (At the beginning of a one-sided row one copy may be lost. This changes nothing, because every word comes back.)

*An expansion x of a row y is a row.* A word of x lies in some v^c, where v is a word of y with a copy whose first run in x has the letter c. Choose a word u of y that contains this copy of v and, if v has two copies in y at an odd distance, two such copies. Then every copy of u in y contains a copy of v whose first run in x has the letter c. As u comes back infinitely often, so does v^c.

> **Lemma 2 (one expansion).** Let the row x be an expansion of the row y.
> (a) x is closed if and only if λ ∉ F(y).
> (b) If α ∈ F(y) or ϑ ∈ F(y), then λ ∈ F(x).
> (c) If λ ∈ F(y) and λ ∈ F(x), then y has type T.
> (d) If x has type A1 or A2 and y does not have type 0, then y has type P.

*Proof.* (a) If v is a λ-marker of y, all copies of v have the same first letter c in x, since the letters of the runs alternate. So x contains v^c and not its complement. If λ ∉ F(y), every word v of y has two copies at an odd distance, and x contains v^1 and v^2. Every word of x lies in some v^c, so its complement occurs too.

(b), (c) Two copies of v^c correspond to two copies of v at an even distance. So their label difference r in y satisfies α(r) = ϑ(r). The distance of the two copies in x is a sum of the letters between, so it has the parity α(r). In (b) let v be a marker for α or ϑ. Then α(r) = ϑ(r) = 0, the distance is even, and v^c is a λ-marker of x. In (c) take v so long that it contains a λ-marker of y and that v^c contains a λ-marker of x, for the one letter c that is possible. Then any two copies of v have α(r) = 0 and ϑ(r) = 0.

(d) λ ∉ F(x). By (b) neither α nor ϑ is in F(y). As F(y) ≠ {0}, F(y) = {0, λ}. ∎

## 4. Proofs of Theorems 1 and 2

**Two cases.** Let x be full and w smooth. Then w^1 is smooth, so it occurs in x, and w occurs in Δx. So {x full} ⊂ {Δx full}. Both events have the same Q-probability, and Δ is ergodic for Q. So the probability is 0 or 1.

**Theorem 1.** If x is full, it contains the mirror image of each of its words, since the mirror image of a smooth word is smooth. So m_n = 1 in the first case. The events in the definition of m_n decrease. Suppose that m_n does not tend to 0. For almost every x each word of x occurs in x₀x₁x₂…. So with positive probability the set of words of x is closed under mirror images. Call such an x *symmetric*. If x is symmetric, so is Δx: the mirror image of v^c is the mirror image of v with the superscript 1 or 2. As before, {x symmetric} ⊂ {Δx symmetric} gives probability 0 or 1. So almost every x is symmetric.

*From mirror image to complement.* Let B₂ be the set of the z ∈ X for which a run starts at site 0 both in z and in Δz. The orbit of almost every x visits B₂, with gaps at most 4. R and C map B₂ to itself. By [KC, (2.3) and Lemma 3] there is an involution I of B₂, a homeomorphism by its formula, that commutes with the first return map of the shift to B₂ and preserves ν(· | B₂), and with

(IR)² = C on B₂,  C the complement.

For a closed shift-invariant set Y ⊂ X let I[Y] be the union of the shifts of I(Y ∩ B₂). It is closed and shift-invariant (three further shifts of I(Y ∩ B₂) are enough, because I commutes with the return map), and I[Y] ∩ B₂ = I(Y ∩ B₂). If Y is the orbit closure of z ∈ B₂, then I[Y] is the orbit closure of Iz. For ν-almost every z ∈ B₂ both z and Iz are symmetric, because I preserves null sets. For the orbit closure Y of such a z this says RY = Y and R(I[Y]) = I[Y]. So CY = I[R(I[RY])] = I[R(I[Y])] = I[I[Y]] = Y. Hence almost every x is closed.

*From complement to all tiles.* Q and ν have the same null sets, and Δ preserves Q. So for almost every x all rows x, Δx, Δ²x, … are closed. Δ^h x contains both letters. If Δ^j x contains all tiles of height h − j, then Δ^{j−1}x contains at least one of the two expansions of each of them, and with it the other one. So x contains all tiles of height h, for every h, and x is full. ∎

**Theorem 2.** *Almost every x full.* Then all rows Δ^h x are full, hence closed, for almost every x. By Lemma 2(a) λ ∉ F(Δx) almost surely. As Δ preserves Q, λ ∉ F(x) almost surely. By Lemma 2(b) neither α nor ϑ is in F(Δx), so not in F(x) either. So x has type 0 almost surely. If V_n fails, the label differences of the copies of x₀…x_{n−1} from site 0 lie on a line. So do the differences between any two copies, and x has a lock. If O_n fails, x₀…x_{n−1} is a λ-marker. So V_n and O_n have probability 1.

*Almost no x full.* By Lemma 1 and stationarity, for every h

Q(x contains all tiles of height h) ≥ Q(Δ^h x has type 0) = Q(x has type 0).

The events on the left decrease to {x full}. So type 0 has probability 0. Almost every x has a marker for some ℓ ≠ 0, and for all large n the word x₀…x_{n−1} contains it. Then V_n fails. So ν(V_n) → 0. For almost every x the event O_n holds for all n if and only if λ ∉ F(x), that is, x has type A1 or A2. Let a be the Q-probability of this. By Lemma 2(d) Δx then has type P. So type P has a Q-probability at least a. The two events are disjoint, and a ≤ 1/2. The event λ ∉ F(x) does not change under complement, so a is also its ν-probability, and lim ν(O_n) = a. ∎

## 5. Proof of Theorem 3

For a word w let I_w(β) = 1 if w occurs in Φ(β), and 0 otherwise.

> **Lemma 3 (crossing).** The probability that w occurs in exactly one of W_n(1; v) and W_n(1; Av), v fair, tends to 0. Under every limit law I_w(β + τ) = I_w(β) almost surely, for all words w.

*Proof.* Let a_n and b_n be the probabilities that w occurs in W_n(1; v) and in W_n(2; v). As W_{n+1}(1; cv) = W_n(c; v), a_{n+1} = (a_n + b_n)/2. As W_n(1; v) is a beginning of W_n(2; v), a_n ≤ b_n. So a_n increases to a limit a, and b_n = 2a_{n+1} − a_n → a. Now W_{n+1}(2; 1v) = W_n(1; v)W_n(1; Av), and W_{n+1}(2; 2v) contains W_n(2; v). So w occurs in at least one of W_n(1; v), W_n(1; Av) with probability at most 2b_{n+1} − b_n → a. Since A is a bijection, it occurs in each of the two with probability a_n → a. This gives the first statement. The indicators of "w occurs in W_n(1; β_n…β₁)" increase to I_w(β), so they converge in mean. The same holds at β + τ^{(n)}, which is fair. So E|I_w(β + τ^{(n)}) − I_w(β)| → 0. Approximate I_w in mean by a function of finitely many letters, and pass to the limit law, or to averages. ∎

> **Lemma 4.** For almost every β all sequences Φ(σ^i β), i ≥ 0, are rows.

*Proof.* It is enough to treat i = 0. Let w occur in Φ(β). Choose n₁ < n₂ < … for which the probabilities in Lemma 3 have a finite sum. By the Borel–Cantelli lemma, for all large k the word w occurs in W_{n_k}(1; v) if and only if it occurs in W_{n_k}(1; Av), with v = β_{n_k}…β₁. For infinitely many k moreover β_{n_k+1} = 1. Then Φ(σ^{n_k}β) begins with the letter 1, and a second letter follows. So Φ(β) begins with W_{n_k}(1; v)W_{n_k}(1; Av). The first of these words contains w for large k, and so does the second. The lengths tend to infinity. ∎

> **Lemma 5.** Let y be a row of type A1, let x be an expansion of y, and x′ one of ȳ. If x has type P, then an expansion of x or an expansion of x′ has type 0.

The proof is at the end of this section.

**Proof of (a).** *Closed rows.* Let θ(β, τ₂, τ₃, …) be the conditional probability of τ₁ = 1 under Λ, and let U be the event 0 < θ < 1. The entropy of one bit is at most 1, and it is 0 off U. So Λ(U) > 2/5. Let B be the set of the β for which U has positive conditional probability given β. Its probability is also larger than 2/5. For a word w put f_w = I_w − I_{w̄}. If β₁ is exchanged, Φ(β) becomes its complement, so f_w changes its sign. By Lemma 3 f_w(β + τ) = f_w(β). For almost every β ∈ B there are τ₂, τ₃, … for which this holds with τ₁ = 0 and with τ₁ = 1. The two points β + τ differ in the first letter only. So f_w(β) = −f_w(β) = 0. This holds for all w. Therefore

Pr(Φ(β) is closed) > 2/5.

*Two cases.* If Φ(β) is full, so is Φ(σβ), as in Section 4. The shift σ preserves the fair law and is ergodic. So Φ(β) is full with probability 0 or 1. Suppose the probability is 0.

*Types.* Φ(β) is the result of h expansions of Φ(σ^h β). As in Section 4, Lemma 1 shows that type 0 has probability 0. Let a, p, t be the probabilities that Φ(β) has type A1 or A2, type P, type T; so a + p + t = 1. By Lemma 2(a) Φ(β) is closed if and only if Φ(σβ) has type A1 or A2. So a > 2/5. By Lemma 2(d) Φ(σβ) has type P whenever Φ(β) has type A1 or A2, so p ≥ a. (So a ≤ 1/2, without Lemma 5.) Exchanging β₁ exchanges A1 and A2, so each of them has probability a/2. If y = Φ(σβ) has type A1, then x = Φ(β) has type P or T by Lemma 2(b). Suppose that type P has positive probability here. The types 0 and P do not change under complement. So for each such y both expansions of y have type P, and Lemma 5 can be applied to each of them with each expansion x′ of ȳ. Where it gives one expansion of type 0, the other one has type 0 too. Hence all twofold expansions of y, or all twofold expansions of ȳ, have type 0. The sequence y′ = Φ(σ²β) has the same law as y, this law does not change under complement, and Φ(β) is a twofold expansion of y′. So Φ(β) would have type 0 with positive probability, a contradiction. Hence x has type T almost surely, and t ≥ a/2. Together 1 ≥ a + a + a/2, and a ≤ 2/5, a contradiction. ∎

**Proof of (b).** Let H_k(n) be the entropy in (b). It does not increase in k. Choose n₁ < n₂ < … with H_k(n_k) ≥ c, and a limit law Λ along a subsequence. For fixed k and all j ≥ k we have H_k(n_j) ≥ H_j(n_j) ≥ c. Entropies of finitely many letters are continuous in the law. So H_Λ(τ₁ | β₁…β_k, τ₂…τ_k) ≥ c for every k, and by martingale convergence H_Λ(τ₁ | β, τ₂, τ₃, …) ≥ c > 2/5. ∎

**Proof of (c).** Let u and w be smooth. For large n the probability that u occurs in W_n(1; v) is larger than 1/2, and the same holds for w in W_n(1; Av), since A is a bijection. So both hold for some v. The word W_n(1; v)W_n(1; Av) = W_{n+1}(2; 1v) is a tile. ∎

The number 2/5 is the limit of this argument. A stationary chain of types with the steps P → A1 or A2, A1 → T → P, A2 → P satisfies all rules used here, and has a = 2/5.

**Proof of Lemma 5.** Let y = y₀y₁… be the row from some site on. A function u: ℕ → {1, −1} is *readable* on y if for some word v of y the value u(i) is given by one rule from the part of y that begins at i and ends with the next copy of v that begins at i or later. Products and forward shifts i ↦ u(i + 1) of readable functions are readable. Put χ₁(1) = −1, χ₁(2) = 1 and χ₂ = −χ₁.

(R) *α ∈ F(y) if and only if there is a readable g with g(i + 1) = χ₁(y_i)g(i); the same holds for ϑ with χ₂, and for λ with the constant −1.* Given a marker, let g(i) be the sign of ℓ on the part from i to its next copy. Conversely g has the same value at all copies of v, so ℓ vanishes between them.

Suppose that x has type P and that no expansion of x or of x′ has type 0. As y has type A1, x and x′ are closed (Lemma 2(a)). So every rule that is readable on x can be applied to the expansion of y_iy_{i+1}… with either first letter c. It gives a function G(i, c), readable on y for each c. To see this, let the rule use the word m of x. Then m lies in u^{c′} for a word u of y and a letter c′. As λ ∉ F(y), some word V of y contains two copies of u at an odd distance, neither at an end of V. So m occurs in E₁(V) and in E₂(V), and the part of y from i to the end of the next copy of V determines G(i, c). The finite words that are used occur in x, because x is closed. In x the pair (i, c) is followed by (i + 1, c̄). Identities between a value and the next ones pass from x to all (i, c), since a violation would be seen in a finite word.

(E) *Let G be readable with G(i + 1, c̄) = G(i, c) for all i, c. Then G is constant.* It is constant on {i + c even} and on {i + c odd}. As λ ∉ F(y), a long word v has two copies in y at places i, i′ at an odd distance. If v is long enough for the rule, G(i, 1) = G(i′, 1). The two pairs lie in different classes.

*Step 1.* Let x₂ be an expansion of x, and let a(j) be the letter of its run number j. By (R) for x and λ, (−1)^{a(j)} is a readable function on x, up to a constant sign. If λ ∈ F(x₂), then x has type T by Lemma 2(c). So x₂ has a lock ℓ = α or ϑ; let e = 1 or 2 be the letter that ℓ counts. Take the function of (R) for x₂ at the beginnings of the runs. This gives a readable H on x with H(j + 1) = ψ(j)H(j), where ψ(j) = −1 if x_j = 1 and a(j) = e, and ψ(j) = 1 otherwise. (H is readable on x. The letter a(j) is. Choose a λ-marker V of x that contains, in the interior, a place over which the word used by the rule on x₂ stands. All copies of V have the same first letter in x₂, so this word occurs in the expansion of every copy of V.) Multiply ψ over one run of x, of length y_i and with letter c:

- c = 2: the product is 1.
- c = 1, y_i = 2: a(j) takes both values, and the product is −1.
- c = 1, y_i = 1: the product is −1 if a = e at this place, and 1 otherwise.

Let g be the function of (R) for y and α. The function (−1)^a at the beginning of the run (i, c) satisfies G(i + 1, c̄) = χ₁(y_i)G(i, c), and so does (i, c) ↦ g(i). By (E) their quotient is constant. So the product in the third case is s·g(i) with a constant s = ±1. For h(i) = H(i, 1) we get, going over the runs (i, 1) and (i + 1, 2),

h(i + 2) = κ(i)h(i), κ(i) = s·g(i) if y_i = 1, and κ(i) = −1 if y_i = 2.

*Step 2.* The row ȳ has type A2, and λ ∈ F(x′) by Lemma 2(b). If x′ had a second lock, it would have the lock α. The products of the function in (R) over the runs of x′ are χ₁(ȳ_i) for c = 1 and 1 for c = 2. So there would be a readable k with k(i + 2) = χ₁(ȳ_i)k(i). Then k(i)k(i + 1) would be a function as in (R) for α on ȳ, against type A2. So x′ has type P, and Step 1 applies to x′ and ȳ, with one change: here G(i, c) = (−1)^c g(i) satisfies G(i + 1, c̄) = χ₁(ȳ_i)G(i, c). We get a readable k with

k(i + 2) = κ′(i)k(i), κ′(i) = −1 if y_i = 1, and κ′(i) = s′·g(i) if y_i = 2, s′ = ±1.

*Step 3.* Put u = hk. Then u(i + 2)u(i) = −s·g(i) if y_i = 1, and −s′·g(i) if y_i = 2. Let z(i) = u(i)u(i + 1).

- If s = s′, then g(i) = −s·u(i)u(i + 2), and χ₁(y_i) = g(i)g(i + 1) = z(i)z(i + 2). Put w = z.
- If s = −s′, then u(i)u(i + 2) = s·χ₁(y_i)g(i) = s·g(i + 1), and z(i)z(i + 2) = g(i + 1)g(i + 2) = χ₁(y_{i+1}). Put w(i) = χ₁(y_i)z(i + 1). Then w(i + 2) = χ₁(y_{i+2})z(i + 3) = z(i + 1) = χ₁(y_i)w(i).

In both cases w is readable on y and w(i + 2) = χ₁(y_i)w(i). At the beginning of the i-th run of x put G = w(i) if its letter is 1, and G = w(i + 1) if its letter is 2. Inside a run change the sign after each letter 1. By the products in Step 2 this function satisfies the equation in (R) for x and α. It is readable on x: at every site its value follows from the letters of x up to the next beginning of a run and from the value there, which is given by w at a known place. (The rule uses a word V^c of x, where V is a word of y that serves for i ↦ w(i) and for i ↦ w(i + 1).) So α ∈ F(x), and x does not have type P. ∎

## 6. Proof of Theorem 4

Let B be the map of {1,2}ⁿ given by crossing one letter 2: W_n(21; v) = W_n(2; v)W_n(1; Bv). The first row below a letter 1 is one letter c, and below a letter 2 it is cc, where c is the first letter of v. So for c ∈ {1,2} and v ∈ {1,2}ⁿ, with A₁ = A and A₂ = B,

A(cv) = c̄·A_c v,  B(cv) = c̄·A_c² v.  (1)

For a map G of the strings let Λ^G be the limit of the averages over n ≤ N of the laws of (β, Gβ), read from below, along N = N_j. Pass to a subsequence such that the limits exist for G = A, B, A², B² and for the triple (β, Aβ, A²β). In (1) the letter c is fair and independent of v, and on finitely many letters from below it is not seen if n is large. A shift of n by 1 changes an average by O(1/N). So

Λ^A = ½(Λ^A + Λ^B), Λ^B = ½(Λ^{A²} + Λ^{B²}), and hence Λ^A = Λ^B = ½(Λ^{A²} + Λ^{B²}).  (2)

(a) Let τ be a function of β under Λ. Then there is a Borel map S with Aβ = Sβ, that is, y = Sx almost surely for the limit (x, y, z) of the triples. As A is a bijection at each height, (Aβ, A²β) has the law of (β, Aβ). So (y, z) has the law Λ^A, and z = Sy = S(Sx) almost surely. (S preserves the fair law, since y is fair. So S∘S is well defined up to null sets.) By (2) Λ^{A²} ≤ 2Λ^A. So the pair (x, z) also satisfies z = Sx almost surely. Hence S(Sx) = Sx, and Sx is fair. So S is the identity almost everywhere, and τ = 0.

(b) τ₁^{(n)} is the parity of |W_{n−1}(1; v)|. If the averages do not tend to 0, some averaged limit law has Λ(τ₁ = 1) > 0. By (a) τ is not a function of β. So H_Λ(τ_i | β) > 0 for some i. For j ≥ i the number τ_j^{(n)} depends only on letters β_m with m > i. So β₁, …, β_{i−1} are independent of (β_i, τ_i, β_{i+1}, τ_{i+1}, …) under Λ, and H_Λ(τ_i | β) = H_Λ(τ_i | β_i, β_{i+1}, …). An averaged limit law does not change if the first pair (β₁, τ₁) is deleted, because this is a shift of n by 1. So the last entropy is H_Λ(τ₁ | β). ∎

## 7. A control, and earlier work

**Letters 1 and 3.** Over {1,3}, as over any two letters of the same parity, no row is full [CH, Corollary 1.34], and the tests must fail there. All run lengths are odd, so in a smooth row the runs of 1s begin at places of one parity. Hence the word 31 is a λ-marker in every smooth row, and by the argument of Lemma 2(a) no expansion of such a row is closed. Every tile is a palindrome, so with probability 1 the mirror image of the first n letters occurs, but this proves nothing. So there is no map I with all the properties used in Section 4: with such a map the proof of Theorem 1 would show that almost every row is closed. The proof of Lemma 2(c) breaks down too: the parity of a distance in x is no longer the number of 1s in y. Theorem 4(a) becomes false: every flip is τ_i = 1. In its proof 2 is replaced by 3, and one only gets S³ = S. So a proof that almost every row is full has to use that 2 is even.

**Other authors.** Whether some smooth sequence contains every smooth word is called an open question by Fédou and Fici [FF]. Whether X is transitive is an open question in [MWW]. A Kolakoski sequence is closed under exchange of the letters if and only if it contains every smooth word [Si, Theorem 2.1]. We could not open Dekking 1981 and 1997, Keane 1991, Weakley 1989, Carpi 1994, Brlek–Dulucq–Ladouceur–Vuillon 2006, Brlek–Melançon–Paquin 2007 and Brlek–Jamet–Paquin 2008.

**Our notes.** The zero–one law in Theorem 1 is an instance of [KC, Theorem 6]. The involution I is from [SH] and [KC]. The mirror test has a form for frequencies [KC, Corollary 7] and one for minimal subshifts, with long palindromes [DZ, Theorem 10]. Theorem 2 has a counterpart for frequencies, which tests whether ν is ergodic [TC, Theorems 1 and 4]. The label differences, the ranks and Lemma 1 are from [OM] and [DZ] ([OM, Theorem C] is about parity markers for the Kolakoski sequence). Lemmas 2 and 5 are forms for single rows of [FL, Lemmas 1 and 2], and the chain with the share 2/5 is in [FL, Theorem B].

## References

- [CH] J. Cassaigne, R. Henry, *Smooth sequences over two letters of same parity*, arXiv:2611.38850v2.
- [De] F. M. Dekking, *What is the long range order in the Kolakoski sequence?*, in: The Mathematics of Long-Range Aperiodic Order, Kluwer, 1997, 115–125. Quoted from our earlier notes.
- [DZ] J. Paglino, *A zero-one law for opposite-parity repeats, and Dekking's conjecture*, this repository, [structure/dekking-zero-one](../../structure/dekking-zero-one/NOTE.md), version 6.5. Lemma 0.5, Theorems 1 and 10, Corollary 1.1.
- [FF] J.-M. Fédou, G. Fici, *Automata and differentiable words*, arXiv:1102.0913.
- [FL] J. Paglino, *If Dekking's law is not ergodic, its balanced components have mass at most 27/67*, this repository, [structure/free-levels](../../structure/free-levels/NOTE.md), version 1.2. Lemmas 1 and 2, Theorem B.
- [KC] J. Paglino, *Conditional criteria for Keane's question about the Kolakoski sequence: ergodicity of Dekking's measure, and switch tests*, this repository, [measures/keane-criteria](../keane-criteria/NOTE.md), version 1.2. (2.3), Lemma 3, Theorem 6, Corollary 7.
- [MWW] A. C. Mitchell, J. J. Walton, M. F. Whittaker, *Self-similarity and chain mixing of the full Kolakoski shift*, arXiv:2611.06878v2.
- [OM] J. Paglino, *If the Kolakoski sequence misses a phase type, every ergodic law or its derivative has a parity marker*, this repository, [structure/omission-markers](../../structure/omission-markers/NOTE.md), version 6. Lemma 0.2, §2, Theorem C.
- [SH] J. Paglino, *The smooth Kolakoski hull: a discrepancy–irreversibility involution, an exact discrepancy transfer, and the invariant measures*, this repository, [structure/smooth-hull](../../structure/smooth-hull/NOTE.md), version 1.4. Proposition 1.1.
- [Si] B. Sing, *More Kolakoski sequences*, arXiv:1009.4061.
- [TC] J. Paglino, *Two copies of one word: a test for the random smooth sequence*, this repository, [measures/two-copies](../two-copies/NOTE.md). Theorems 1 and 4.
- [UR] J. Paglino, *Unique or repeated? The full history of a typical place in iterated run-length expansions*, this repository, [structure/unique-or-repeated](../../structure/unique-or-repeated/NOTE.md), version 2. §1.
