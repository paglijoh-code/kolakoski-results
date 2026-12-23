# Comparing the two sides of a cut in iterated run-length expansions

**Author:** Johnny Paglino

**Abstract.** Expand a single letter over {1,2} again and again: each letter becomes a run of that length, runs alternate, and the first letter of each new row is free. We compare the lengths on the two sides of a cut. These are the lengths of the n-fold expansions of a 2 with first letters x and with the complementary first letters. The *cut comparison* (CR) says that their ratio is bounded, uniformly in n and x. We do not prove it, but prove that it is equivalent to a weaker-looking bound: a single 1 is at most a constant times the 2 on the other side of its cut. With constant 1 and the block 22 or 221 in place of the 2, this bound would still prove (CR), by finite certificates. It is open in this form too. A computation shows it for all first letters up to depth 22, with room (ratio below .56), and says nothing about larger depths. (CR) is also equivalent to several other one-line inequalities, some by hand and some by finite certificates, and to the comparison of consecutive letters 2 in all two-sided smooth sequences. Three facts on lengths are unconditional. If the 2 is first expanded to 22, the result after n ≥ 2 expansions is longer than if it is first expanded to 11, when all later first letters are the same. Over {1,3} the cut comparison holds, although lengths at the same depth are not within a bounded factor. Over {1,2} the lengths at depth n, for any two choices of first letters, differ by a factor of at most C·e^{0.000034n} (computer-assisted). We also show that a certain class of finite inductive proofs of (CR) cannot exist. **(CR) is open. The largest ratio we have seen is 3.862, over all 2²² choices of first letters at depth 22. This number proves nothing.** We also compare the biases (#2−#1)/length of the two sides. That their difference decays exponentially, uniformly in the first letters, is equivalent to |#2−#1| ≤ c|u|^γ, with some γ < 1, for all smooth words u, and would give the Kolakoski sequence density ½ of 2s. **Only the equivalence and this consequence are proved, not the decay and not the bound. The bound for smooth words is a strong form of an open conjecture, so the decay is not an easier target. Nothing unconditional follows for the density of 2s in the Kolakoski sequence, or for Dekking's conjecture that it contains every smooth word.**

**Status.** Theorems 1, 2, 3, 5, 6 and 9, Propositions 4.1 and 11, Lemmas 7 and 8 and Corollary 10 are proved by hand; no hypothesis of Theorem 9 or Corollary 10 is proved. Theorem 9 uses [DZO, Lemma 0.3], [GS, §§3 and 6.2] and [OR, §1.2]. Theorem 4 rests on finite certificates that `check.sh` recomputes. Theorem 7 is proved by hand, except for the line (Q) and the lines of the table in §1.2 marked "certificate", where it uses the certificates of Theorem 4, as does the last paragraph but one of §6.3. It uses the homomorphism χ of [Mac], see [GS, Lemma 0.1]. Theorem 8 rests on the certificate of an earlier note [DB], which was not rerun for this note.

*Readings*, each once, line by line, by a different independent blind AI referee.
- *Version 1.* The first read an earlier draft, which had a weaker Theorem 7, rebuilt every proof, ran `check.sh`, and confirmed the certificates of version 1 with a separate program. The second rebuilt Theorem 7, §4.7 and §6 as published in version 1, except for Proposition 6.1, and read the sentences that describe them.
- *Version 2.* The third read what was new, the lines (S1), (Q) and (B) of the table with the text and programs that belong to them, and in §8 two rows of data and two remarks; rebuilt the hand proofs; ran `check.sh` but not `long.sh`; and confirmed the certificates for (S1) and (B) with a separate program.
- No step of a proof was found wrong. One item of the list in §6.1 was wrong and has been corrected. The repairs made after each reading were not read again.
- *Version 3.* New are §9, its two programs, and the sentences on §9 elsewhere. A fourth referee checked an earlier write-up of §9 without (c) and Lemma 8, supplied these two, and found one remark circular, which was left out. A fifth referee read §9 as written for this version once, line by line; rebuilt every proof in it and the step quoted from [GS, §6.2]; compared the older sections with version 2; ran `check.sh` but not `long.sh`; and tested the new inequalities with a separate program. No step of a proof was found wrong. The repairs from that reading concern wording, a pointer in §8, a reason added in §9.2 and a label printed by a program. They were not read again.

**Disclosure.** These results were discovered with AI research tools, directed by the author. The proofs were checked by independent AI referees; for §9 see the status.

---

## 1. Setting and results

### 1.1 Expansions

For a word w = w₁…w_m over {1,2} and i ∈ {1,2}, let E_i(w) be the word whose runs have lengths w₁, …, w_m, in alternating letters, the first run having letter i. For example E₂(12) = 211.

A *ray* is a sequence y = y₀y₁y₂… over {1,2}. The *n-fold expansion of a letter c with first letters y* is E_{y_{n−1}}(…E_{y₀}(c)…). It depends on the first n letters of y only. Let

  L_n(y) and S_n(y)

be its length for c = 2 and for c = 1. So L₀ = S₀ = 1, L₁ = 2 and S₁ = 1. Statements about rays are read for finite strings that are long enough.

*Notation.*
- C exchanges the letters 1 and 2 everywhere in a ray. For a letter i put i′ = 3 − i.
- If a statement holds "with a constant", the constant depends on nothing but the constants in the hypotheses. In particular it does not depend on n or on the rays.
- "Height n" means after n expansions.

**The cut comparison.** The open statement of this note is

> **(CR)** There is R such that L_n(x) ≤ R·L_n(Cx) for all n ≥ 0 and all rays x.

*Meaning.* Take a pair 22 in some row and expand it. At the cut between the two letters, two different runs meet in every later row. If the first letters to the right of the cut are x, the left 2, read from the cut to the left, has first letters Cx. So (CR) compares two adjacent letters 2.

### 1.2 Results

> **Theorem 1 (one 1 against one 2).** (CR) is equivalent to
> **(SC)** there is c with S_n(z) ≤ c·L_n(Cz) for all n ≥ 0 and all rays z.

> **Theorem 2 (order by the first letter).** For every n ≥ 2 and every ray v, L_n(1v) < L_n(2v).

Theorem 2 is unconditional.

The maps g₁, g₂ on rays used below are defined in §2.1. The table lists inequalities with one constant K, for all n ≥ 0 and all rays.

| Name | Inequality | (CR) follows from it by |
|---|---|---|
| (SC) | S_n(z) ≤ K·L_n(Cz) | Theorem 1 |
| (FC) | L_n(2v) ≤ K·L_n(1v) | Theorem 3 |
| (CH) | L_n(z) ≤ K(S_n(z)+L_n(Cz)) | Theorem 3 |
| (OP) | L_n(1x) ≤ K·L_n(2Cx) | Theorem 3 |
| (P1) | L_n(1x) ≤ K·L_n(1Cx) | certificate |
| (P2) | L_n(2x) ≤ K·L_n(2Cx) | certificate |
| (P3) | L_n(z) ≤ K·L_{n+1}(2Cz) | certificate |
| (N1) | L_{n+1}(2g₁²u) ≤ K(S_n(u)+L_n(g₁u)) | certificate |
| (N2) | S_n(g₂y) ≤ K(S_n(y)+L_n(Cy)) | certificate |
| (S1) | (SC) for z beginning with 1 only, or with 21 only, or with 22 only | certificate |
| (Q) | L_n(u) ≤ K·L_{n+2}(21Cu) | (S1) for z₀ = 1, by hand (§3.6) |
| (B) | S_n(w) ≤ K(L_n(Cw)+L_n(g₂Cw)+S_n(g₂²Cw)) | certificate |
| (FC) for v₀ = 1 only, or for v₀ = 2 only | | certificate |
| (CH) for z beginning with 21 only | | certificate |

> **Theorem 3.** Each of (FC), (CH), (OP) is equivalent to (CR).

> **Theorem 4 (computer-assisted).** Every other line of the table is also equivalent to (CR).

So none of these is a proper partial step towards (CR). (FC) reverses the inequality of Theorem 2 up to a constant.

**Two order statements that would suffice.** The right side of (B) is K times the length of the block 221 on the other side of the cut, read away from the cut. With K = 1, two lines of the table are order statements like Theorem 2.
- (S1) for z = 1w reads, after one expansion, S_n(w) ≤ L_n(Cw)+L_n(g₂Cw) for all n ≥ 0 and all rays w: a 1 is never longer than the block 22 on the other side of its cut.
- (B) says that a 1 is never longer than the block 221 on the other side of its cut. This follows from the first statement, since a positive term is added on the right.

Each of them would prove (CR). **We have proved neither.** They hold for all first letters up to depth 22, with room: the largest ratios of the two sides there are .559 for (S1), in either form, and .495 for (B), see §8. This says nothing about larger n.

**Local comparison.** A *smooth row* is a two-sided sequence over {1,2} that has run lengths in {1,2}, whose sequence of run lengths again has this property, and so on for ever. A *smooth tower* is a family of rows R_i (i ∈ ℤ) such that R_i is the sequence of run lengths of R_{i+1} for every i. The *mass at height n* of a letter of R_i is the number of its descendants in R_{i+n}. The mass of a block is the sum.

> **Theorem 5.** The following are equivalent.
> - (a) (CR).
> - (b) There is B such that in every smooth tower two consecutive letters 2 of a row (that is, with no 2 between them) have masses within a factor B, at every height.
> - (c) There are b and A such that in every smooth tower, at every height, the mass of a letter is at most A times the mass of the b letters that follow it, and at most A times the mass of the b letters that precede it.
> - (d) For every A and ρ there is b such that in every smooth tower, at every height, a block of b letters that does not contain the letter s, and has a letter at distance at most ρ from s, has mass at least A times the mass of s.

*For the Kolakoski sequence.* Let K = 1221121221… be the sequence over {1,2} that begins with 1 and equals its own sequence of run lengths. K is a one-sided row that is its own expansion. The mass of its s-th letter at height n is Pⁿ(s) − Pⁿ(s−1), where P(m) = K₁+…+K_m.

> **Corollary.** If (CR) holds, then for every A and ρ there are b and s₀ such that for every n and every s ≥ s₀, every block of b letters of K that does not contain s, and has a letter at distance at most ρ from s, has mass at height n at least A times the mass of s.

The converse of the corollary is not claimed.

*Power law.* (CR) is also equivalent to a lower bound c·l^α·L_n(y), with c, α > 0, for the mass at height n of every segment of l ≥ 3 letters in a smooth tower, where y is the ray at its left end (Proposition 4.1 in §4.7).

> **Theorem 6 (over {1,3}).** Define lengths over {1,3} in the same way: L_n(y) for the letter 3, S_n(y) for the letter 1, and C exchanging 1 and 3. Then S_n(z) ≤ 5L_n(Cz) and L_n(z) ≤ 18L_n(Cz) for all n and z. In every two-sided row over {1,3} with run lengths in {1,3}, the mass of a letter at any height is at most 3 times the mass of any six consecutive letters of the same row. But max_y L_n(y)/min_y L_n(y) tends to infinity exponentially fast.

**Bounded length ratio.** Over {1,2} the statement

  (BR) sup_n max_y L_n(y)/min_y L_n(y) < ∞

implies (CR) at once. It is open too. It follows from a conjecture of Weakley on the lengths of bispecial smooth words, see §1.3. By Theorem 6 the analogue of "(CR) implies (BR)" is false over {1,3}. So a proof of this implication over {1,2} would have to use the alphabet.

**What an inductive proof cannot look like.** Theorem 7 in §6 concerns finite lists of linear inequalities between lengths near a cut that hold for the true lengths from some height on and are closed under one expansion step. The step has to be valid for all positive functions on rays that obey the reflection rule S_n(Cg₁y) = S_n(y) of Lemma 1. No such list implies (SC), (S1), (Q) or (B), with one constant, for all the functions that satisfy it. And no such list contains (CR) or a line of the table. In particular, the room in (S1) and (B) with K = 1 is of no use to a proof of this kind. The exact scope, and what is not excluded, is in §6.1.

> **Theorem 8 (slow growth; computer-assisted).** There is a constant C₀ with
>   C₀⁻¹·e^{−0.000017n} ≤ L_n(x)/(3/2)ⁿ ≤ C₀·e^{0.000017n} for all n and all rays x.
> Hence L_n(x) ≤ C₀²·e^{0.000034n}·L_n(y) for any two rays x, y, and in particular for y = Cx.

**Cancellation at one cut.** §9 compares the biases (#2−#1)/length of the two sides. The hypotheses of its Theorem 9 and Corollary 10 are open.

### 1.3 What is known, and credit

- *The maps g_c* are the run-length decoding automata studied by MacAulay [Mac], who attributes them to Shen and a closely related automaton to Chvátal. The rule (2.1) and the reflections in Lemma 1 are in [DZO, §§10.0, 10.7]. We prove them here to keep the note self-contained.
- *Weakley's conjecture* compares the lengths of the bispecial smooth words of consecutive generations, see [We] and [CH, Conjecture 1.24]. We read it only through [CH]. That it implies (BR), and so (CR), is [DZO, Remark 10.2]. Equivalent forms of (BR) are in [DZO, Theorems 13 and 17].
- *Lemma 3* is close to the three-edge lemma of [BF, Lemma 2]. That lemma gives the same comparison of a 2 with three letters up to an error of one letter. The strict form and its use for Theorem 2 are the new point.
- *Growth.* A version of Theorem 8 with the larger rate log(1.50008/1.49992) = 0.000107 for two rays follows from the computer-assisted letter-frequency bound of Rao and Nilsson, as stated by Cassaigne and Henry [CH, Prop. 5.1], see [DZO, (9.0)]. The present rate comes from the certificate of [DB] and an average over rows as in [BD].
- *Over {1,3}.* That crossing a letter exchanges the two letters in the ray is the parity fact used in [JMPR]. Cassaigne and Henry state that over odd alphabets the shortest and the longest bispecial words of a generation grow at different rates, and that the analogue of Weakley's conjecture is false [CH, Remark 4.7]. The two growth rates in the proof of Theorem 6 occur in [OF]. So the unbounded length ratio is known in substance. The claim (5.1) and the bounds of Theorem 6 at a cut are the new point.
- *§4.7 and §6.* The passage from a comparison of neighbouring masses to a power law (doubling to reverse doubling) and a weight that is exponential in a truncated distance are standard. Only their use here is claimed. The elements r and t of (6.3) are in [GS, Lemma 1.1].
- *§9.* That max|r(w)| → 0 is equivalent to uniform balance is [OR, §1.2]; that a summable rate of balance gives (BR) is [DZO, Proposition 10.2]. The path from y to y° is the device of [GS, Lemma 5.0b]. Lemma 8 is the bound (30) of [GS, §6.2] with an explicit exponent.
- *New here, as far as we know.* We did not find Theorems 1 to 7 and 9, Propositions 4.1 and 11, Lemma 7, Corollary 10 or the identity (6.4) in the literature or in our earlier notes. The search was short: our list of the literature on the Kolakoski sequence and a few web searches (for §9 too), no review databases.

## 2. Tools

### 2.1 Crossing a letter

Consider a cut in some row, and let y be the sequence of first letters to the right of this cut in this row's expansions: y_k is the letter that starts right of the cut k+1 rows below. Let the next letter be c. The corresponding sequence at the cut after c is g_c(y), where for a letter i and a ray u

  g_c(iu) = i′·g_i^c(u).                  (2.1)

Indeed c becomes a run of c letters i, so the next run has letter i′. The cut behind the run is reached by crossing the letter i exactly c times, starting from the sequence u. So (2.1) follows by induction on the number of rows. Each g_c is a permutation of the strings of each length. Maps are composed from right to left.

Consequently, for n ≥ 1,

  S_n(1u) = S_{n−1}(u), S_n(2u) = L_{n−1}(u),
  L_n(1u) = S_{n−1}(u)+S_{n−1}(g₁u), L_n(2u) = L_{n−1}(u)+L_{n−1}(g₂u).        (2.2)

By induction, S_n(y) ≤ L_n(y) ≤ 2ⁿ. The lengths at a fixed height n are therefore within a factor 2ⁿ of each other.

**Lemma 1 (reflections).** Cg_cC = g_c⁻¹ for c = 1, 2. Hence g_cCg_c = C. Moreover, for all n and y,
  L_n(Cg₂y) = L_n(y) and S_n(Cg₁y) = S_n(y).

*Proof.* Induct on the length of the string. We have Cg_cC(iu) = i′·Cg_{i′}^cC(u) = i′·g_{i′}^{−c}(u). This is g_c⁻¹(iu), since g_c(i′·g_{i′}^{−c}u) = iu.

The lengths: n = 0 is clear. For n ≥ 1, with lengths on the right at height n−1:
- L_n(Cg₂(1u)) = L_n(1Cg₁²u) = S(Cg₁²u)+S(g₁Cg₁²u) = S(g₁u)+S(Cg₁u) = S(g₁u)+S(u) = L_n(1u).
- L_n(Cg₂(2u)) = L_n(2Cg₂²u) = L(Cg₂²u)+L(g₂Cg₂²u) = L(g₂u)+L(Cg₂u) = L(g₂u)+L(u) = L_n(2u).
- S_n(Cg₁(1u)) = S_n(1Cg₁u) = S(Cg₁u) = S(u), and S_n(Cg₁(2u)) = S_n(2Cg₂u) = L(Cg₂u) = L(u). ∎

*In words.* A letter read backwards from its right end has the same length, and its first letters are then Cg_c(y).

By (2.2), g₂Cg₂ = C and L(Cg₂x) = L(x), we get for all n and x

  L_{n+1}(2Cg₂x) = L_n(x)+L_n(Cx).                (2.3)

**Lemma 2.** If n ≥ 1 and v₀ = 2, then L_{n+1}(1v) ≤ L_n(v).

*Proof.* Let v = 2w. Then L_{n+1}(1v) = S_n(2w)+S_n(1g₂w) = L_{n−1}(w)+S_{n−1}(g₂w) ≤ L_n(v). ∎

**Lemma 3 (one 2 against three letters).** For all n ≥ 0 and all rays e:
- (a) L_n(e) < S_n(e)+L_n(g₁e)+S_n(g₂g₁e);
- (b) L_n(e) < S_n(e)+S_n(g₁e)+L_n(g₁²e).

*Proof.* Joint induction on n. For n = 0 both say 1 < 3. Let n ≥ 1. Lengths without index are at height n−1.
- *e = 1f.* L_n(e) = S(f)+S(g₁f) and S_n(e) = S(f). In (a), L_n(g₁e) = L_n(2g₁f) ≥ L(g₁f) ≥ S(g₁f), and one positive term is left. In (b), S_n(g₁e) = S_n(2g₁f) = L(g₁f) ≥ S(g₁f), and one positive term is left.
- *e = 2f.* Put h = g₂f. Then L_n(e) = L(f)+L(h) and S_n(e) = L(f). Also g₁e = 1h.
  - (a) L_n(1h) = S(h)+S(g₁h), and g₂g₁e = 2g₁²h gives S_n(g₂g₁e) = L(g₁²h). So (a) says L(h) < S(h)+S(g₁h)+L(g₁²h). This is (b) at height n−1.
  - (b) S_n(1h) = S(h), and g₁²e = 2g₁h gives L_n(g₁²e) = L(g₁h)+L(g₂g₁h). So (b) says L(h) < S(h)+L(g₁h)+L(g₂g₁h). This follows from (a) at height n−1. ∎

So a 2 is shorter than the block 121 and than the block 112 that starts at the same cut with the same first letters. A block that starts with 2, or with 12, or with 112 is covered. **Hence a 2 is no longer than any block of three letters other than 111 that starts at the same cut.** By reflection the same holds when everything is read to the left.

### 2.2 Proof of Theorem 2

Let n ≥ 2. Lengths without index are at height n−2.
- *v = 2r.* L_n(1v) = S_{n−1}(2r)+S_{n−1}(1g₂r) = L(r)+S(g₂r). And L_n(2v) > L_{n−1}(2r) = L(r)+L(g₂r).
- *v = 1r.* L_n(1v) = S_{n−1}(1r)+S_{n−1}(2g₁r) = S(r)+L(g₁r). And L_n(2v) = L_{n−1}(1r)+L_{n−1}(2g₁²r) = S(r)+S(g₁r)+L(g₁²r)+L(g₂g₁²r). By Lemma 3(a) at e = g₁r, L(g₁r) < S(g₁r)+L(g₁²r)+S(g₂g₁²r). ∎

## 3. Proofs of Theorems 1 and 3

### 3.1 Theorem 1

(CR) gives (SC) with c = R, since S ≤ L. Now assume (SC); we may take c ≥ 1. Let z = 1u and n ≥ 1. Put Λ = L_n(1u) and q = g₂⁻¹u. Lengths without index are at height n−1. (SC) at height n and the ray 2Cw reads

  L(Cw) ≤ c·L_n(1w) = c(S(w)+S(g₁w)) for every w.          (3.1)

By L(Cg₂q) = L(q) and g₂Cg₂ = C we have L_n(Cz) = L_n(2Cu) = L(Cu)+L(g₂Cu) = L(q)+L(Cq). We bound the two terms.
1. L(q) = L(Cu) ≤ cΛ, by (3.1) at w = u.
2. S(Cq) ≤ c·L(q) ≤ c²Λ, by (SC) at Cq.
3. L(g₁q) ≤ c(S(Cg₁q)+S(g₁Cg₁q)) = c(S(q)+S(Cq)) ≤ (c²+c³)Λ. This is (3.1) at w = Cg₁q, with S(Cg₁q) = S(q), g₁Cg₁ = C and S(q) ≤ L(q).
4. L(Cq) ≤ c(S(q)+S(g₁q)) ≤ c(S(q)+L(g₁q)) ≤ (c²+c³+c⁴)Λ, by (3.1) at w = q.

So L_n(Cz) ≤ (c+c²+c³+c⁴)·L_n(z) whenever z₀ = 1.

If z = 2w and n ≥ 2, Theorem 2 gives L_n(Cz) = L_n(1Cw) < L_n(2Cw) and L_n(z) > L_n(1w). So L_n(Cz)/L_n(z) < L_n(2Cw)/L_n(1w), and this is the case already treated. For n ≤ 1 all ratios are 1. ∎

### 3.2 Theorem 3: (CR) implies the other forms

Let (CR) hold with R.
- (CH) with K = R is immediate, and (OP) is (CR) at the ray 1x.
- (FC): by Theorem 2, L_n(2v) ≤ R·L_n(1Cv) ≤ R·L_n(2Cv) ≤ R²·L_n(1v) for n ≥ 2, and n ≤ 1 is trivial.

### 3.3 (FC) implies (CR)

Let x = 2u and n ≥ 1. By (2.3) and (FC),

  L_n(x)+L_n(Cx) = L_{n+1}(2Cg₂x) ≤ K·L_{n+1}(1Cg₂x) = K[S_n(Cg₂x)+S_n(g₁Cg₂x)].

- g₂x = 1g₂²u, so S_n(Cg₂x) = L_{n−1}(Cg₂²u) = L_{n−1}(g₂u).
- g₁Cg₂x = Cg₁⁻¹(1g₂²u) = C(2g₂⁻¹g₂²u) = 1Cg₂u, so S_n(g₁Cg₂x) = S_{n−1}(Cg₂u) ≤ L_{n−1}(u).

The bracket is at most L_n(2u) = L_n(x). So L_n(Cx) ≤ (K−1)L_n(x) if x₀ = 2.

For x = 1u use (FC), the case just proved at 2u, and (FC) again:
L_n(2Cu) ≤ K·L_n(1Cu) ≤ K(K−1)L_n(2u) ≤ K²(K−1)L_n(1u). ∎

### 3.4 (CH) implies (FC)

Assume (CH) with constant c ≥ 1. We write X ≲ Y if X ≤ kY with k depending on c only. Heights n ≤ 3 are trivial by the remark after (2.2). For larger n the recursions below are all defined.

(CH) at g₂v and L(Cg₂v) = L(v) give L_n(g₂v) ≤ c(S_n(g₂v)+L_n(v)), hence

  L_{n+1}(2v) ≤ (1+c)L_n(v)+c·S_n(g₂v).                 (3.2)

**Step 0.** S_n(g₂q) ≤ c(L_n(q)+L_n(Cq)) for all n and q. This is clear for n = 0.
- *q₀ = 1.* (CH) at 2q and height n+1 reads L_n(q)+L_n(g₂q) ≤ c(L_n(q)+L_{n+1}(1Cq)). As (Cq)₀ = 2, the last term is at most L_n(Cq) by Lemma 2. Use S ≤ L.
- *q = 2i.* g₂q = 1g₂²i. Put j = g₂i. By induction S_n(g₂q) = S_{n−1}(g₂j) ≤ c(L_{n−1}(j)+L_{n−1}(Cj)) = c(L_{n−1}(g₂i)+L_{n−1}(i)) = c·L_n(q). The constant does not grow.

**Step 1: v = 2t.** By (3.2) and the case q = 2t of Step 0, L_{n+1}(22t) ≲ L_n(2t). With lengths at height n−1, (CH) at g₂t gives L_n(2t) = L(t)+L(g₂t) ≲ L(t)+S(g₂t) = L_{n+1}(12t).

**Step 2: v = 1t.** Lengths are at height n−1. Put J = L_{n+1}(11t) = S(t)+L(g₁t). By (3.2) and S_n(g₂(1t)) = S_n(2g₁²t) = L(g₁²t),

  L_{n+1}(21t) ≲ S(t)+S(g₁t)+L(g₁²t) ≤ J+L(g₁²t).

(CH) gives L(g₁²t) ≲ S(g₁²t)+L(Cg₁²t). We show that both terms are ≲ J. Lengths on the right-hand sides below are one height lower than those on the left, and are written without index.
- *t = 1s.* Put a = g₁s. Then J = S(s)+L(a)+L(g₂a) and g₁²t = 1g₂a.
  - S(g₁²t) = S(g₂a) ≤ J.
  - L(Cg₁²t) = L(2Cg₂a) = L(a)+L(Ca) by (2.3). By (CH), L(Ca) ≲ S(Ca)+L(a), and S(Ca) = S(Cg₁s) = S(s).
- *t = 2s.* Put b = g₂s and h = g₁b. Then J = L(s)+S(b)+S(h) and g₁²t = 2h.
  - L(Cg₁²t) = L(1Ch) = S(Ch)+S(g₁Cg₁b) = S(b)+S(Cb). Here S(Cb) ≤ L(Cg₂s) = L(s).
  - S(g₁²t) = L(h) ≲ S(h)+L(Ch) by (CH). It remains to show L(Ch) ≲ L(s)+S(b).
    - *s = 1r.* Put e = g₁²r. Then b = 2e and h = 1g₂e, so L(Ch) = L(2Cg₂e) = L(e)+L(Ce). By (CH), L(Ce) ≲ S(Ce)+L(e). Now L(e) = S(b), and S(Ce) = S(Cg₁(g₁r)) = S(g₁r) ≤ L(s).
    - *s = 2r.* Put e = g₂²r. Then b = 1e and h = 2g₁e, so L(Ch) = L(1Cg₁e) = S(Cg₁e)+S(g₁Cg₁e) = S(e)+S(Ce). Now S(e) = S(b), and S(Ce) ≤ L(Cg₂(g₂r)) = L(g₂r) ≤ L(s). ∎

### 3.5 (OP) implies (CH)

Assume (OP) with constant E ≥ 1. We write X ≲ Y if X ≤ kY with k depending on E only. Again n ≤ 3 is trivial. (OP) is used in two forms.
- *Form 1.* If z₀ = 1, then L_n(z) ≤ E·L_n(Cz).
- *Form 2.* S_n(w)+S_n(g₁w) = L_{n+1}(1w) ≤ E·L_{n+1}(2Cw) = E(L_n(Cw)+L_n(g₂Cw)).

If z₀ = 1, form 1 gives (CH). Let z = 2x and m = n−1. Then L_n(z) = L_m(x)+L_m(g₂x) and S_n(z) = L_m(x). Put

  D = L_n(Cz) = L_n(1Cx) = S_m(Cx)+S_m(g₁Cx).

We have to show L_m(g₂x) ≲ L_m(x)+D.

**x₀ = 2.** Then (g₂x)₀ = 1 and L_m(g₂x) ≤ E·L_m(Cg₂x) = E·L_m(x).

**x = 1y.** Put Q = L_m(x)+L_m(Cx).

*Step 1: L_m(g₂x) ≲ Q.* Form 2 at w = g₂x and (2.3) give

  J := S_m(g₂x)+S_m(g₁g₂x) = L_n(1g₂x) ≤ E·L_n(2Cg₂x) = E·Q.

Put q = g₁²y. Then g₂x = 2q, J = L_{m−1}(q)+S_{m−1}(g₂q) and L_m(g₂x) = L_{m−1}(q)+L_{m−1}(g₂q). Also q₀ = y₀.
- *y₀ = 2.* (g₂q)₀ = 1, so L_{m−1}(g₂q) ≤ E·L_{m−1}(Cg₂q) = E·L_{m−1}(q) ≤ E·J.
- *y₀ = 1.* Write g₂q = 2δ and f = g₂δ. Then L_{m−1}(g₂q) = L_{m−2}(δ)+L_{m−2}(f) and L_{m−2}(δ) = S_{m−1}(g₂q) ≤ J. To bound L_{m−2}(f), put w = g₂g₁z.
  - From z = 2x we get g₁z = 1g₂x and w = 2w′ with w′ = g₁²g₂x = g₁²(2q). By (2.1) this is 2·g₁g₂q = 2·1f. So w′ = 21f.
  - L_m(21f) = S(f)+S(g₁f)+L(g₁²f)+L(g₂g₁²f) at height m−2. By Lemma 3(b) it is at least L_{m−2}(f). Also L_m(w′) = S_n(w).
  - Form 2 at w gives S_n(w) ≤ E(L_n(Cw)+L_n(g₂Cw)). The first term is L_n(Cg₂(g₁z)) = L_n(g₁z) = L_n(1g₂x) = J. For the second, g₂Cg₂g₁z = Cg₁z = 2Cg₂x, of length Q by (2.3).
  - So L_{m−2}(f) ≤ E(J+Q) ≲ Q.

*Step 2: L_m(Cx) ≲ L_m(x)+D.* Let x = 1u and η = Cu, so Cx = 2η. Then L_m(Cx) = L_{m−1}(η)+L_{m−1}(g₂η) and D = L_{m−1}(η)+S_{m−1}(g₂η).
- *u₀ = 1.* (g₂η)₀ = 1, so L_{m−1}(g₂η) ≤ E·L_{m−1}(Cg₂η) = E·L_{m−1}(η) ≤ E·D.
- *u = 2s.* Then η = 1μ with μ = Cs. Put k = g₁²μ. Then g₂η = 2k. So D = L_{m−1}(1μ)+L_{m−2}(k) and L_m(Cx) = D+L_{m−2}(g₂k).
  - *s₀ = 1.* k₀ = μ₀ = 2, so (g₂k)₀ = 1 and L_{m−2}(g₂k) ≤ E·L_{m−2}(Cg₂k) = E·L_{m−2}(k) ≤ E·D.
  - *s₀ = 2.* Put e = g₂k. Lengths without index are at height m−2.
    - Put I = L(Ce)+L(g₂Ce). By Lemma 1, I = L(k)+L(Ck).
    - By Lemma 3(b), L(e) ≤ F+L(g₁²e) with F = S(e)+S(g₁e). Form 2 at e gives F ≤ E·I.
    - Put v = g₂g₁g₂η. Here g₂η = 2k, g₁(2k) = 1g₂k = 1e and g₂(1e) = 2g₁²e. So v = 2g₁²e and L(g₁²e) = S_{m−1}(v).
    - Form 2 at v gives S_{m−1}(v) ≤ E(L_{m−1}(Cv)+L_{m−1}(g₂Cv)). Here L_{m−1}(Cg₂(1e)) = L_{m−1}(1e) = F. Also g₂Cg₂(1e) = C(1e) = 2Ce, of length I.
    - So L(e) ≤ F+E(F+I) ≲ I.
    - Lemma 3(b) at Ck gives L(Ck) ≤ S(Ck)+S(g₁Ck)+L(g₁²Ck) = S(g₁μ)+S(μ)+L(Cμ). This uses Ck = Cg₁(g₁μ), g₁Cg₁ = C and S(Cg₁μ) = S(μ).
    - Now D = S(μ)+S(g₁μ)+L(k), and L(Cμ) = L(s) = S_{m−1}(2s) ≤ L_m(1u) = L_m(x). So I ≤ D+L_m(x).
    - Hence L_m(Cx) = D+L(e) ≲ L_m(x)+D.

Steps 1 and 2 give L_m(g₂x) ≲ Q = L_m(x)+L_m(Cx) ≲ L_m(x)+D. ∎

This proves Theorem 3: (CR) implies all three forms, and (OP) ⇒ (CH) ⇒ (FC) ⇒ (CR).

### 3.6 Theorem 4

*(CR) implies each line.* Let n ≥ 2; lower heights are trivial.
- (P1): L_n(1x) < L_n(2x) ≤ R·L_n(1Cx). (P2): L_n(2x) ≤ R·L_n(1Cx) < R·L_n(2Cx).
- (P3): L_n(z) ≤ R·L_n(Cz) ≤ R·L_{n+1}(2Cz).
- (N1): by (2.2), L_{n+2}(21u) ≥ L_{n+1}(g₂(1u)) = L_{n+1}(2g₁²u), and L_{n+2}(11u) = S_n(u)+L_n(g₁u). Use (FC).
- (N2): S_n(g₂y) ≤ L_n(g₂y) ≤ R·L_n(Cg₂y) = R·L_n(y) ≤ R²·L_n(Cy).
- (Q): by (2.2), L_n(u) = S_{n+1}(2u) = S_{n+2}(12u) ≤ L_{n+2}(12u) ≤ R·L_{n+2}(21Cu).
- (B): S_n(w) ≤ L_n(w) ≤ R·L_n(Cw).
- The restricted forms are special cases of (SC), (FC) and (CH).

*(Q) implies (S1) for z₀ = 1.* By (2.2) and g₂(1Cu) = 2g₁²Cu,

  L_{n+2}(21Cu) = S_n(Cu)+S_n(g₁Cu)+L_n(g₁²Cu)+L_n(g₂g₁²Cu).

So (Q) compares a 2 with the block 1122 on the other side of its cut, read away from the cut. Let (Q) hold with K; we may take K ≥ 1. We show S_n(z) ≤ K·L_n(Cz) for z₀ = 1 by induction on n. For n ≤ 1 the left side is 1. Let n ≥ 2.
- *z = 12u.* S_n(12u) = L_{n−2}(u) and Cz = 21Cu. So the claim is (Q) at height n−2.
- *z = 11u.* S_n(11u) = S_{n−1}(1u), and L_n(Cz) = L_n(22Cu) ≥ L_{n−1}(2Cu) by (2.2). So the claim follows from the one for 1u at height n−1.

Conversely, (S1) for z = 12u is (Q), with the same constant.

*The converse: how the certificates work.* We need two exact identities.

**Lemma 4 (second child).** For n ≥ 1, L_n(y) = S_n(y)+S_n(g₁⁻¹g₂y).
*Proof.* For y = 1u: g₁⁻¹(2g₁²u) = 1g₁u, and S_n(1g₁u) = S_{n−1}(g₁u). For y = 2u: g₁⁻¹(1g₂²u) = 2g₂u, and S_n(2g₂u) = L_{n−1}(g₂u). Compare with (2.2). ∎

**Lemma 5.** d = g₂⁻¹g₁² is an involution.
*Proof.* d(1u) = g₂⁻¹(1g₂g₁u) = 2g₂⁻¹g₁u and d(2u) = g₂⁻¹(2g₁g₂u) = 1g₁⁻¹g₂u. So d² = 1. ∎

Fix a string p of length D and let x = pt with an unread tail t.
- Letters near the cut with first letters x correspond to words in g₁^{±1}, g₂^{±1}. Expanding D times writes each length L_n(hx) or S_n(hx), with h such a word, as a sum of numbers S_{n−D}(h′t). The words h′ depend on h and p only. Here n > D, and Lemma 4 is used at the last step.
- An instance of the hypothesis at some depth k ≤ D near the cut, read to the right or to the left, becomes: "a sum over a finite set B is at most K times a sum over a finite set A". So if all S_{n−D}(h′t) with h′ ∈ A are ≲ M, then so are those with h′ ∈ B. The same holds for S ≤ L and for Theorem 2. Words that are equal by Lemma 5 are identified. If the hypothesis is assumed for given first letters only, an instance is used only where p fixes these letters and they are the right ones.
- Start with M = L_n(x) and the finite set that belongs to L_n(x), and close up under these implications. If the set that belongs to L_n(Cx) is reached, then L_n(Cx) ≲ L_n(x) for all tails t and all n > D. Only finitely many implications are used, so the constant depends on K and p only.

For example, take the cut with first letters y to its right. The block 221 that ends there has, read away from the cut, the masses L(g₂⁻¹y), L(g₂⁻²y) and S(g₁⁻¹g₂⁻²y). By Lemma 1 these are L(Cy), L(g₂Cy) and S(g₂²Cy). So the instance of (B) to the right is (B) at w = y. The one to the left compares S(g₁⁻¹y) = S(Cy) with L(y)+L(g₂y)+S(g₂²y), and this is (B) at w = Cy.

`code/certificates.py` does this in exact arithmetic of words. For each hypothesis finitely many prefixes p with this property cover all rays. For (S1) and (B) they are listed in `code/leaves.txt`: 6 prefixes for z = 22…, 15 for z = 21…, 47 for z = 1…, and 46 for (B). The instances used there lie at most 3, 3, 4 and 5 crossings of single letters away from the descendants of the two letters 2. The largest D needed is 8.

| Hypothesis | (P1) | (P2) | (P3) | (N1) | (N2) | (FC), v₀ = 1 | (FC), v₀ = 2 | (CH) on 21· |
|---|---|---|---|---|---|---|---|---|
| Largest D | 2 | 6 | 6 | 2 | 7 | 4 | 2 | 6 |

| Hypothesis | (S1), z = 1… | (S1), z = 21… | (S1), z = 22… | (B) |
|---|---|---|---|---|
| Largest D | 7 | 6 | 4 | 8 |

For n ≤ 8 the ratios are at most 2⁸. This proves (CR). The program also confirms (SC), (FC), (CH) and (OP), at depths 2, 1, 3 and 6. A second program, `code/sections.py`, shares no code with the first; for (S1) and (B) both read the same list of prefixes. It confirms all lines except (Q), which was reduced to (S1) by hand, at the same depths. ∎

## 4. Local comparison: proof of Theorem 5

### 4.1 Rows and masses

We use a slightly larger class. A *tower* is a sequence of two-sided rows R₀, R₁, … over {1,2} such that R₀ does not contain 111 and R_i is the sequence of run lengths of R_{i+1}. Then no R_i contains 111. The rows R_i, i ≥ 0, of a smooth tower form a tower. A statement for all towers holds for every row of a smooth tower, since the numbering can be shifted.

Write f_n(s) for the mass at height n of a letter s of R₀, and μ_n for the mass of a block. If x is the ray of first letters to the right of a cut, then:
- a letter c right after the cut has mass L_n(x) or S_n(x);
- a letter c right before the cut has mass L_n(Cx) or S_n(Cx).

The second line holds because the letters on the two sides of the cut belong to different runs in every later row, and because reading backwards does not change lengths.

Let m_d = min_y L_d(y). A row without 111 has a 2 among any three consecutive letters, so a word of ℓ letters expands to at least ℓ+⌊ℓ/3⌋ letters. With L₃ ≥ 3 this gives m_d → ∞; see also (7.1).

### 4.2 (CR) implies (c), in all towers

Let s be a letter of R₀ and x the ray at the cut after s. By Lemma 3, applied from this cut to the right, L_n(x) is at most the mass of the next three letters. So
  f_n(s) ≤ L_n(Cx) ≤ R·L_n(x) ≤ R·μ_n(next three letters).
The other side is the mirror image. So (c) holds with b = 3 and A = R, for all towers.

### 4.3 A comparison lemma

**Lemma 6.** Let (c) hold for a given tower and all its later rows, with constants b and A. For every ρ there is B_ρ, depending on b, A and ρ only, such that f_n(s) ≤ B_ρ·f_n(t) for every n, every letter s of R₀ and every letter 2, t, of R₀ at distance at most ρ from s.

*Proof.*
- *Sliding.* Let β be a block of b letters of some row and β′ the block moved by one place. The letter lost is adjacent to β′. By (c) its mass is at most A times that of β′. So the mass of β is at most (1+A) times that of β′.
- Choose d with m_d ≥ b. It depends on b only.
- *n < d.* f_n(s) ≤ 2^d ≤ 2^d·f_n(t).
- *n ≥ d.* In R_d the letter t has at least b descendants, and s has at most 2^d. All of them lie within a stretch of (ρ+1)2^d letters. Let u be a descendant of s, and take a block of b letters that contains u. After at most (ρ+2)2^d + b slides it lies inside the descendants of t. So the mass of u at height n−d is at most (1+A)^{(ρ+2)2^d+b}·f_n(t). Sum over the descendants of s. ∎

### 4.4 (c) implies (b), and (b) implies (CR)

*(c) ⇒ (b).* Two consecutive letters 2 are at distance at most 3, since there is no 111. Use Lemma 6 in both directions.

*(b) ⇒ (CR).* Let x be a ray and n ≥ 0. We need a smooth tower with a pair 22 in R₀ such that the first letters to the right of the cut between the two letters are x. Then the masses of the two letters are L_n(x) and L_n(Cx), and (b) gives (CR).
- *One smooth tower with 22 in R₀.* For m ≥ 1 start with the row …121212… and expand m times with arbitrary choices of letters. The row before the last contains a 2. Choose the last expansion so that this 2 becomes 22. Number the rows so that the last one has index 0, and centre each row at an ancestor of this pair. The relation between consecutive rows is local: a window of a row is determined by a slightly smaller window of the row above, by the letter of one run, and by the place of the centre inside its run. So a diagonal argument gives a subsequence m → ∞ along which all rows R₀, R₋₁, R₋₂, … converge on all windows. The limits form rows with the required relation and with 22 in R₀.
- *Prescribed first letters.* Keep R₀, R₋₁, … and choose R₁, R₂, … anew. When R_{i+1} is formed from R_i, the letter of the run that starts at the cut is free. Take it to be x_i. ∎

### 4.5 (c) and (d)

*(d) ⇒ (c).* Take A = 1 and ρ = 1 in (d).

*(c) ⇒ (d), in smooth towers.* Let B = B₆ be the constant of Lemma 6 for ρ = 6. Let s be a letter of R₀, n ≥ 0, and consider blocks to the right of s; the left side is the mirror image.
- For d ≥ 0 let a_d be the ancestor of s in R_{−d}. To the right of a_d take the second letter 2, t_d. It is at distance at most 6. By Lemma 6 at height n+d, the mass of t_d is at least B⁻¹ times that of a_d, and so at least B⁻¹·f_n(s).
- Let I_d be the set of descendants of t_d in R₀. Its mass at height n is at least B⁻¹·f_n(s). It lies to the right of s. Between s and I_d lie all descendants of the first letter 2 after a_d, so at least m_d letters. The right end of I_d is at distance at most 7·2^d from s.
- Choose d₁ with m_{d₁} > ρ and then d₂, d₃, … with m_{d_{i+1}} > 7·2^{d_i}. The intervals I_{d₁}, …, I_{d_k} are disjoint. For k ≥ AB their total mass is at least A·f_n(s).
- A block to the right of s that has a letter at distance at most ρ from s, and has at least 7·2^{d_k} letters, contains all of them. ∎

This proves Theorem 5: (a) ⇒ (c) ⇒ (b) ⇒ (a) and (c) ⇔ (d).

### 4.6 Proof of the corollary

K contains no 111. Let s be a letter of K. Its d-th ancestor a_d is the index of the run that contains the (d−1)-st one, with a₀ = s. For fixed d it tends to infinity with s.
- Let a_d ≥ 8, and let w be the factor of K that consists of a_d and the seven letters on each side. Extend w to a two-sided row without 111, for example by letters …1212… on both sides, starting with 2 or 1 so that no 111 arises. Expand this row with the first letters that K shows at one cut inside w. This is a tower, and the letters of w have in it the same descendants as in K.
- By 4.2, (c) holds in this tower and in its later rows, with constants that depend on R only. So Lemma 6 gives the comparison of a_d with the second letter 2 on either side.
- The construction of 4.5 uses the finitely many depths d₁, …, d_k only. So it works for all s ≥ s₀, on both sides. ∎

### 4.7 A power law for segments

For a word w and a ray y let μ_n(w; y) be the length of the n-fold expansion of w with first letters y at the cut where w starts.

> **Proposition 4.1.** (CR) holds if and only if there are c, α > 0 such that μ_n(w; y) ≥ c·l^α·L_n(y) for all n ≥ 0, all rays y, all l ≥ 3 and all words w of l letters that occur in a row of a smooth tower.

*Proof.* *If.* Let s be a letter of a row, y the ray at the cut before s, and w′ the word of the b letters after s. The mass of s is at most L_n(y). The bound for sw′ gives μ_n(w′) ≥ (c·(b+1)^α − 1)·L_n(y) for the mass of w′. This is at least the mass of s if b is large. The rows of a smooth tower read backwards form a smooth tower, so the same holds for the b letters before s. This is (c) with A = 1.

*Only if.* Let w occur in R₀. Choose the rows below R₀ anew, with first letters y at the cut where w starts. By 4.2 and Lemma 6 there is B = B₆, depending on R only, that serves for all rows of the tower. Let s be the heaviest of the first three letters of w. By Lemma 3 its mass is at least L_n(y)/3. Let a_r be the ancestor of s in R_{−r}, and U_r the segment of R₀ from s to the last descendant of the sixth letter after a_r. It has at most 7·2^r letters. Choose d with m_d ≥ 6.
- Let e and t be the first and the second letter 2 after a_{r+d} in R_{−r−d}. They are at distance at most 3 and 6 from a_{r+d}. Since e has at least 6 descendants in R_{−r}, all after a_r, the segment U_r ends within the descendants of e or before. The descendants of t in R₀ lie after those of e, and in U_{r+d}.
- So the mass of U_r is at most that of the letters from a_{r+d} to e. These are at most four letters, each of mass at most B times that of t. Hence the mass of U_{r+d} is at least 1+1/(4B) times that of U_r.
- If 7·2^{jd} ≤ l−2, then U_{jd} lies in w, and μ_n(w; y) ≥ (1/3)(1+1/(4B))^j·L_n(y). The largest such j is at least log₂((l−2)/7)/d − 1. This gives the claim for l ≥ 9. For 3 ≤ l ≤ 8, μ_n(w; y) ≥ L_n(y) by Lemma 3. ∎

## 5. The alphabet {1,3}: proof of Theorem 6

**The crossing maps are the complement.** Over {1,3} put i′ = 4 − i. Then g_c(iu) = i′·g_i^c(u) for c ∈ {1,3}, as in §2.1. Both c and i are odd. By induction on the length of u, g_c = C: indeed g_i^c(u) = C^c u = Cu.

**Recursion.** For a ray v and a height n write x = S_n(v), y = L_n(v), X = S_n(Cv), Y = L_n(Cv). One more expansion puts a new letter in front of v. Since g₁ = g₃ = C, a 3 becomes three letters with rays v, Cv, v, and

  new letter 1: (x, y, X, Y) → (x, 2x+X, Y, 2Y+y);
  new letter 3: (x, y, X, Y) → (y, 2y+Y, X, 2X+x).

At height 0 all four are 1. By induction x ≤ y and X ≤ Y.

**Claim.** y ≤ 3(x+Y) at every height, and so Y ≤ 3(X+y).           (5.1)

*Proof.* Heights 0 and 1 are clear. Primes denote the new values, and we assume (5.1) at all lower heights.
- *New letter 1.* y′ = 2x+X, and X ≤ Y ≤ Y′. So y′ ≤ 2x′+Y′.
- *New letter 3.* x′ = y, y′ = 2x′+Y and Y′ = 2X+x. We show Y ≤ 3Y′. Let x₀, y₀, X₀, Y₀ be the values one step earlier.
  - If that step added a 3, then X = X₀, x = y₀ and Y = 2X₀+x₀ ≤ 2X+x = Y′.
  - If it added a 1, then x = x₀, X = Y₀ and Y = 2Y₀+y₀. By (5.1), y₀ ≤ 3(x₀+Y₀) = 3x+3X. So Y ≤ 5X+3x ≤ 3Y′.
The second inequality is the first one for Cv. ∎

**One 1 against one 3: x ≤ 5Y.**
- *New letter 1.* x′ = x ≤ y ≤ Y′.
- *New letter 3.* x′ = y, and we compare with Y′ = 2X+x. If the step before added a 1, then y = 2x₀+X₀ ≤ 2x+X, because X₀ ≤ Y₀ = X. If it added a 3, then y = 2y₀+Y₀ = 2x+Y₀, and Y₀ ≤ 3(X₀+y₀) = 3X+3x. In both cases y ≤ 5x+3X ≤ 5Y′. If there is no step before, all values are 1.

So S_n(z) ≤ 5L_n(Cz). With (5.1), y ≤ 3(x+Y) ≤ 18Y, that is L_n(z) ≤ 18L_n(Cz).

**Rows.** Take a two-sided row over {1,3} with run lengths in {1,3}, and a height n.
- Every letter has an odd number of descendants in each later row. So the rays at the cuts before the letters are alternately v and Cv. A letter has mass x or y at every second place and X or Y at the others.
- The last letters of consecutive runs are at odd distance, since the runs have odd length, and they are different letters. So the last letters of all runs of 3s lie at places of one kind, say those with ray v. The last letters of all runs of 1s lie at places of the other kind.
- Six consecutive letters contain the last letters of two consecutive runs. These have masses y and X. By (5.1), max(y, Y) ≤ 3(y+X), and every letter has mass at most max(y, Y).

**No bounded length ratio.**
- *All first letters 3.* If only the letter 3 is added, X = 1 throughout. With y_n = L_n(333…) we get y_{n+1} = 2y_n+Y_n and Y_n = 2+y_{n−2} for n ≥ 2. So y_{n+1} = 2y_n+y_{n−2}+2. Hence y_n ≥ c·ω^n with ω³ = 2ω²+1, ω = 2.2055….
- *Alternating first letters.* Add a 1 and then a 3. The numbers (x, X, Y) become (2x+X, Y, 2Y+x). This is a nonnegative matrix with characteristic equation λ(λ−2)² = 1, that is (λ−1)(λ²−3λ+1) = 0. Its largest root is φ² with φ = (1+√5)/2, and its roots are simple. So S_n(v) ≤ c′·φⁿ along alternating rays v, with φ = 1.6180…. For the alternating ray v that begins with 1, the ray 3v is alternating too, and L_n(v) = S_{n+1}(3v). So L_n(v) ≤ c″·φⁿ.

The ratio grows at least like (ω/φ)ⁿ. ∎

## 6. Finite inductive proofs

### 6.1 The class of proofs

Let G be the group of permutations of the rays generated by g₁ and g₂, and Ĝ the group generated by g₁, g₂ and C. For g in Ĝ and a string u write g(uy) = g(u)·g|_u(y). By (2.1) the *section* g|_u is in Ĝ, and in G if g is in G. Put a = g₁⁻¹g₂ and ι = Cg₁. By (2.1) and Lemma 1,

  a(1u) = 1g₁u, a(2u) = 2g₂u, ι² = 1, ι(1u) = 1ιu, ι(2u) = 2Cg₂u, ιaι = a⁻¹.        (6.1)

A *mass function* is a function f from the rays to (0,∞) that depends on finitely many letters and satisfies f(ιy) = f(y). Read f(y) as the mass of a letter 1 that starts at a cut with ray y. A letter 2 there has the mass (Mf)(y) = f(y)+f(ay). The letters 1 and 2 that end at this cut have the masses f(Cy) and (Mf)(Cy), because ιg₁⁻¹ = C and ιaC = g₂⁻¹. Define

  (Tf)(1y) = f(y), (Tf)(2y) = (Mf)(y).

- *Tf is a mass function.* (Tf)(ι1u) = f(ιu) = f(u). As Cg₂ = ιa and aιa = ι, (Tf)(ι2u) = f(ιau)+f(aιau) = f(au)+f(u) = (Tf)(2u).
- *Lengths.* S_n = T^{n−1}1 and L_n = MS_n for n ≥ 1, by (2.2) and Lemma 4.
- *Expansion.* For a string p of k letters, (T^kf)(py) is the sum of the f-masses of the letters of the k-fold expansion of 1 with first letters p, placed from the ray y on. The same holds for (MT^kf)(py) and the letter 2. For k = 1 this is the definition and a(iu) = i·g_iu; then induct.

An *inequality* is a pair (q; ψ) of a string q and a finite real combination ψ = Σ c_j[η_j] of elements of Ĝ. Put ψf(y) = Σ c_j f(η_jy). A mass function f *satisfies* (q; ψ) if ψf(y) ≥ 0 for all rays y that begin with q. Every homogeneous linear inequality between masses of letters near one cut is a finite set of such pairs. The letters may lie on both sides and in several consecutive rows, and first letters may be prescribed: f belongs to the lowest row, and the masses in the rows above are written in f by the recursion. For example, (FC) at height n+1 is (Mf)(v)+(Mf)(g₂v) ≤ K(f(v)+f(g₁v)) for f = S_n.

**Definition.** A finite list V of inequalities is *formally inductive* if
- (A) there is n₀ ≥ 1 such that S_n satisfies V for all n ≥ n₀;
- (B) if a mass function f satisfies V, then Tf satisfies V.

It is *decided at depth D₀* if its strings q have length at most D₀ and if, for every member (q; ψ) and every string v of length D₀ that begins with q, one of the following holds:
- (i) ψS_n is not identically 0 on the rays that begin with v, for some n > max(n₀, D₀);
- (ii) ψ(T^{D₀}f) = 0 on these rays for every mass function f.

> **Theorem 7.** Let V be formally inductive and decided at some depth. Then there are no c and k₀ such that
>   (T^kf)(Cy) ≤ c·(MT^kf)(y)                (6.2)
> for every mass function f that satisfies V, all k ≥ k₀ and all rays y. Moreover, V contains neither (CR) nor any line of the table in §1.2, with any constant. (For (Q) and the lines marked "certificate" this is computer-assisted.)

For f = S_n, (6.2) is (SC) at height n+k.

*Excluded* are thus all finite lists that satisfy (A) and (B) and are decided at some depth, with any window, on both sides of the cut, in finitely many consecutive rows, and with inequalities required only for given first letters. The list may contain every identity that holds for all functions on rays. It may also contain relations between lengths that are always equalities, if they become such identities after a bounded number of expansions.

*Not excluded* are
- lists that are not decided at any depth: for every large D₀ some member vanishes, on some cylinder of depth D₀, for all true lengths of height above max(n₀, D₀), but not for T^{D₀}f for every mass function f (we know no example);
- steps that are valid for the true lengths but not for all mass functions, for example because they use that all letters are equal at height 0;
- infinite lists, for example with windows that grow with the height;
- constants that depend on the height;
- non-linear statements and case distinctions by size;
- lists that give (6.2) for the true lengths only, or only with a constant that depends on f;
- lists that give (6.2) for given first letters only, unless they contain a line of the table or give (S1), (Q) or (B) in the sense of the paragraph "Lists that imply (S1), (Q) or (B)" of §6.3. A list that gives (6.2) for all rays y that begin with 11, or for all that begin with 12, or for all that begin with 21, gives (S1) for z = 22…, (S1) for z = 21…, or (Q), so it is excluded. Not covered are, for example, lists that give (6.2) only for rays y that begin with 22. There (6.2) compares a 1 with the block 2211 on the other side of its cut, see §8.

The theorem does not say that (CR) is false.

### 6.2 Two identities that are allowed

Put b = g₂g₁⁻¹, ρ = ab⁻¹a, r = ρ² and t = (ba⁻¹b)². The elements r and t occur in [GS, Lemma 1.1].

> **Proposition 6.1.** For every function f on rays and all rays w,
>   f(w) − f(rw) − f(tw) + f(rtw) = 0.                (6.3)

*Proof.* By (2.1), b(1u) = 1g₂u and b(2u) = 2g₁u. So ρ(1u) = 1·σu with σ = g₁g₂⁻¹g₁. Here σ(1u) = g₁(1g₁⁻²g₁u) = 2u and σ(2u) = g₁(2g₂⁻²g₂u) = 1u, so σ² = 1. Hence r fixes every ray that begins with 1. In the same way ba⁻¹b(2u) = 2·σu, and t fixes every ray that begins with 2. Both keep the first letter. If w₀ = 1, then rw = w and rtw = tw. If w₀ = 2, then tw = w and rtw = rw. In both cases the sum is 0. ∎

This is case (ii) with D₀ = 0. The next one is a relation between lengths, not an identity for all functions.

> **Proposition 6.2.** Let d = g₂⁻¹g₁², as in Lemma 5, and P_f(w) = f(w) − f(dw) + f(b⁻¹aw). For f = S_n, n ≥ 1, and all rays w,
>   P_f(w) + P_f(ρw) = P_f(tw) + P_f(ρtw).                (6.4)
> This holds for f = Tf′ with any function f′, but not for every mass function f.

*Proof.* Let f = Tf′. If w₀ = 2, then tw = w. If w₀ = 1, all four rays in (6.4) begin with 1, and P_f vanishes there: d(1u) = 2a⁻¹u and b⁻¹a(1u) = 1a⁻¹u, so P_f(1u) = f′(u) − [f′(a⁻¹u)+f′(u)] + f′(a⁻¹u) = 0. This covers S_n = TS_{n−1} for n ≥ 2. For S₁ = 1 both sides are 2.

Now let f(y) = 2 if y begins with 1111, and f(y) = 1 otherwise. This is a mass function, since ι(1111u) = 1111ιu. For w = 1111… the left side of (6.4) is 3 and the right side is 2. ∎

So the lengths satisfy linear relations, at all rays and all heights, that do not come from two crossings leading to the same ray. This one is case (ii) with D₀ = 1. A list that contains it is covered by Theorem 7.

### 6.3 Proof of Theorem 7

Suppose first that (6.2) holds with c ≥ 1 and k₀. For g in G let |g| be its word length in g₁^{±1}, g₂^{±1}.

**Step 1: V holds near a constant.** Let v be a string of length D₀. By the expansion rule there is a finite family Γ(v) in G with

  (T^{D₀}f)(vy) = Σ_{γ∈Γ(v)} f(γy).                (6.5)

It has S_{D₀+1}(v) members, as f = 1 shows. Let (q; ψ) be a member of V, let v begin with q, and let n > max(n₀, D₀). Take y uniform on the strings of a fixed, sufficient length. (This fair law on strings is a tool and says nothing about the cuts of K.) An element η of Ĝ sends vy to η(v)·η|_v(y), and η|_v and all γ permute the strings y. So by (6.5) with f = S_{n−D₀} the mean of S_n(ηvy) is s·S_{D₀+1}(ηv), where s > 0 is the mean of S_{n−D₀}. Hence the mean of ψS_n(vy) is s·ψS_{D₀+1}(v). By (A) the values ψS_n(vy) are nonnegative. In case (i) they are not all 0 for some such n, so ψS_{D₀+1}(v) > 0.

*Consequence.* There is δ > 0 such that T^{D₀}h satisfies V for every mass function h with

  e^{−3δ} ≤ h(gy)/h(y) ≤ e^{3δ} for all y and g = g₁^{±1}, g₂^{±1}, C.                (6.6)

Indeed, by (6.5), ψ(T^{D₀}h)(vy)/h(y) is a combination of ratios h(gy)/h(y), with coefficients and elements g from a finite set that depends on V only. As δ → 0 it tends to ψS_{D₀+1}(v), uniformly in y. In case (i) this is positive. In case (ii) the expression is 0. There are finitely many pairs of a member and a string v.

By (B), T^{D₀+k}h satisfies V for all k ≥ 0. So (6.2) for f = T^{D₀}h gives

  (T^kh)(Cy) ≤ c·(MT^kh)(y) for all k ≥ k₁ = k₀+D₀, all y, and all h with (6.6).                (6.7)

**Step 2: (CR) would hold.** S_{n₀} satisfies V. By (6.2), S_n(Cy) ≤ c·L_n(y) for n ≥ n₀+k₀, and for smaller n the ratio is at most 2ⁿ. So (SC) holds, and by Theorem 1 (CR) holds with some R. We use this from now on, to contradict (6.7).

**Step 3: a short element is not a long crossing.**

(a) *There is B ≥ 1 with L_n(gy) ≤ B^{|g|}L_n(y) for all g in G, n and y.* By Lemma 1 and (CR), L(g₂y) ≤ R·L(Cg₂y) = R·L(y) and L(g₂⁻¹y) = L(Cy) ≤ R·L(y). Lemma 3(a) at Cg₁y, with g₁Cg₁ = C, gives L(Cg₁y) ≤ S(y)+L(Cy)+S(g₂Cy) ≤ (1+R+R²)L(y). So L(g₁y) ≤ R(1+R+R²)L(y), and L(g₁⁻¹y) = L(Cg₁Cy) ≤ (1+R+R²)L(Cy) ≤ R(1+R+R²)L(y).

(b) *Sections.* There is a homomorphism χ: G → ℤ with χ(g_c) = c [Mac], [GS, Lemma 0.1]. For a word w let G_w in G be the crossing of w. Let u have k letters. By (2.1), G_w|_u is the crossing of the k-fold expansion of w with first letters u. So χ(G_w|_u) is the sum of the letters of this expansion:

  χ(G_w|_u) = μ_{k+1}(w; u), with μ as in §4.7.

(L_{k+1} and S_{k+1} depend on the first k letters of a ray only.) If |g| ≤ ℓ, then |χ(g|_u)| ≤ ℓB^ℓ·L_{k+1}(u). Indeed each of the at most ℓ generators in g contributes ± a length S_{k+1} or L_{k+1} at a ray g′u with |g′| ≤ ℓ, and (a) applies.

(c) *For every ℓ there is I such that {y : gy = G_wy} has empty interior whenever |g| ≤ ℓ and w is a word of at least I letters in a row of a smooth tower.* Otherwise g and G_w agree on all rays that begin with some u. Then g|_u = G_w|_u, so μ_{k+1}(w; u) ≤ ℓB^ℓ·L_{k+1}(u). By Proposition 4.1, with the R of Step 2, this is false if w is long enough, depending on ℓ and R only.

(d) *For g, g′ in G the set {y : gCy = g′y} has empty interior.* Otherwise g|_{Cu}·C = g′|_u for some u, so C is in G. But Cg₁C = g₁⁻¹ would then give χ(g₁) = −χ(g₁).

**Step 4: the function h.** Choose D with e^{δ(D−1)} > 8c, and let I belong to ℓ = D+2 in (c).

*The word.* Put a 1 to the left and a 2 to the right of a cut. Expand k times, with first letters p to the right of the cut, and so Cp to the left. This gives m = S_k(Cp) letters on the left and n = L_k(p) on the right. For p uniform among the 2^k strings (a counting law on strings; the two sides are dependent, and only means are used), m has mean (3/2)^{k−1} and n has mean 2(3/2)^{k−1}. So some p has m ≥ n/2. Take k ≥ k₁ so large that min L_k ≥ 4I. Then m ≥ n/2 ≥ 2I. The m+n letters occur in a row of a smooth tower: start from the tower with 22 in R₀ of §4.4, whose row R₀ contains 12, and prescribe p at this cut.

*The rays.* For a ray z at the cut let β_jz (0 ≤ j < n) be the rays at which the letters on the right start. Let α_iz (1 ≤ i ≤ m) be the rays at which the letters on the left start, counted from the cut. Here α_i and β_j are in G, and β_jα_i⁻¹ is the crossing of the i+j letters between the two places. Let dist be the distance in the graph on the rays with edges y – g₁y and y – g₂y. Put

  Q = {β_jz, ιβ_jz : 0 ≤ j < n}, d(y) = min(D+1, dist(y, Q), dist(ιy, Q)), h(y) = e^{δd(y)}.

*Choice of z.* We want d(α_iz) = D+1 for I ≤ i ≤ m. If this fails, then for some g with |g| ≤ D and some j one of these holds:
- gα_iz = β_jz, or gια_iz = ιβ_jz. The second says (ιgι)α_iz = β_jz. As ιg_cι = g₁⁻¹g_c⁻¹g₁, we have |ιgι| ≤ D+2.
- gα_iz = ιβ_jz, or gια_iz = β_jz. As ιg = Cg₁g, gι = gg₁⁻¹C and CGC = G, this says g′Cα_iz = β_jz for some g′ in G.

At y = α_iz an element of length at most D+2, or an element g′C, agrees with the crossing β_jα_i⁻¹ of at least I letters. By (c) and (d) such y form a closed set with empty interior. The α_i are homeomorphisms, and there are finitely many triples (g, i, j). So the bad z form a closed set with empty interior. Take z outside it.

These are finitely many inequalities between rays. So they remain true if all rays are cut to their first N letters, N large. Define d with these strings and the graph on them. Then h depends on finitely many letters.

*h is a mass function with (6.6).* ιQ = Q and ι² = 1 give h(ιy) = h(y). A step g_c^{±1} changes dist(y, Q) by at most 1, and dist(ιy, Q) by at most 3, since |ιg_cι| ≤ 3. As C = ιg₁⁻¹, we have d(Cy) = d(g₁⁻¹y).

**Step 5: contradiction.** Take y = pz in (6.7).
- *Left side.* (T^kh)(Cpz) is the mass of the 1 on the left of the cut. It is the sum of the h-masses of the m letters on the left. The letter that starts at α_iz has mass at least h(α_iz) = e^{δ(D+1)} if i ≥ I. There are at least m−I+1 ≥ m/2 ≥ n/4 such letters. So the left side is at least (n/4)e^{δ(D+1)}.
- *Right side.* (MT^kh)(pz) is the sum of the h-masses of the n letters on the right. Here h(β_jz) = 1 and h(aβ_jz) ≤ e^{2δ}, as |a| ≤ 2. So it is at most 2n·e^{2δ}.

So (6.7) gives e^{δ(D−1)} ≤ 8c, against the choice of D. This proves the first claim.

**Step 6: the table.** Suppose V contains (CR) or a line of the table, with a constant K. By Step 1, for small δ the functions T^kh with (6.6) satisfy it for k ≥ D₀. For k < D₀ they satisfy it with a constant that depends on V and δ only, since by (6.6) all masses near one cut are within a bounded factor. We claim that then (6.7) holds with one constant c, and that (CR) holds. Steps 3 to 5 use nothing else, so they give the contradiction again.

(CR) for lengths follows from Theorems 1, 3 and 4, since ratios at heights below n₀ are bounded. The same derivations apply with T^{n−1}h and MT^{n−1}h in place of S_n and L_n, n ≥ 1, and they give (MT^kh)(Cy) ≤ c·(MT^kh)(y), and so (6.7). Indeed they use only
- the hypothesis near the cut, at all heights;
- (2.2), Lemma 1, Lemma 4 and Lemma 5, which hold for mass functions by §6.1;
- S ≤ L, which is f ≤ Mf, and Lemmas 2 and 3 and Theorem 2 without strictness;
- in §3.4, the start of the induction in Step 0;
- for (Q), the reduction to (S1) in §3.6, which uses (2.2) and, at its two lowest heights, only that ratios are bounded;
- that ratios at bounded heights are bounded, which is (6.6).

The proofs of Lemma 3, Theorem 2 and Step 0 use (2.2) and their lowest case. For h = 1 the lowest case reads 2 < 4 in both parts of Lemma 3, 2 < 4 in Theorem 2 (at n = 2), and 1 ≤ 4c in Step 0. So these hold for all h with (6.6) if δ is small. Lemma 2 follows from (2.2) for n ≥ 2. ∎

*Lists that imply (S1), (Q) or (B) (computer-assisted, through Theorem 4).* Let V be as in Theorem 7, and take one of these lines, with T^kf and MT^kf in place of S_n and L_n; for (Q) it reads (MT^kf)(u) ≤ K·(MT^{k+2}f)(21Cu). Then there are no K and k₀ such that this inequality holds for every mass function f that satisfies V, all k ≥ k₀ and all rays of that line. Indeed, suppose it does. S_{n₀} satisfies V, so the lengths satisfy the line from height n₀+k₀ on, and below that height with a larger constant. So (CR) holds by Theorem 4. By Step 1, T^{D₀}h satisfies V for h with (6.6) and small δ. So T^kh satisfies the line for k ≥ D₀+k₀, and for smaller k with a larger constant, by (6.6). The rest of Step 6 applies without change. ∎

*Laws.* The laws on strings in Steps 1 and 4 are tools inside the proof. The theorem and the paragraph before this one are statements about all rays, with no law.

## 7. Slow growth: proof of Theorem 8

Fix a ray x. Let R_i be the i-fold expansion of the letter 2 with first letters x, and put L_i = |R_i| = L_i(x). Let D_i be the number of 2s minus the number of 1s in R_i. The letters of R_i are the run lengths of R_{i+1}, so

  L_{i+1} = (3L_i+D_i)/2 = (3/2)L_i(1+d_i/3) with d_i = D_i/L_i, |d_i| ≤ 1.

Since R_i has no 111, L_{i+1} ≥ L_i+⌊L_i/3⌋ ≥ (4L_i−2)/3. As L₃ ≥ 3,

  L_i ≥ 2+(4/3)^{i−3} for i ≥ 3, and L_i ≤ (3/4)L_{i+1}+1/2.              (7.1)

**Input.** Let b = 1/20000. By [DB, Theorem A and Lemma 2] the following holds. Take a finite smooth word as input and apply 28 successive expansions, with any choice of first letters. Let D and L be the total discrepancy (2s minus 1s) and the total length of the last 15 of the 28 output rows. Then |D| ≤ bL+3600. (A finite smooth word is one whose repeated run-length sequences, with end runs of length 1 deleted, stay over {1,2}.) This input is computer-assisted; the constants 3588.9 and 3391.7 for the two signs are quoted in [BD, §2].

Every R_i is finite smooth: its sequence of run lengths, after deletion of end runs of length 1, is a factor of R_{i−1}, and factors of finite smooth words are finite smooth [DB, Lemma 1]. So for every T ≥ 28 and every choice of first letters

  |Σ_{j=0}^{14} D_{T−j}| ≤ b·Σ_{j=0}^{14} L_{T−j}+3600.              (7.2)

**Step 1: single rows.** Change the last first letter x_{T−1}. This complements R_T and changes nothing else in (7.2), so D_T changes its sign. Hence |D_T| ≤ b·ΣL_{T−j}+3600. By (7.1), ΣL_{T−j} ≤ 4L_T+30. So |d_T| ≤ 4b+3601/L_T for T ≥ 28. By (7.1) the L_T grow exponentially, uniformly in x. So there is T₁, the same for all x, with |d_i| ≤ 5b for i ≥ T₁. Moreover Σ_{T≥28} 3600/L_T is bounded uniformly in x.

**Step 2: ratios in a window.** Let T ≥ T₁+14 and 0 ≤ j ≤ 14. Then
  L_{T−j}/L_T = (2/3)^j·Π_{i=T−j}^{T−1}(1+d_i/3)^{−1} = (2/3)^j(1+ε), |ε| ≤ (1−5b/3)^{−14}−1 < 0.0012.

**Step 3: average over rows.** Put A = Σ_{j=0}^{14}(2/3)^j. Divide (7.2) by L_T and use Step 2:

  |Σ_{j=0}^{14}(2/3)^j d_{T−j}| ≤ 1.0012·bA + 0.0012·5b·A + 3600/L_T = 1.0072·bA + 3600/L_T.

Sum over T from T₁+14 to N−1. On the left, each d_i receives the total weight A, except for at most 14 indices near each end and those below T₁. These change the sum by a bounded amount, because |d_i| ≤ 1. So with a constant C₁ that does not depend on x or N,

  |Σ_{i<N} d_i| ≤ 1.0072·b·N+C₁.

**Step 4: logarithms.** For |s| ≤ 1/2, |log(1+s)−s| ≤ s². For i ≥ T₁ we have (d_i/3)² ≤ (5b/3)² < 7·10⁻⁹. Hence

  |log L_N − N·log(3/2)| ≤ (1.0072·b/3+7·10⁻⁹)N+C₂ ≤ 1.7·10⁻⁵·N+C₂,

with C₂ independent of x and N. For the first N₀ heights enlarge the constant. This is the first claim. The second follows by dividing the bounds for x and y. ∎

*Remark.* The exponential factor cannot be removed by this argument. The certificate has a fixed depth, so its error per row does not decrease. Boundedness of L_N(Cx)/L_N(x) needs a bound for the sum of d_i(Cx) − d_i(x) over all rows i. By (7.2) each row contributes at most about 0.0001 on average.

## 8. What is open

- **(CR) is open, and with it every line of the table in §1.2 and every item of Theorem 5.**
- *Data.* `code/data.cpp` computes all lengths for all strings up to n = 22. The largest ratios are:

| n | 8 | 12 | 16 | 20 | 22 |
|---|---|---|---|---|---|
| L_n(z)/L_n(Cz), for (CR) | 3.500 | 3.788 | 3.831 | 3.857 | 3.862 |
| S_n(z)/L_n(Cz), for (SC) | 2.286 | 2.530 | 2.574 | 2.594 | 2.597 |
| L_n(2v)/L_n(1v), for (FC) | 3.357 | 3.606 | 3.644 | 3.672 | 3.680 |
| max L_n/min L_n, for (BR) | 3.571 | 3.985 | 4.042 | 4.081 | 4.093 |
| S_n(1w)/L_n(2Cw), for (S1), z₀ = 1 | .512 | .539 | .552 | .557 | .559 |
| S_n(w)/(L_n(Cw)+L_n(g₂Cw)+S_n(g₂²Cw)), for (B) | .452 | .486 | .490 | .494 | .495 |

  They are maxima (no law), increase slowly in this range, and prove nothing about large n.
- *Longer blocks.* We do not know whether the bound for a 1 against the block 2211 or 2212 on the other side of its cut, with some constant, implies (CR). A limited search for certificates did not decide it.
- A failure of (CR) would refute (BR), and so Weakley's conjecture. We do not know whether (CR) implies (BR).
- *Where the cut comparison is used.* Theorem 3 of [FS] assumes the cut comparison at all late cuts of K, on both sides, which follows from (CR), and that the space of two-sided sequences all of whose words occur in K has finitely many minimal subsystems. Both are open.
- *Dekking's conjecture* that K contains every smooth word [De], and *Keane's question* whether the letter 2 has density 1/2 in K [Ke]: nothing unconditional in this note bears on either. All statements are worst case over all rays, or conditional on open worst-case statements (for the frequency of 2s: Theorem 9 and Corollary 10 in §9).
- *Cancellation at one cut (§9).* The statements (a), (b), (c) and the weaker rate in Theorem 9, and the hypothesis of Corollary 10, are open. We do not know whether e_m → 0.

## 9. Cancellation at one cut

For a string w over {1,2} let ℓ₀ℓ₁ℓ₂… be the row that comes from a letter 2 by |w| expansions with first letters w. Put

  r(w) = Σ_k(−1)^kℓ_k/Σ_kℓ_k and e_m = max_{|w|=m} |r(w)+r(Cw)|.

Call (#2−#1)/length the *bias* of a word. The next row has bias r(w) if its first letter is 2, and −r(w) if it is 1. So e_m is the largest difference between the biases of the two parts when a pair 22 is expanded m+1 times. This is the e_m of [CA, §8], where its consequences under a length-weighted law of first letters are discussed.

> **Theorem 9.** The following are equivalent.
> - (a) e_m = O(θ^m) for some θ < 1.
> - (b) max_{|w|=m} |r(w)| = O(θ^m) for some θ < 1.
> - (c) There are γ < 1 and c such that |#2−#1| ≤ c|u|^γ for every smooth word u (a finite smooth word, as in §7).
>
> If they hold, the first N letters of K contain N/2+O(N^γ) letters 2. If (a) holds with θ ∈ [2/3, 1), then (c) holds for every γ > 1+log θ/log(3/2). The weaker rate m·2^{√m}·e_m → 0 already implies that the letter 2 has density ½ in long smooth words, uniformly, and in K.
>
> **Neither (a), (b), (c) nor the weaker rate is proved.** (c) is a strong form of the open conjecture that long smooth words are balanced ([CH, Remark 1.37], see [OR, §1.2]). So exponential cancellation at one cut is not an easier target. Nothing unconditional follows for the density of 2s in K or for Dekking's conjecture.

*Laws.* The rates of e_m and (a) to (c) are worst case. The statement on K counts letters in its prefixes; these are smooth words, so the worst-case bound covers them, with no change of law. Nothing leads back from K to e_m.

### 9.1 Two lemmas

For |y| = n ≥ 1 let ψ_n(y) be the bias of the n-fold expansion of a 2 with first letters y, and let y° be y with its last letter changed. Put η_n = max_y |ψ_n(y)−ψ_n(Cy)| and A_n = 5η_n+5η_{n+1}+2η_{n+2}. For |w| = m we have ψ_{m+1}(w2) = r(w) = −ψ_{m+1}(w1). Hence

  ψ_n(y°) = −ψ_n(y) and η_n = e_{n−1}.                (9.1)

> **Lemma 7 (a new first letter, a crossing).** (a) |ψ_n(ju)−ψ_{n−1}(u)| ≤ η_n+2η_{n−1} for n ≥ 2 and j = 1, 2.
> (b) |ψ_n(gy)−ψ_n(y)| ≤ A_n for n ≥ 1 and g = g₁^{±1}, g₂^{±1}.

*Proof.* Write s ≈[t] s′ for |s−s′| ≤ t. Read backwards, a 2 has first letters Cg₂y, and the same letters in its last row. So ψ_n(Cg₂y) = ψ_n(y), and ψ_n(g₂y) ≈[η_n] ψ_n(y).

(a) A 2 with first letters 2u becomes 22 with first letters u and g₂u. So ψ_n(2u) is a weighted mean of ψ_{n−1}(u) and ψ_{n−1}(g₂u), and ψ_n(2u) ≈[η_{n−1}] ψ_{n−1}(u). Hence ψ_n(1u) ≈[η_n] ψ_n(2Cu) ≈[η_{n−1}] ψ_{n−1}(Cu) ≈[η_{n−1}] ψ_{n−1}(u).

(b) Let |v| = n. By (2.1), g₂(1v) = 2g₁²v and g₁²(1v) = 1g₂g₁v. The first identity gives

  ψ_n(g₁²v) ≈[η_n] ψ_{n+1}(g₂(1v)) ≈[η_{n+1}] ψ_{n+1}(1v) ≈[η_{n+1}+2η_n] ψ_n(v),

so g₁² changes ψ_n by at most 3η_n+2η_{n+1}. With this at n+1, the second gives

  ψ_n(g₁v) ≈[η_n] ψ_n(g₂g₁v) ≈[η_{n+1}+2η_n] ψ_{n+1}(g₁²(1v)) ≈[3η_{n+1}+2η_{n+2}] ψ_{n+1}(1v) ≈[η_{n+1}+2η_n] ψ_n(v).

The sum is A_n. For the inverses replace y by g⁻¹y. ∎

Let D_n be the diameter of the graph on the strings of length n with edges y – g₁y and y – g₂y. It is connected [GS, §3].

> **Lemma 8.** There is a constant B with D_n ≤ B·n·2^{√n} for all n ≥ 1.

*Proof.* Let T_i be the least length of a word in g₁^{±1}, g₂^{±1} whose first change of the ray 111… is at place i, counted from 0. Step 3 of the proof of [GS, Theorem 6.3] shows, with a constant C₁ (its bits 0, 1 are our letters 1, 2),

  T_{i+2+L} ≤ 2T_i+C₁2^{L/2} for i ≥ 0, L ≥ 1.

Use L = 2, 4, 6, … in turn, from i₀ = 0. After k steps the place is i_k = k²+3k, and T_{i_k} ≤ 2T_{i_{k−1}}+C₁2^k. So T_{i_k} ≤ 2^k(1+C₁k). A place i with i_{k−1} < i < i_k is reached by one step with L ≤ 2k from i_{k−1}, or from i_{k−2} if i ≤ i_{k−1}+2. So T_i ≤ 2^k(1+C₁k) again, with a larger C₁ to cover i = 1, 2.

Every string z of length n is reached from 11…1 by a word of length at most Σ_{i<n}T_i: if W(111…) first differs from z at place i, replace W by Wt, where t is a shortest word for T_i. So D_n ≤ 2Σ_{i<n}T_i. There are 2k+2 places in (i_{k−1}, i_k]. If n−1 lies there, the sum is at most a constant times k²2^k. As (k−1)² < n, this is at most a constant times n·2^{√n}. ∎

### 9.2 Proof of Theorem 9

**Step 1: (a) implies (b).** On a path from y to y° each edge changes ψ_n by at most A_n. By (9.1), 2|ψ_n(y)| = |ψ_n(y)−ψ_n(y°)| ≤ D_nA_n, that is

  max_{|w|=m} |r(w)| ≤ ½D_{m+1}(5e_m+5e_{m+1}+2e_{m+2}).                (9.2)

By Lemma 8, (a) with θ gives (b) with every larger θ.

**Step 2: splitting a smooth word.** Let u be a smooth word. It is a factor of a row obtained from one letter [DZO, Lemma 0.3]. Let u contain a 2 (else |u| ≤ 2) and be not the whole row (which is itself a whole expansion). Let j be the largest number such that u contains the whole j-fold expansion of a letter 2 of the row j levels above. That row is not the first one. In the row j+1 levels above, u meets the expansions of consecutive letters. All but the first and the last lie in u, so these are 1s by the choice of j, at most two. The parts of u in the first and the last split into whole expansions of letters, at most two for each number i ≤ j+1 of levels: a letter has at most two children, so on each side every level gives at most one whole expansion and one child that is covered in part. (If the first and the last are the same letter, u contains the whole expansion of one of its two children, and every level gives at most one.) An i-fold expansion of a 1 is a single letter or an i′-fold expansion of a 2 with i′ < i.

**Step 3: (b) implies (c).** Let (b) hold with θ; we may take 2/3 < θ < 1. Put q = 3/2. A row with bias ψ and length l has a next row of length l(3+ψ)/2. As Σ_n max|ψ_n| < ∞, all L_n(y) lie between c₁qⁿ and c₂qⁿ, which is (BR). So |#2−#1| is at most c₃(θq)ⁿ for an n-fold expansion of a 2. As θq > 1, this also holds for a 1. Hence, in Step 2, |#2−#1| for u is at most c₄Σ_{i≤j+1}(θq)^i ≤ c₅(θq)^j, while |u| ≥ c₁q^j. This is (c) with q^γ = θq, that is γ = 1+log θ/log q. With Step 1 this gives the stated range of γ.

**Step 4: the weaker rate.** If m·2^{√m}·e_m → 0, then max|ψ_n| → 0 by (9.2) and Lemma 8; since √(m+1) ≤ √m+1, the shifts of m cost a bounded factor only. By [OR, §1.2] this is equivalent to |#2−#1|/|u| → 0 as |u| → ∞, uniformly over smooth words u.

**Step 5: (c) implies (b), (b) implies (a), and K.** The row with bias r(w) is a smooth word. By (7.1) it has at least c(4/3)^m letters, |w| = m. So (c) gives |r(w)| ≤ c′(4/3)^{−(1−γ)m}. And e_m ≤ 2max|r(w)|. The prefixes of K are smooth words. ∎

### 9.3 A summable e_m

> **Corollary 10.** Let Σe_m < ∞. Then (CR) holds. Every smooth row x, and K, has a frequency of 2s: the share of 2s in windows of N letters converges as N → ∞, uniformly in the window and in x. The limit may depend on x.

The hypothesis is open and worst case; the conclusion counts letters in windows and does not give the value ½.

*Proof.* *(CR).* By the length rule in Step 3, L_{m+2}(w1) = L_{m+1}(w)(3−r(w))/2 and L_{m+2}((Cw)2) = L_{m+1}(Cw)(3+r(Cw))/2. The brackets lie in [2, 4] and differ by at most e_m, so |log| of their quotient is at most e_m/2. The other last letter is similar. So |log(L_n(x)/L_n(Cx))| ≤ ½Σe_m.

*Frequency.* Put T_k = Σ_{j≥k}A_j → 0. Let x_(j) be the j-fold run-length sequence of x. At a cut p of x_(j) let y be the first letters in the j rows below, down to x, and f_j(p) = ψ_j(y). If the letter after p is a 2, this is the bias of its expansion in x.

*All f_j(p) with j ≥ k ≥ 1 lie within 10T_k of each other.* Crossing a letter changes f_j by at most A_j. A cut of x_(j+1) is also a cut of x_(j), where its string loses the first letter. So this step changes f by at most η_{j+1}+2η_j ≤ A_j. Take cuts p of x_(i) and p′ of x_(j), j ≥ i ≥ k. Follow p′ down to level i, at a cost of at most T_i. Now go up with both: at each level l move each cut left to the nearest run boundary, across at most one letter, and pass to x_(l+1). This costs at most 4T_i in total. Cuts δ letters apart become ρ runs apart with ρ+⌊ρ/3⌋ ≤ δ+1. So δ decreases until δ ≤ 5. Then cross these letters, at a cost of at most 5T_i.

So the f_j(p) converge to a number Φ(x), uniformly in p and x.

*Windows.* Let k ≤ n. Except for at most 2·2ⁿ letters, a window of N letters consists of the expansions of M consecutive letters of x_(n). A 2 among them has bias within 10T_k of Φ(x). A 1 with first letters 1^i2… has the same expansion as a 2 of x_(n−i−1) that starts at the same cut. If n−i−1 ≥ k, its bias is within 10T_k of Φ(x). All other 1s have at most 2^k letters. Their share is at most 4·2^k/min L_n for large M. Let N → ∞, then n → ∞, then k → ∞. The bias of the window tends to Φ(x), uniformly. For K put x_(j) = K for all j and take cuts p ≥ 0; the cut 0 stays at 0. ∎

### 9.4 The rate over {1,3}

For a string w over {1,3} let d(w) be the quotient Σ(−1)^kℓ_k/Σℓ_k for the row that comes from a 3.

> **Proposition 11.** |d(w)+d(Cw)| ≤ 20·(0.9735)^m for all m and |w| = m (worst case). But d(3^m) → ω−2 = 0.2055…, with ω as in §5.

So over {1,3} the analogue of (a) holds, and those of (b) and (c) fail. Lemma 8 is what fails there: every crossing is C.

*Proof.* Take (x, y, X, Y) of §5 for w at height m+1, and (x₁, y₁, X₁, Y₁) for w1 at height m+2. Then y₁ = (2−d(w))y and Y₁ = (2+d(Cw))Y, so d(w)+d(Cw) = (yY₁−Yy₁)/(yY). Put p∧q = pq₁−qp₁. A new front letter acts on both vectors by the same matrix of §5. After a new 1 the six minors

  x∧y, x∧X, x∧Y, y∧X, y∧Y, X∧Y

become x∧X, x∧Y, 2(x∧Y)+x∧y, 2(x∧Y)+X∧Y, 4(x∧Y)+2(x∧y)+2(X∧Y)−y∧X, −(y∧Y). For a new 3 exchange x with X and y with Y. Besides (5.1) we have, by induction as in §5,

  y ≤ 5x+3X and Y ≤ 5X+3x.                (9.3)

Put τ = 63/40. *Claim:* in this order, the minors are in size at most (2/5)τ^m times 5(y−x), 5(x+X), 7x+3X+3Y, 7X+3x+3y, 8(y+Y)−x−X, 5(Y−X). For m = 0 the minors are 0, 2, 6, 6, 18, 0 and the forms are 10, 10, 19, 19, 46, 10. The step is six linear inequalities, which follow from x ≤ y, X ≤ Y, 11/40 and 2/5 times (5.1) (third and fifth minor), and 1/8 times (9.3) (sixth). So |y∧Y| ≤ (16/5)τ^m(y+Y).

Let φ = (1+√5)/2, q₁ = x+φy+φ²X and q₃ = X+φY+φ²x. After a new 1, q₁ is φ times the old q₃, and q₃ ≥ q₁. After a new 3 the roles are exchanged. At height 0 both are 2φ². So min(q₁, q₃) grows by a factor of at least φ in each step. As q₁ ≤ φ²(y+Y), we get y+Y ≥ 2φ^{m+1} at height m+1. By Theorem 6, y/Y lies in [1/18, 18], so (y+Y)²/(yY) ≤ 19²/18. Hence |d(w)+d(Cw)| ≤ (16/5)τ^m·(19²/18)/(2φ^{m+1}) < 20(τ/φ)^m, and τ/φ < 0.9735. Finally d(3^m) = L_{m+2}(3^{m+1})/L_{m+1}(3^m)−2 → ω−2 by the recursion for y_n in §5. ∎

### 9.5 Data

From exact lengths of all strings (maxima, no law):

| m | 6 | 10 | 14 | 18 | 21 |
|---|---|---|---|---|---|
| e_m | .2968 | .1176 | .0394 | .0167 | .0084 |
| max \|r(w)\| | .2000 | .0909 | .0323 | .0146 | .0073 |

They are not monotone (e₈ < e₉) and prove nothing about larger m. For m = 10 the two sides of (9.2) are .09 and 6.49, so (9.2) is of use for rates only. We do not know whether e_m → 0, nor whether this alone gives uniform balance.

## 10. Checks

`check.sh` (about one minute on two cores, under 2 GB) runs seven programs and compares their output with `expected/`.
- `code/words.py` compares (2.1), (2.2) and Lemma 1 with literal words (n ≤ 9; over {1,3} n ≤ 8), and checks the constants of §7 exactly.
- `code/data.cpp` tests Lemmas 1 to 3, Theorem 2, the identities used in §3.1 and in the reduction of (Q) to (S1), and the inequalities of Theorem 6 on all strings, for n ≤ 22 over {1,2} and n ≤ 20 over {1,3}, and prints the data of §8. No proof uses it.
- `code/sections.py` and, except for (S1) with z₀ = 1 and for (B), `code/certificates.py` recompute the certificates of Theorem 4.
- `code/cancellation.cpp` tests (9.1), Lemma 7 (n ≤ 20), the bound for (CR) in Corollary 10 (n ≤ 22) and (9.2) (n ≤ 11), and prints the data of §9.5. No proof uses it.
- `code/cancellation.py` checks the six inequalities for Proposition 11 exactly. It tests Proposition 11 for m ≤ 14, and e_m and the splitting in §9.2 on literal words.
- `code/identities.py` tests (6.1), the rules for T, (6.3), (6.4) and the example in Proposition 6.2 on all strings of length at most 11. No proof uses it.

`long.sh` runs `code/certificates.py` for (S1) with z₀ = 1 and for (B) (about 20 minutes on two cores).

The certificate behind (7.2) belongs to [DB].

## References

- [BD] J. Paglino, *Block discrepancy of the Kolakoski sequence: any o(N) cutting has mean |#2 − #1| at most 82.09 ppm* (84.81 ppm in versions 1 and 2), this repository, [density/block-discrepancy](../../density/block-discrepancy/NOTE.md).
- [BF] J. Paglino, *Regular biased fixed laws of the run-length derivative: a one-type criterion, and a three-edge lemma*, this repository, [measures/biased-fixed-laws](../../measures/biased-fixed-laws/NOTE.md).
- [CA] J. Paglino, *The two sides of a cut on average*, this repository, [structure/cut-averages](../cut-averages/NOTE.md).
- [CH] J. Cassaigne and R. Henry, *The complexity of smooth words over binary alphabets*, preprint, arXiv:2603.10733.
- [DB] J. Paglino, *The frequency of 2s in the Kolakoski sequence lies in [0.499975, 0.500025]*, this repository, [density/density-bound](../../density/density-bound/NOTE.md).
- [De] F. M. Dekking, *On the structure of self-generating sequences*, Séminaire de Théorie des Nombres de Bordeaux 1980–81, Exposé 31.
- [DZO] J. Paglino, *A zero-one law for opposite-parity repeats, and Dekking's conjecture*, this repository, [structure/dekking-zero-one](../dekking-zero-one/NOTE.md).
- [FS] J. Paglino, *What follows if the Kolakoski sequence has finitely many minimal subsystems*, this repository, [structure/finitely-many-subsystems](../finitely-many-subsystems/NOTE.md).
- [GS] J. Paglino, *The Kolakoski run-length decoding group*, this repository, [structure/group-structure](../group-structure/NOTE.md).
- [JMPR] D. Jamet, I. Marcovici, L. Poirier and T. de la Rue, *Frequency of patterns in smooth sequences over the alphabet {1,3}*, preprint, arXiv:2604.11387.
- [Ke] M. S. Keane, *Ergodic theory and subshifts of finite type*, in: Ergodic Theory, Symbolic Dynamics and Hyperbolic Spaces, Oxford University Press, 1991, 35–70.
- [Mac] N. MacAulay, *Group theory of the Kolakoski sequence*, preprint, arXiv:2605.14234.
- [OF] J. Paglino, *Fine structure of smooth words over two odd letters*, this repository, [relatives/odd-fine-structure](../../relatives/odd-fine-structure/NOTE.md).
- [OR] J. Paglino, *Balance along one tower of the Kolakoski recursion*, this repository, [measures/one-ray](../../measures/one-ray/NOTE.md).
- [We] W. D. Weakley, *On the number of C^∞-words of each length*, J. Combin. Theory Ser. A 51 (1989), 55–62.
