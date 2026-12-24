# Reading the Kolakoski sequence from right to left: forced letters, and at most three predecessors

**Author:** Johnny Paglino

*Version 5 (23 December 2026). New: Theorem D3 in §1.2, with its proof in §6.3: if K is recurrent and some smooth word does not occur in K, the frequency of the single word 1122 decides the density of 2. All other statements are unchanged. See `CHANGELOG.md`.*

**Abstract.** Let K = K₁K₂K₃… = 1221121221… be the Kolakoski sequence. A finite word over {1,2} is *smooth* if its run lengths, the run lengths of those, and so on, are again words over {1,2}; every factor of K is smooth. We ask how many of the letters after site t are needed to know the letter K_t, if all that is used is that the whole word is smooth. **From site 3 on, every letter of K is forced by the letters after it, and fewer than 7t of them are enough for site t.** Site 2 is never forced. The order t is attained. For most sites much less is needed: if t is drawn uniformly from {3,…,N}, the mean number of letters needed has the exact order log N. The probability that more than m are needed is at least 1/(7m) for all m ≥ 1 and N ≥ 60m, and at most (3360κ log m + C)/m, where κ = 0.58 by hand and κ < 0.00065 with a published computer-assisted bound on letter frequencies. Whether C/m is an upper bound is open. We also give an exact formula for the number of sites whose forcing letters reach a given site. The factors of K of length n have pairwise different sets of continuations of length m in K, once m is large enough. For the set of all smooth words, m ≥ C·n^θ is large enough, with θ = 1.26 by hand. These two statements answer questions that version 1 left open. We prove that K₃K₄K₅… is recurrent if and only if K contains every smooth word or has a factor, starting at site 3, that is ∞-regular in the sense of Della Corte. In the second case the reversal of every prefix of K₃K₄K₅… occurs in K at linear distance. **So if K is recurrent and misses a smooth word, a natural frequency of the single word 1122 decides the density of 2: the density is then 1/2 if and only if that frequency is 1/18.** Neither the hypothesis nor such a frequency is known. The results of version 1 are kept: every smooth word of length at least C·n^θ has at most three predecessors of length n, three is best possible for smooth words, and this determines the cost of deciding by one message whether two words concatenate. No unconditional statement follows on the density of 2s in K, and none on whether every smooth word occurs in K.

**Status.** Proved. The results of version 1 (Theorem 1, Corollaries 2 and 3, Theorem 4) were checked by two independent referees. *Added in version 2:* Theorems A to F with their corollaries, Proposition C2, and the parts of Theorem 4.1 that use them. Their proofs were checked step by step by an independent reader, and another independent referee then read the whole text of version 2 and checked every proof. The repairs asked for are applied. *New in version 3:* the lower bounds in Theorem B(a) and B(c), the constant 3360 in Theorem B(b), Proposition B1, Corollary B2 and Lemma 11. A first independent reader checked the lower bound with the constant 1/64 and the count of Proposition B1 with a bounded error, found both correct, and then proved the sharper forms that are stated here, and the constant 3360. For this note the proofs were rewritten in its notation, and some steps were written out; among these are the bounds for L(s) in the proof of Corollary B2. A second independent reader, who had no part in these proofs, then read the text of version 3, checked every new proof from the definitions, and tested the new statements with a separate program. The repairs asked for are applied. The exponent and the constants that rest on a cited computer-assisted bound are named in §1.1. `check.sh` tests the statements on finite ranges; no proof uses it, except for one explicit constant in the remark after Theorem E. *New in version 4:* Proposition D1 and Corollary D2 were checked by one independent reader. The proof was then rewritten in the notation of this note. The remark on cut 1 was found by an independent reader, and its proof in §6.3 is new text. Another independent reader then read all new parts of version 4 in the present text and checked every proof from the definitions. The repairs asked for are applied. The data on cut 2 come from two programs up to 10⁸ and from one program beyond. *New in version 5:* Theorem D3. Its proof is by hand. It was found by two AI tools working separately, in slightly different forms, and each form was checked by one AI reader who was not blind. An independent AI reader then read the new parts of version 5 in the present text, proved the theorem again before seeing its sources, checked every constant, and tested the count (12c) with a separate program. The reader found no gap. The repairs asked for concern wording and are applied. The converse in Remark 3 after the proof is due to this reader. It was checked by the AI tool that wrote this version and by one other AI tool, which was not blind; there was no separate blind reading of it.

**Disclosure.** These results were discovered with AI research tools, directed by the author. The proofs of versions 1 and 2 were checked by independent AI referees. The new parts of version 3 were checked by two independent AI readers; the first of them also proved the sharper forms, as described under *Status*. The new parts of version 4 were checked by an independent AI reader; Proposition D1 and Corollary D2 had also been checked by another one in an earlier wording. The new part of version 5 was checked by an independent AI reader in the present text, and in earlier wordings by AI readers who were not blind.

---

## 1. Results

### 1.1 Setting

**Languages.** For x ∈ {1,2}^ℤ without constant tails let Δx be the two-sided sequence of its run lengths, defined up to a shift. X is the set of x with Δ^j x ∈ {1,2}^ℤ for all j ≥ 0. It is closed, and invariant under shifts, reversal, exchange of the letters, and Δ. Let S be the set of finite factors of points of X, and L(K) the set of factors of K. **𝓛 denotes S or L(K)**, 𝓛_n is the set of its words of length n, and p(n) = p_𝓛(n) = |𝓛_n|. By Lemma 1 below, S is the set of smooth words and L(K) ⊂ S. *Dekking's conjecture* says that L(K) = S, that is, every smooth word occurs in K. It is open.

A word u of length n is a *predecessor* of v in 𝓛 if uv ∈ 𝓛, and w is a *continuation* of v if vw ∈ 𝓛. If u is the only predecessor of v of length |u| in 𝓛, we call v a *forcing continuation* of u in 𝓛.

**Partial sums.** P(n) = K₁+…+K_n, P(0) = 0. Run i of K has length K_i and ends at site P(i); its letter is 1 for odd i and 2 for even i. Put

λ(n) = P(n) − 1 and ρ(n) = P(n) + 1.

Exponents on P, λ, ρ denote iteration.

**Bands.** A *band for K* is a triple (α, β, c₀) with 1 < α ≤ β and αn − c₀ ≤ (letter sum) ≤ βn + c₀ for all blocks of n letters of K. Put κ = 1/log α − 1/log β (natural logarithms). These bands are allowed; the proofs are in §8.

| α, β | κ | source |
|---|---|---|
| 4/3, 5/3 | 1.519 | 111 and 222 do not occur; c₀ = 2/3 |
| 1.4303, 1.5697 | 0.577 | by hand, [DZ, Lemma 9.2] |
| 1.49992, 1.50008 | 0.00065 | (B) of §8, computer-assisted, from [CH]; c₀ is not effective |

**Which statements use a computer.** Only those that use the third band: the value κ < 0.00065 in Theorem B(b), two of the numbers after Theorem A, two of the numbers after Corollary B2, and the exponent θ = 1.00027 in Corollary 2(b) and Theorem E, and so in part 1 of Theorem 4. One explicit constant in the remark after Theorem E uses a small enumeration of our own. The observed values for finite ranges (after Theorem A, at the end of §4 and at the end of §6.3) come from `check.sh` and are not used in proofs; the longer range at the end of §6.3 comes from a program in our note prefix-returns. The range for cut 2 quoted after Theorem D3 is that longer range. The bound n ≥ 66,008,055,103 in the remark on cut 1 rests on the scan in that note, and Remark 2 after the proof of Theorem D3 on a cited computer-assisted bound. The proof of Theorem D3 uses no computer. Everything else is proved by hand.

**Laws.** Averages over sites occur in Theorem B, Corollary B2 and Theorem F only. There *t is uniform on the sites {3,…,N} of K*, and the statements are counts, true for every N. Here N and m are integers. Changes of law occur in two places and are flagged there: in the remark after Corollary B2, and in a condition of Theorem F. Proposition B1 holds for every site and uses no law. In Theorem 4 the only randomness is in the coins of the two players, and the error bound holds for every input. The proof of Corollary 3(b) uses densities of sites in one sequence. All other statements are deterministic.

### 1.2 Reading K backwards (added in version 2, extended in version 3)

For t ≥ 1 let **R(t)** be the least m such that only one letter a has aK_{t+1}K_{t+2}…K_{t+m} ∈ S, and R(t) = ∞ if there is no such m. Then a = K_t. The competitor is any smooth word, not only a factor of K, so R(t) is an upper bound for the number of letters needed inside K.

**Theorem A (every letter from site 3 on is forced).**
- *(a) R(t) < 7t for every t ≥ 3. Moreover R(1) = 2 and R(2) = ∞.*
- *(b) Call r ≥ 3 a root if K_{r+1} = K_{r+2}. Every t ≥ 3 is t = λ^j(r) for exactly one j ≥ 0 and one root r, and R(t) = ρ^j(r+1) − λ^j(r) + 1.*
- *(c) The order t is attained. For every band, limsup R(t)/t ≤ β⁴ − 1, and along the sites a_j = λ^j(3) = 3, 4, 5, 6, 8, 11, 16, 23, 33, … we have liminf R(a_j)/a_j ≥ α³ − 1.*

By hand the two numbers in (c) are 5.08 and 1.92; with the computer-assisted band they are 4.07 and 2.37. By computation, the largest value of R(t)/t for 3 ≤ t ≤ 200,000 is 3.9432 (rounded), at t = 30,250.

**Corollary A1.** *(a) Let s ≥ 3. The 7(s+n) letters after the block K_s…K_{s+n−1} are a forcing continuation of this block in S, and so in L(K).*
*(b) If 3 ≤ t < t′ and K_t ≠ K_{t′}, then the longest common prefix of K_{t+1}K_{t+2}… and K_{t′+1}K_{t′+2}… is shorter than 7t.*

**Theorem B (mean and tail).** *Law: t is uniform on {3,…,N}.*
- *(a) There are absolute constants 0 < c < C such that the mean of R(t) lies between c log N and C log N, for all N ≥ 3.*
- *(b) For each band there is a constant C such that Pr(R(t) > m) ≤ (3360κ log m + C)/m, for all N ≥ 3 and m ≥ 1.*
- *(c) For all N ≥ 3 and m ≥ 1*

  *Pr(R(t) > m) ≥ (1/(4(m+2)))·(1 − (1.22m + 8.5)/(N−2)).*

  *In particular Pr(R(t) > m) ≥ 1/(7m) for all m ≥ 1 and N ≥ 60m. Moreover, for every ε > 0 there is M such that Pr(R(t) > m) ≥ (1/4 − ε)/m for all m ≥ M and N ≥ Mm.*

Part (c) uses no band and no computer. It replaces the lower bound of version 2, which had an unspecified constant and an extra factor 1/(1+κ log m). In (b) version 2 had 11760 in place of 3360. With the computer-assisted band the constant C in (b) is not effective. If bands with α and β arbitrarily close to each other are allowed, which is open, then (b) gives Pr(R(t) > m) ≤ C(1 + o(log m))/m, uniformly in N.

**The matching upper bound is open:** we do not know whether Pr(R(t) > m) ≤ C/m for all N and m, with one constant C. Theorem F in §5 gives an equivalent form of this and two sufficient conditions, all of them open.

**An exact count.** Let e(t) = t + R(t) − 1 for t ≥ 3. The letter K_t is forced by the letters at the sites t+1, …, e(t)+1, and not by those at the sites t+1, …, e(t). How many of the *windows* (t, e(t)] contain a given site s? For s ≥ 3 put b₀ = s and

b_{j+1} = min{z ≥ 1 : P(z) ≥ b_j − 1}, j ≥ 0.

Let L = L(s) be the least j with b_j ≤ 6. Let c_j = 1 if b_j = P(b_{j+1}) + 1, and c_j = 0 otherwise. A bracket [·] is 1 if the condition in it holds, and 0 if not.

**Proposition B1 (exact count).** *For every s ≥ 3*

*#{t ≥ 3 : t < s ≤ e(t)} = L + Σ_{j<L} c_j + [s ≥ 4] + [b_L = 6].*

*So the difference from L + Σ_{j<L} c_j is 0, 1 or 2. Moreover, let 0 ≤ a < b, and let V be the number of pairs (r, j) with r a root, a ≤ j < b and λ^j(r) < s ≤ ρ^j(r+1). Then V ≤ 2(b−a) + 7. If b ≤ L, then V differs from b − a + Σ_{a≤j<b} c_j by at most 7.*

**Corollary B2.** *Law: t is uniform on {3,…,N}, and the sums are counts. For each band there is a constant C such that for all N ≥ 3*

*log N/log β − C ≤ (1/N) Σ_{t=3}^{N} min(R(t)−1, N−t) ≤ 2 log N/log α + C.*

By hand the factors of log N are 2.21 and 5.59; with the computer-assisted band they are 2.46 and 4.94, and C is not effective. The lower bound also holds for the mean of R(t). The upper bound is about the truncated sum only; it does not give the constant C in Theorem B(a).

*Change of law.* The proof of Corollary B2 adds the identity of Proposition B1 over s = 3, …, N, each site once. The site b_j is an ancestor of s. For s uniform on {3,…,N} it is not uniform on an initial interval: a site z has the weight #{s ≤ N : b_j(s) = z}, the number of its descendants. Nor is there a reason to treat the c_j as fair bits. No such replacement is made here.

**Follower sets.** For u ∈ 𝓛_n let F_m(u) = {v ∈ 𝓛_m : uv ∈ 𝓛}. It is not empty (Lemma 1). Version 1 asked whether the sets F_m(u), u ∈ L(K)_n, are pairwise different for large m.

**Theorem C (follower sets in K).** *Here 𝓛 = L(K).*
- *(a) For every n there is m_K(n) such that for all m ≥ m_K(n) the sets F_m(u), u ∈ L(K)_n, are pairwise different. One may take m_K(n) = 7(a(n)+n), where a(n) is the largest, over the words of L(K)_n that occur at a site ≥ 3, of the first such site.*
- *(b) Either every factor of K has a forcing continuation in L(K), or for every large n exactly two words of L(K)_n have none, namely K₁…K_n and K₂…K_{n+1}. The second case occurs if and only if K₃K₄K₅… is recurrent and K is not.*

A one-sided sequence is *recurrent* if each of its prefixes occurs in it infinitely often. It is not known which case of (b) holds. The threshold m_K(n) depends on where the words first occur, and we have no bound for a(n). Proposition C2 in §6.2 describes the two-sided limits of K in the second case.

**Corollary C1.** *If some suffix of K is recurrent, then K₃K₄K₅… is recurrent.*

The *column* of the cut M (the place after site M) is the 0-1 sequence (M, P(M), P²(M), …) mod 2. This is Della Corte's "history of parity of the integrals" [DC, Definition 7]. Two cuts have the same column exactly when the factor of K between them is ∞-regular [DC, Definition 3].

**Theorem D (recurrence from site 3).** *K₃K₄K₅… is recurrent if and only if L(K) = S or some cut M ≥ 3 has the same column as cut 2.*

For K in place of K₃K₄K₅… and cut 0 in place of cut 2 the corresponding statement is in substance due to Della Corte; see §12. He conjectures that K has no ∞-regular factor [DC, Conjecture 1]. If this holds, or if only cut 2 is never repeated, then *K₃K₄K₅… is recurrent ⟺ K is recurrent ⟺ L(K) = S*.

Write H = K₃K₄K₅… and H_l for its prefix of length l. The next two statements are about prefixes of H, not of K. They were added in version 4.

**Proposition D1 (reversals at linear distance).** *Suppose that some cut M ≥ 3 has the same column as cut 2. Then there is a constant C, which depends on M, such that for every l ≥ 1*
- *(a) the reversal of H_l occurs in K₁…K_n for some n ≤ C(l+1);*
- *(b) H_l = K_{n+1}…K_{n+l} for some n with 3 ≤ n ≤ C(l+1), so the prefixes of H return at linear distance;*
- *(c) if K_M = 2, then the prefixes of K also return at linear distance, and K is recurrent.*

**Corollary D2.** *If H is recurrent, then L(K) = S, or (a) and (b) hold.*

It is not assumed that K is morphic. The two cases of Corollary D2 may hold at the same time. If L(K) = S and no cut M as in Proposition D1 exists, we have no bound for the distances. Whether such a cut exists is open. §6.3 gives finite data.

For a word w let #_w(n) be the number of places at which w occurs inside K₁…K_n. The word w has the *natural frequency* f in K if #_w(n)/n → f as n → ∞. The density of 2 is the natural frequency of the word 2. The next theorem was added in version 5.

**Theorem D3 (one word decides the density).** *Suppose that K is recurrent and that some smooth word does not occur in K.*
- *(a) If a word has a natural frequency in K, then the reversed word has the same natural frequency.*
- *(b) If 1122 has a natural frequency d in K, then the density of 2 exists. It is x − 1, where x is the positive solution of (1 − 2d)x² = x + 1/2. In particular it is 1/2 if and only if d = 1/18. The same holds with 2211 in place of 1122.*

*What is used.* The proof uses only that some cut M ≥ 3 has the same column as cut 2. Under the hypothesis of the theorem there is such a cut, by Corollary C1 and Theorem D. If there is one, (a) and (b) hold whether or not K is recurrent and whether or not a smooth word is missing.

*What is not known.* The theorem is conditional. No cut M ≥ 3 with the column of cut 2 is known, and there is none with M < 99,012,092,372 (computer-assisted, by one program; see the data in §6.3). We do not know whether K is recurrent, whether a smooth word is missing, or whether 1122 or 2211 has a natural frequency. If K contains every smooth word, the hypothesis of the theorem fails.

*Remark (cut 1).* If K is recurrent and L(K) ≠ S, then the column 1^∞ of cut 1 occurs at infinitely many cuts n < P(n) < P²(n) < …. In substance this is due to Della Corte: his Lemmas 8 and 9 together give an ∞-regular prefix of K in this case, and his Theorem 2 is the weaker form with an ∞-regular factor. A proof in our terms is at the end of §6.3. Every cut n ≥ 2 with this column satisfies n ≥ 66,008,055,103 (computer-assisted; the scan behind it was done by two programs).

### 1.3 Smooth words

**Two recursions.** Let g(r) be the largest letter sum of a word of S of length r. Put M₀ = 1 and M_{j+1} = 1+g(M_j). Put t₀ = 1, t₁ = 2, t₂ = 3, and for j ≥ 2 let t_{j+1} be the least letter sum of a word of S of length t_j. For n ≥ 1 let k(n) be the least k with t_k ≥ n.

**Theorem 1.** *Let n ≥ 1 and m ≥ M_{k(n)}. Every v ∈ S of length m has at most three predecessors u ∈ {1,2}^n with uv ∈ S, and at most three continuations w ∈ {1,2}^n with vw ∈ S. The same holds with L(K) in place of S.*

For S, three cannot be replaced by two when n ≥ 2 (remark at the end of §7). The number of smooth words of length n grows like a power n^{2.7…} [CH], so a long smooth word excludes all but three of a growing number of candidates. The list may be empty for L(K), since K is not known to be recurrent; for S it is never empty.

**Corollary 2.** *There are constants C with M_{k(n)} ≤ C·n^θ for all n, in each of these cases:*
- *(a) θ = log(5/3)/log(4/3) = 1.77566…, using only that 111 and 222 do not occur;*
- *(a′) θ = 1.26, using a letter-frequency bound proved by hand in our note [DZ];*
- *(b) θ = log(1.50008)/log(1.49992) = 1.00026…, using the bound (B) of §8, which is computer-assisted. This C is not effective.*

**Corollary 3.** *(a) If m ≥ M_{k(n)}, at most three words of 𝓛_n share the same F_m. So there are at least p(n)/3 different sets F_m(u), u ∈ 𝓛_n.*
*(b) For every n there is m₀(n) such that for all m ≥ m₀(n) every u ∈ S_n has a forcing continuation in S of length m. So the sets F_m(u), u ∈ S_n, are pairwise different.*

Version 1 asked whether m₀(n) can be of order n^θ. It can (added in version 2):

**Theorem E (forcing continuations of smooth words).** *For each θ of Corollary 2 there is a constant C such that for all n ≥ 1, all u ∈ S_n and all m ≥ C·n^θ, some v ∈ S_m has u as its only predecessor of length n in S.*

*Remark.* For θ = log(5/3)/log(4/3) the constant C = 100 works. This value uses an enumeration by computer: every smooth word of length at most 12 has a forcing continuation of length 45 (`code/backward.py`, part 7).

Theorem E is about S. It is a statement about K only if Dekking's conjecture holds; then it gives m_K(n) ≤ C·n^θ in Theorem C.

### 1.4 The cost of deciding whether two words concatenate

Fix 𝓛, n and m, known to both players. Alice holds u ∈ 𝓛_n and Bob holds v ∈ 𝓛_m. Alice sends one string of c bits, and Bob must say whether uv ∈ 𝓛. The cost is c. There is no limit on computation.
- *D* is the least cost without coins, when Bob is always right.
- *R^pub*: both players see one string of fair bits, which is not charged.
- *R^priv*: each player has a string of fair bits that the other does not see. The two strings are independent.

*Law.* In R^pub and R^priv Bob may err with probability at most 1/3 **for every input pair** (u,v). The probability is over the coins only. No law is placed on words.

**Theorem 4.** *Let m ≥ M_{k(n)} and p = p(n).*
1. *log₂(p/3) ≤ D ≤ ⌈log₂ p⌉. Moreover (version 2) D = ⌈log₂ p⌉ in two cases: 𝓛 = S and m ≥ m₀(n) as in Corollary 3(b), for instance m ≥ C·n^θ with C, θ as in Theorem E; 𝓛 = L(K) and m ≥ m_K(n).*
2. *1 ≤ R^pub ≤ 2 for n ≥ 2. With three public bits Bob need never err when uv ∈ 𝓛.*
3. *log₂ log₂(p/3) − 1 ≤ R^priv ≤ log₂ log₂ p + 12 for n ≥ 3.*

By Lemma 1(d), log₂ p = Θ(log n), so these costs are Θ(log n), Θ(1) and log₂ log₂ n + O(1). The bounds do not depend on m.

## 2. Facts about the two languages

For a finite word w let Dw be the list of its run lengths, where a run of length 1 at either end is deleted. The word w is *smooth* if every D^i w is a word over {1,2}.

**Lemma 1.** *(a) S is the set of smooth words. (b) L(K) ⊂ S. (c) In S and in L(K) every word has continuations of every length. (d) n+1 ≤ p_{L(K)}(n) ≤ p_S(n) ≤ 24·n^{4.82} for n ≥ 1.*

*Proof.* (b) Put z_i = K_i for i ≥ 1 and z_i = K_{2−i} for i ≤ 0. The run of z₁ = 1 is a singleton, as z₀ = z₂ = 2. To its right the run lengths are K₂, K₃, …, and the same to its left. So Δz = z and z ∈ X. (c) is clear.

(a) Let w be a factor of x ∈ X. The runs kept by D are complete runs of x, so Dw is a factor of Δx, shorter than w; use induction. Conversely let w be smooth. If w is empty, has one run, or is 12 or 21, it occurs in K. Otherwise Dw is nonempty, shorter than w and smooth, so it is a factor of some y ∈ X. Expand y into runs, with the letters that match w. The runs next to those of Dw have length at least 1, so they contain a deleted end run of w. So w is a factor of a point of X.

(d) *Lower bound.* K is not eventually periodic. Otherwise let q be its least eventual period; q ≥ 2, since K is not eventually constant. A period contains an even number q′ ≤ q of runs, and K, as its own run-length sequence, has eventual period q′. So q′ = q and all late runs have length 1, a contradiction. By Morse and Hedlund, p(n) ≥ n+1. *Upper bound.* Let w ∈ S_n occur in x ∈ X. It is determined by its first letter, the number (1 or 2) of its sites in the run of x through that letter, and the next R = ⌈3n/4⌉ run lengths. For among three consecutive letters of a word of S there is a 2, so these runs cover at least R+⌊R/3⌋ ≥ n−1 sites. So p_S(n) ≤ 4·p_S(⌈3n/4⌉). As ⌈3n/4⌉−3 ≤ (3/4)(n−3), after at most log_{4/3} n + 1 rounds the length is at most 3, and p_S(3) = 6. This gives 24·n^{log 4/log(4/3)}. ∎

**The row z.** We keep the notation z of this proof. K is the right half z₁z₂… of z, and for r ≥ 1 run r of z is run r of K. So *the derivative of z is z again, with the same indices.* This is used in every step of §3. We also use often that X contains every expansion of its points: if y ∈ X, the sequence with run lengths y, in either colouring, is in X.

**Expansions.** For q ∈ {1,2} let q̄ = 3−q. For a sequence a = a₀a₁… over {1,2} let E_q(a) = q^{a₀} q̄^{a₁} q^{a₂}….

## 3. Proof of Theorem A and Corollary A1

Lemmas 1 to 4 keep the numbers they had in version 1; Lemmas 2 to 4 are in §7. Lemmas 5 to 10 were new in version 2. Lemma 11, new in version 3, is in §4.

Put A(t) = R(t) − 1. As S consists of the factors of points of X, A(t) is the largest m for which some y ∈ X has y_t ≠ K_t and y_i = K_i for t < i ≤ t+m. Put e(t) = t + A(t), the last site of this agreement. Two-letter words are smooth, so A(t) ≥ 1.

**Lemma 5 (one step).** *Let t ≥ 1. (i) If K_{t+1} = K_{t+2}, then A(t) = 1. (ii) If K_{t+1} ≠ K_{t+2}, then t = λ(r) for a unique r ≥ 2, and A(t) = 2 + K_{r+1} + … + K_{r+A(r)} if A(r) is finite. If A(r) = ∞, then A(t) = ∞.*

*Proof.* (i) If y agrees with K at t+1 and t+2, then y_t ≠ K_{t+1} and K_t ≠ K_{t+1}, as there are no triples. So y_t = K_t.

(ii) A run of K ends at site t+1 ≥ 2, so t+1 = P(r) with r ≥ 2.
*Upper bound.* Let y ∈ X have y_t ≠ K_t and agree with K on t+1, …, t+m, m ≥ 2. In both rows a run ends at t+1. One of y_t, K_t equals K_{t+1}, so one of these two runs has length 1 and the other has length 2. Index the derivative y′ of y so that this run of y has index r. Then y′ ∈ X and y′_r ≠ K_r. Let h be the length of the agreement of y′ and K on r+1, r+2, …; so h ≤ A(r) < ∞. After site t+1 the two rows have the same colours, and h runs of equal lengths. Of the next two runs one has length 1 and the other has length 2, so the rows agree on exactly one more letter. So m ≤ 1 + (K_{r+1}+…+K_{r+h}) + 1.
*Lower bound.* Let y′ ∈ X have y′_r ≠ K_r and agree with K on r+1, …, r+h, where h = A(r), or h is any number if A(r) = ∞. Expand y′ into runs, so that run r ends at site t+1 in the colour K_{t+1}. The result is in X. It differs from K at t, because the runs that end at t+1 have lengths 1 and 2, and as before it agrees with K on at least 2 + K_{r+1}+…+K_{r+h} letters after t. ∎

This uses that the derivative of K, as a reference row, is again K with the same indices. That is why the same maps λ and ρ act at every level.

*Sites 1 and 2.* K₂ = K₃, so A(1) = 1. For t = 2 we have t+1 = 3 = P(2), so r = 2 = t. If A(2) were finite, Lemma 5 would give A(2) ≥ 2 + A(2). So R(2) = ∞.

*Proof of (b).* Let t ≥ 3. If K_{t+1} = K_{t+2}, then t is a root and e(t) = t+1. Otherwise t = λ(r) with P(r) = t+1 ≥ 4. As P(2) = 3, r ≥ 3. As P(3) = 5 and P increases by at least 1 at each step, P(r) ≥ r+2 for r ≥ 3. So 3 ≤ r < t. After finitely many such steps we reach a root. So A is finite on {3,4,…}, and Lemma 5 gives

e(t) = P(r) − 1 + 2 + P(e(r)) − P(r) = ρ(e(r)) for t = λ(r), r ≥ 3. (1)

This proves the formula in (b). The pair (j, r) is unique: λ is injective, and a root r is not in λ({3,4,…}), because if r+1 = P(i), then run i ends at r+1 and K_{r+1} ≠ K_{r+2}. ∎

*Proof of (a).* Among three consecutive letters there is a 2, so **six consecutive letters sum to at least 8**:

P(x) ≤ P(x+6) − 8 for x ≥ 0. (2)

*Step.* Suppose r ≥ 3, k ≥ 1 and e(r) ≤ λ^k(r) − 6. Then for t = λ(r), by (1) and (2),

e(t) = P(e(r)) + 1 ≤ P(λ^k(r) − 6) + 1 ≤ P(λ^k(r)) − 7 = λ^k(t) − 6. (3)

So for fixed k the inequality e ≤ λ^k − 6 passes from r to λ(r), λ²(r), …. Take k = 4. Let r ≥ 4 be a root. The function λ(n) − n does not decrease, and so neither does λ⁴(n) − n. As λ⁴(4) = 11 = 4+7, we get e(r) = r+1 ≤ λ⁴(r) − 6. By (3) the inequality e(t) ≤ λ⁴(t) − 6 holds for all t = λ^j(r). There remains the chain a_j = λ^j(3) of the root 3. Its first terms, and e(a_j) = ρ^j(4), are read off from the first 48 letters of K:

| j | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| a_j | 3 | 4 | 5 | 6 | 8 | 11 | 16 | 23 | 33 | 48 | 71 |
| e(a_j) | 4 | 7 | 11 | 18 | 28 | 43 | 65 | | | | |

At j = 6, e(16) = 65 = λ⁴(16) − 6. By (3) the inequality holds for all j ≥ 6. We have proved

e(t) ≤ λ⁴(t) − 6 for all t ≥ 3 except t = 3, 4, 5, 6, 8, 11. (4)

A sum of n letters is at most 2n − ⌊n/3⌋ ≤ (5n+2)/3, so λ(n) ≤ (5/3)n. Off the six exceptions e(t) ≤ (5/3)⁴t − 6 < 7.72t − 6, and R(t) = e(t) − t + 1 < 6.72t. At the exceptions R(t) = 2, 4, 7, 13, 21, 33, which is at most 3t. So for all t ≥ 3

R(t) < 7t and e(t) < 8t. ∎ (5)

*Proof of (c).* By (4), e(t) ≤ λ⁴(t) ≤ β⁴t + C for all but six t. For the lower bound, ρ ≥ λ and e(a₂) = 11 = a₅. So for j ≥ 2, e(a_j) = ρ^{j−2}(11) ≥ λ^{j−2}(a₅) = a_{j+3} = λ³(a_j) ≥ α³a_j − C. ∎

*Proof of Corollary A1.* (a) Let another word of length n precede these 7(s+n) letters in S. Align it in a row y ∈ X, and let t be the last site in [s, s+n−1] at which y differs from K. Then t ≥ 3, and y agrees with K on at least 7(s+n) > 7t > A(t) letters after t, a contradiction.
(b) Shift z by t′−t. This is a row of X that differs from K at t. So it agrees with K on at most A(t) < 7t letters after t. ∎

*What the proof uses.* If K is replaced by another point x of X, the maps at the successive levels belong to the different rows x, Δx, Δ²x, …, and (3) fails, because it uses λ^k∘λ = λ∘λ^k. So this proof is special to a sequence that reads itself with aligned indices. Whether a linear bound holds for other points of X is not decided here.

## 4. Proof of Theorem B

*Law: t is uniform on {3,…,N}.* Fix a band (α, β, c₀). C and c denote positive constants that depend only on the band and may change from line to line; "absolute" means that they do not depend on the band either. Parts (a) and (c) and Proposition B1 do not depend on the choice of the band; for (a) take the first band of §1.1. Put G_N(m) = #{3 ≤ t ≤ N : A(t) ≥ m}. As R = A+1, Pr(R(t) > m) = G_N(m)/(N−2).

**Windows.** For x ≥ 3 and j ≥ 0 let W_j(x) = (λ^j(x), ρ^j(x+1)], a set of sites. If x = r is a root, then by Theorem A(b) W_j(r) is the window (t, e(t)] of the site t = λ^j(r), and it has A_j(r) := A(λ^j(r)) sites.

**Lemma 6.** *(i) λ^j(x+6) ≥ ρ^j(x) + 6 for x ≥ 1 and j ≥ 0. (ii) For fixed j, a site lies in at most 7 of the windows W_j(x). (iii) If x ≥ 3 and λ^j(x) ≤ N, then P^j(x+7) < 22N.*

*Proof.* (i) True for j = 0. If it holds for j, then by (2) λ^{j+1}(x+6) ≥ P(ρ^j(x)+6) − 1 ≥ P(ρ^j(x)) + 7 = ρ^{j+1}(x) + 6. (ii) If x′ ≥ x+7, then λ^j(x′) ≥ ρ^j(x+1) + 6 by (i), so W_j(x) and W_j(x′) are disjoint. (iii) λ⁶(3) = 16 = 3+13, so λ⁶(x) ≥ x+13 for x ≥ 3. By (i), P^j(x+7) ≤ ρ^j(x+7) < λ^j(x+13) ≤ λ^{j+6}(x) ≤ (5/3)⁶N < 22N. ∎

For m ≥ 1 and a root r let τ_m(r) be the least j with A_j(r) ≥ m.

**Lemma 7.** *(i) cα^j ≤ A_j(r) ≤ Cβ^j for all roots r, A_j(r) increases with j, and m ≤ A_{τ_m(r)}(r) ≤ 2m. (ii) Let Y_j = Y_j(N) = max{x ≥ 3 : λ^j(x) ≤ N}, defined when λ^j(3) ≤ N. Then Y_j ≤ 5 + (3/4)^j N, and Y_j ≤ CNα^{−j}. For N ≥ 3 the number of such j is at most C log N.*

*Proof.* (i) By Lemma 5, A_{j+1}(r) is 2 plus the sum of a block of A_j(r) letters. So A_{j+1} ≤ βA_j + c₀ + 2, A_{j+1} ≥ αA_j − c₀, and A_{j+1} ≥ A_j + 2. The last inequality brings A_j above 2c₀/(α−1) after a bounded number of steps; then the second gives growth like α^j. If τ = τ_m(r) ≥ 1, then A_{τ−1} ≤ m−1 and A_τ ≤ 2+2(m−1) = 2m. If τ = 0, then m = 1 = A₀. (ii) P(n) ≥ n+⌊n/3⌋ ≥ (4n−2)/3, so λ(n) − 5 ≥ (4/3)(n−5), which gives the first bound. Also λ(n) ≥ αn − c₀ − 1. With x* = (c₀+1)/(α−1) we get λ^j(x) − x* ≥ α^j(x−x*) ≥ α^j x/2 if x ≥ 2x*. The finitely many smaller x ≥ 3 pass 2x* after a bounded number of steps, since λ(n) > n for n ≥ 3. So λ^j(x) ≥ cα^j x for all x ≥ 3, which gives the second bound. With x = 3 it bounds the number of j. ∎

*Proof of Theorem B(a), upper bound.* By Theorem A(b) the sets {t ∈ [3,N] : t = λ^j(r), r a root}, j ≥ 0, partition [3,N]. For fixed j the windows (t, e(t)] of its sites are among the W_j(x), and lie in (0, 8N) by (5). So by Lemma 6(ii) the sum of A(t) over these t is at most 56N. At most C log N of the sets are not empty, and R ≤ 2A. So the sum of R(t) over [3,N] is at most CN log N, and N−2 ≥ N/3. ∎

*Proof of Proposition B1.* No law is used. Fix s ≥ 3. The definition of b_{j+1} makes sense for all j ≥ 0, also for j ≥ L.

*The numbers b_j.* For all j ≥ 0 and z ≥ 1,

s ≤ ρ^j(z) ⟺ z ≥ b_j. (∗)

For j = 0 this is clear. If it holds for j, then s ≤ ρ^{j+1}(z) = ρ^j(ρ(z)) ⟺ P(z)+1 ≥ b_j ⟺ z ≥ b_{j+1}, since P is increasing. Also P(z) ≥ z for all z ≥ 0. So b_{j+1} ≤ b_j − 1 if b_j ≥ 2, and b_{j+1} = 1 if b_j = 1. So L is finite, b_j ≥ 7 for j < L, and b_j ≤ 5 for j > L.

*Roots and other sites.* For j ≥ 0 let H_j be the number of x ≥ 3 with s ∈ W_j(x), that is, λ^j(x) < s ≤ ρ^j(x+1). Then 0 ≤ H_j ≤ 7 by Lemma 6(ii), H₀ = #{x ≥ 3 : x < s ≤ x+1} = [s ≥ 4], and H_j = 0 for large j, because λ^j(3) → ∞. Let V_j be the number of roots among these x.
By the proof of Theorem A(b), the x ≥ 3 that are not roots are exactly the sites x = λ(y), y ≥ 3, and y is unique. For such x we have λ^j(x) = λ^{j+1}(y) and ρ^j(x+1) = ρ^j(P(y)). So

H_j − V_j = #{y ≥ 3 : λ^{j+1}(y) < s ≤ ρ^j(P(y))}, while H_{j+1} = #{y ≥ 3 : λ^{j+1}(y) < s ≤ ρ^j(P(y+1)+1)}.

As P(y) < P(y+1)+1 and ρ^j is increasing, the first set is contained in the second. Their difference consists of the y ≥ 3 with λ^{j+1}(y) < s and ρ^j(P(y)) < s ≤ ρ^j(P(y+1)+1). Here the condition λ^{j+1}(y) < s can be left out, since λ^{j+1}(y) = λ^j(P(y)−1) ≤ ρ^j(P(y)). By (∗) the other two say P(y) < b_j ≤ P(y+1)+1. So

V_j = H_j − H_{j+1} + D_j, where D_j = #{y ≥ 3 : P(y) < b_j ≤ P(y+1)+1}. (∗∗)

*The value of D_j.* Let j < L, so b_j ≥ 7. Then P(b_{j+1}) ≥ 6, so b_{j+1} ≥ 4, as P(3) = 5. The inequality b_j ≤ P(y+1)+1 says y ≥ b_{j+1}−1. For y = b_{j+1}−1 ≥ 3 the minimality of b_{j+1} gives P(y) < b_j − 1, so this y is counted. The site y = b_{j+1} is counted if and only if P(b_{j+1}) < b_j, that is, P(b_{j+1}) = b_j − 1, that is, c_j = 1. For y > b_{j+1}, P(y) ≥ P(b_{j+1})+1 ≥ b_j, so y is not counted. Hence D_j = 1 + c_j for j < L.
If b_j ≤ 5, then D_j = 0, since P(y) ≥ P(3) = 5 for y ≥ 3. If b_j = 6, then D_j = 1: only y = 3 has P(y) < 6, since P(4) = 6, and 6 ≤ P(4)+1. For j ≥ L the value b_j = 6 is possible only at j = L. So Σ_{j≥L} D_j = [b_L = 6].

*Conclusion.* By Theorem A(b) the number of t ≥ 3 with t < s ≤ e(t) is Σ_{j≥0} V_j. By (∗∗) it is H₀ + Σ_{j≥0} D_j = [s ≥ 4] + Σ_{j<L}(1+c_j) + [b_L = 6]. For the second part, V = Σ_{a≤j<b} V_j = H_a − H_b + Σ_{a≤j<b} D_j, where |H_a − H_b| ≤ 7 and D_j ≤ 2 for all j. If b ≤ L, then D_j = 1 + c_j for all j in the sum. ∎

*Proof of Corollary B2.* For fixed t the number of s ≤ N with t < s ≤ e(t) is min(e(t), N) − t = min(R(t)−1, N−t). So the sum in the corollary is Σ_{s=3}^{N} #{t ≥ 3 : t < s ≤ e(t)}. By Proposition B1 each term lies between L(s) and 2L(s)+2. It remains to show

log s/log β − C ≤ L(s) ≤ log s/log α + C,

because N log N − N − 1 ≤ Σ_{s=3}^{N} log s ≤ N log N. *Lower bound.* By the band, b_j − 1 ≤ P(b_{j+1}) ≤ βb_{j+1} + c₀. So s ≤ β^j(b_j + C) for all j, and j = L gives s ≤ Cβ^L. *Upper bound.* Let j < L. By minimality b_j − 1 > P(b_{j+1}−1) ≥ α(b_{j+1}−1) − c₀, so b_{j+1} ≤ b_j/α + C. So b_j ≤ sα^{−j} + C for j ≤ L. If L > log s/log α, then at the first j ≥ log s/log α we have b_j ≤ C+1, and since b_j decreases by at least 1 at each step, L ≤ j + C + 1.

*The numbers after the corollary.* 1/log 1.5697 = 2.217…, 2/log 1.4303 = 5.588…, 1/log 1.50008 = 2.4659…, 2/log 1.49992 = 4.9332…. The mean of R(t) is at least the sum divided by N. ∎

**Reduction to stopped windows.** Let q_N(m) = #{roots r : λ^{τ_m(r)}(r) ≤ N}. Since A_j(r) increases with j, the site t = λ^j(r) has A(t) ≥ m if and only if j ≥ τ_m(r). Writing j = τ_m(r)+k,

G_N(m) = Σ_k q_{Y_k(N)}(m), (6)

where the sum is over all k ≥ 0 with λ^k(3) ≤ N. Also q_n(m) = 0 if n < m/7, because a site t = λ^{τ}(r) ≤ n that is counted has m ≤ A(t) < 7t. And q_n(m) ≤ G_n(m), because r ↦ λ^{τ_m(r)}(r) is injective by Theorem A(b).

**Lemma 8.** *If B ≥ 1 and q_n(m) ≤ Bn/m for a given m and all n ≥ 3, then G_N(m) ≤ 70BN/m for all N ≥ 3.*

*Proof.* If m < 70, then G_N(m) ≤ N ≤ 70N/m. If m ≥ 70, only k with Y_k ≥ m/7 ≥ 10 matter in (6). For them 5 ≤ Y_k/2, so Y_k ≤ 2(3/4)^k N by Lemma 7(ii), and Σ_k BY_k/m ≤ 8BN/m. ∎

For a site s let

ω_m(s) = #{roots r : s ∈ W_{τ_m(r)}(r)}.

By Lemma 7(i) each stopped window W_{τ_m(r)}(r) has between m and 2m sites. Those counted in q_N(m) lie in (0, 8N). So

m·q_N(m) ≤ Σ_{s<8N} ω_m(s). (7)

*Pointwise bound.* By Lemma 7(i), m ≤ Cβ^τ and 2m ≥ cα^τ for τ = τ_m(r), so log m/log β − C ≤ τ_m(r) ≤ log m/log α + C for all roots r. So there are integers 0 ≤ a < b, depending only on m and the band, with b − a ≤ κ log m + C and a ≤ τ_m(r) < b for all roots r. Let s ≥ 3. Each root r counted in ω_m(s) gives a pair (r, j), j = τ_m(r), with a ≤ j < b and λ^j(r) < s ≤ ρ^j(r+1). By Proposition B1 there are at most 2(b−a) + 7 such pairs. For s < 3, ω_m(s) = 0. So

ω_m(s) ≤ 2κ log m + C. (8)

*Proof of Theorem B(b).* By (7) and (8), q_n(m) ≤ 8(2κ log m + C)n/m = (16κ log m + 8C)n/m for all n ≥ 3, where we may take C ≥ 1. By Lemma 8, G_N(m) ≤ 70(16κ log m + 8C)N/m, and N/(N−2) ≤ 3. As 3·70·16 = 3360, this is (b) with 1680C in place of C. The number 3360 does not depend on the band. For every ε > 0 a band with 3360κ < ε, if there is one, gives Pr(R(t) > m) ≤ (ε log m + C_ε)/m. This proves the statement after Theorem B. ∎

*Proof of Theorem B(c).* The idea is to charge every site s ≤ N to a site t < s with R(t) > m, at a level that depends on s, in such a way that no t is charged more than 4(m+2) times over all levels together.

**Lemma 11 (gaps between windows).** *Let r ≥ 3 be a root. There is a next root r′ > r, r′ ≤ r+4, and λ^j(r′) ≤ ρ^j(r+1) + 3 for all j ≥ 0.*

*Proof.* A site r ≥ 3 is a root if and only if a run of length 2 starts at r+1. As 111 does not occur in K, at most two runs of length 1 lie between this run and the next run of length 2. So the latter starts at most at r+3+2, and r′ ≤ r+4. For j = 0 the claim is r′ ≤ r+4. Let it hold for j, and put x = λ^j(r′), y = ρ^j(r+1), so x − y ≤ 3. Then P(x) − P(y) ≤ 5: this is clear if x ≤ y, and otherwise at most three letters are added, not all of them 2. So λ(x) − ρ(y) = P(x) − P(y) − 2 ≤ 3. ∎

*Blocks.* Site 3 is a root, and the next root is 7. For consecutive roots r < r′ and j ≥ 0 let B_{j,r} = (λ^j(r), λ^j(r′)], the *block* of level j at r. For fixed j the blocks partition the sites s > λ^j(3), because λ is strictly increasing on {3,4,…}. Suppose that B_{j,r} has at least m+3 sites, and put t = λ^j(r). By Theorem A(b) and Lemma 11,

e(t) = ρ^j(r+1) ≥ λ^j(r′) − 3 ≥ λ^j(r) + m = t + m.

So R(t) = e(t) − t + 1 > m.

*The level of a site.* Let 3 ≤ s ≤ N. Let j = j(s) be the least j ≥ 0 such that s ≤ λ^j(3), or s lies in a block of level j with at least m+3 sites. It exists, since λ^j(3) → ∞. By minimality, if j ≥ 1, then s > λ^{j−1}(3), and s lies in a block of level j−1 with at most m+2 sites.

*First case: s > λ^j(3).* Then s lies in a block B_{j,r} with at least m+3 sites. Charge s to t = λ^j(r). Then 3 ≤ t < s ≤ N and R(t) > m. By Theorem A(b), t determines j and r. So it is enough to bound the number of sites of one block B_{j,r} that are charged to its t.
- If j = 0, the block has at most 4 sites, by Lemma 11.
- If j ≥ 1, the sites charged to t lie in blocks of level j−1 with at most m+2 sites each. We count the blocks of level j−1 that meet B_{j,r} = (λ^{j−1}(λ(r)), λ^{j−1}(λ(r′))]. One of them contains the first site of B_{j,r}. Each other one is a block B_{j−1,q} whose root q satisfies λ(r) < q < λ(r′). Such a root is q = P(y−1), where run y is the run of length 2 that starts at q+1; so K_y = 2. From P(r)−1 < P(y−1) we get P(y−1) ≥ P(r), so y ≥ r+1. From P(y−1) < P(r′)−1 we get y−1 < r′, so y ≤ r′. So the number of these q is at most the number of letters 2 among K_{r+1}, …, K_{r′}. These letters form a run of length 2 followed by at most two runs of length 1. So at most three of them are 2s: either both letters of the first run and the second single letter, or only the first single letter. Hence B_{j,r} meets at most four blocks of level j−1, and at most 4(m+2) sites are charged to t.

So at most 4(m+2)·G_N(m) sites belong to the first case.

*Second case: s ≤ λ^j(3).* If j = 0, then s = 3. If j ≥ 1, put x = λ^{j−1}(3); then x < s ≤ λ(x). As λ(3) = 4 ≤ 7, s lies in the first block (x, λ^{j−1}(7)] of level j−1, which has at most m+2 sites. As λ³(3) = 6 < 7, λ³(x) = λ^{j−1}(6) < λ^{j−1}(7), so λ³(x) − x ≤ m+2. By the inequality λ(n) − 5 ≥ (4/3)(n−5) from the proof of Lemma 7, λ³(x) − 5 ≥ (64/27)(x−5). So (37/27)(x−5) ≤ m+2. As P(n) ≤ (5n+2)/3, λ(x) ≤ (5x−1)/3. Together

s ≤ (5x−1)/3 ≤ (5/3)(5 + (27/37)(m+2)) − 1/3 = 8 + (45/37)(m+2) < 1.22m + 10.5.

This bound does not depend on j, and it holds for s = 3 too. So at most 1.22m + 8.5 sites s ≥ 3 belong to the second case, for all levels together.

*The bound.* Adding the two cases, N − 2 ≤ 4(m+2)·G_N(m) + 1.22m + 8.5. As Pr(R(t) > m) = G_N(m)/(N−2), this is the first claim of (c).

*The constant 1/7.* Let N ≥ 60m. If m = 1, R(t) ≥ 2 for all t ≥ 3, and the probability is 1. Let m = 2 or 3. If t is not a root, then t = λ(r) with r ≥ 3, and by Lemma 5(ii) A(t) ≥ 2 + K_{r+1} ≥ 3, so R(t) ≥ 4 > m. Two roots are never adjacent, since K has no triple. So at most (N−1)/2 of the N−2 sites are roots, and Pr(R(t) > m) ≥ 1/2 − 1/(2(N−2)) > 1/14 ≥ 1/(7m). Let m ≥ 4. Then (1.22m+8.5)/(N−2) ≤ (1.22m+8.5)/(60m−2) ≤ 13.38/238 < 0.06, since the middle term decreases in m. And 4(m+2) ≤ 6m. So Pr(R(t) > m) ≥ 0.94/(6m) > 1/(7m).

*The constant 1/4.* If m ≥ M and N ≥ Mm, then m/(m+2) ≥ 1 − 2/M, and (1.22m+8.5)/(N−2) tends to 0 as M → ∞, uniformly in these m and N. ∎

*Proof of Theorem B(a), lower bound.* As R(t) ≥ 2, the mean is at least 2, which is enough for N < 3600. If N ≥ 3600, then by (c) the mean is at least Σ_{1≤m≤N/60} Pr(R(t) > m) ≥ (1/7) log(N/60) ≥ (1/14) log N. ∎

*Numbers.* In `check.sh`, for N = 2000, 20,000 and 200,000, the mean of R(t) divided by log N is 3.98, 3.81 and 3.95 (rounded), and m·Pr(R(t) > m) is at most 4.3 at m = 1, 4, 16, …; over all real m ≥ 1 its supremum is between 4.4 and 4.7 for these N. Between these values of N the first quotient varies more: for 2000 ≤ N ≤ 200,000 it lies between 3.7 and 4.21. For 50 ≤ m ≤ N/60 the least value of m·Pr(R(t) > m) is 3.56 (rounded) at N = 200,000, far above the constant 1/4 that is proved. The average of c_j over the pairs (s, j) with 3 ≤ s ≤ 200,000 and j < L(s) is 0.67 (rounded), and not 1/2. These are values for finite ranges. They prove nothing about larger N, and nothing about a bound C/m.

## 5. What is missing for the bound C/m

The results that are new in version 3 do not settle this question. Theorem B(c) is the opposite inequality. Proposition B1 counts the windows over a site without regard to their lengths, while (Ω) below asks for a bound, on average over s, for the number of stopped windows over s, whose lengths are between m and 2m. The term κ log m in Theorem B(b) is still there; only its coefficient is smaller.

*Cells.* For j ≥ 0 and y ≥ 1 the *cell* of level j with index y is the set (P^j(y−1), P^j(y)], and φ_j(y) = P^j(y) − P^j(y−1) is the number of its sites. These are the sites that descend from site y in j steps, where the children of site y are the sites of run y. For fixed j the cells partition the sites. By the definition, φ₀ = 1, and φ_{j+1}(y) is the sum of a block of φ_j(y) letters.

**Theorem F.** *Law: t uniform on {3,…,N}. The bound*

*Pr(R(t) > m) ≤ C/m for all N ≥ 3 and m ≥ 1, with one constant C, (9)*

*is equivalent to*

*(Ω) there is C such that Σ_{s=1}^{N} ω_m(s) ≤ CN for all N ≥ 1 and m ≥ 1.*

*It follows from*

*(Φ) for some δ > 0 and C, for all j ≥ 0 and Y ≥ 3: (1/Y) Σ_{y≤Y} φ_j(y)^{1+δ} ≤ C(P^j(Y)/Y)^{1+δ}.*

*(Φ) holds if the lengths φ_j(y) of the descendants of single letters K_y = 2 have bounded ratio at equal depth j, uniformly in j. This is the case if Σ_i δ\*(2^i) < ∞, where δ\*(n) is the largest value of |mean − 3/2| over blocks of K of length at least n.*

All these conditions are open. *Change of law.* In (Ω) the site s is uniform on a prefix. At level j this gives the ancestor y of s the weight φ_j(y), not the uniform weight. We do not know how to control this change of weights at many levels together.

*Proof of the equivalence.* Let (9) hold. The stopped windows that meet [1,N] have their left end λ^{τ}(r) < N, and at most 2m sites each. So Σ_{s≤N} ω_m(s) ≤ 2m·q_N(m) ≤ 2m·G_N(m) ≤ 2CN for N ≥ 3, and for N < 3 the sum is 0. Conversely (Ω) and (7) give q_n(m) ≤ 8Cn/m for all n ≥ 3, and Lemma 8 gives (9).

*(Φ) implies (9).* We may assume m < 7N, since otherwise G_N(m) = 0 by (5). By Theorem A(b), G_N(m) ≤ Σ_j #{3 ≤ x ≤ Y_j : |W_j(x)| ≥ m}. By Lemma 6(i), W_j(x) ⊂ (P^j(x−6), P^j(x+7)] if x ≥ 7, and W_j(x) ⊂ (0, P^j(x+7)] if x ≤ 6. So W_j(x) is covered by at most 13 cells of level j, with indices y such that |y−x| ≤ 7. If |W_j(x)| ≥ m, one of them has φ_j(y) ≥ m/13. Each y serves at most 15 values of x. Put Y = Y_j+7. By Lemma 6(iii), P^j(Y) < 22N. Markov's inequality and (Φ) give

#{3 ≤ x ≤ Y_j : |W_j(x)| ≥ m} ≤ 15(13/m)^{1+δ}·C·Y·(22N/Y)^{1+δ} ≤ C′(N/m)^{1+δ} Y_j^{−δ}.

Use this when Y_j ≥ N/m, and the trivial bound Y_j otherwise. As λ(x) ≥ x+1 for x ≥ 3 and λ(x)−5 ≥ (4/3)(x−5), we have Y_{j+1} ≤ Y_j − 1 while Y_{j+1} is defined, and Y_{j+1}−5 ≤ (3/4)(Y_j−5). So while Y_j ≥ 10 the Y_j shrink by a factor of at most 7/8, and at most 7 levels have Y_j < 10. So Σ_{Y_j≥N/m} Y_j^{−δ} ≤ C(N/m)^{−δ} and Σ_{Y_j<N/m} Y_j ≤ C(N/m+1) ≤ C″N/m. Altogether G_N(m) ≤ CN/m.

*Bounded ratio implies (Φ).* Let ℓ₊(j) and ℓ₋(j) be the largest and the least φ_j(y) over the y with K_y = 2, and let ℓ₊(j) ≤ Bℓ₋(j) for all j. If K_y = 1, the descendant of y stays a single site until it is a 2, so φ_j(y) ≤ max_{i≤j} ℓ₊(i) = ℓ₊(j). For Y ≥ 3 at least Y/5 of the sites 1, …, Y carry a 2, so P^j(Y)/Y ≥ ℓ₋(j)/5 ≥ φ_j(y)/(5B) for all y. (Φ) follows for every δ.

*Summable deviations imply bounded ratio.* φ_{j+1}(y)/φ_j(y) is the mean of a block of φ_j(y) letters. So it is (3/2)(1+ε_j) with |ε_j| ≤ (2/3)δ\*(φ_j(y)) and 1+ε_j ≥ 2/3. Let K_y = 2. Then φ₁(y) = 2 and φ₃(y) ≥ 3, for if the children are 11, the grandchildren are 12 or 21. A block of n ≥ 3 letters sums to at least n+1. So φ_j(y) passes any fixed bound after boundedly many levels, and then φ_{j+1} ≥ αφ_j − c₀ gives φ_j(y) ≥ cα^j, uniformly in y. As δ\* does not increase, Σ_j δ\*(cα^j) < ∞. So φ_j(y) lies between fixed multiples of (3/2)^j. ∎

## 6. Proofs of Theorems C and D

No probability is used in this section.

### 6.1 Theorem C and Corollary C1

*Proof of (a).* Let m ≥ 7(a(n)+n). Note m ≥ 3. If u ∈ L(K)_n occurs at some site ≥ 3, let s ≤ a(n) be the first such site. By Corollary A1(a) the m letters after K_s…K_{s+n−1} = u are a forcing continuation v of u. So v belongs to F_m(u) and to no other set F_m(u′). There remain the words that occur only at sites 1 and 2; call them *confined*. A confined word has just one occurrence, because K₁…K_n and K₂…K_{n+1} begin with different letters. So there are at most two confined words, and for each of them F_m has one element. If both exist, the two elements differ: if already their first three letters agreed, we would have K_{n+1}K_{n+2}K_{n+3} = K_{n+2}K_{n+3}K_{n+4}, four equal letters in a row. ∎

*Proof of (b).* *One direction.* Suppose u ∈ L(K)_n has no forcing continuation in L(K). By (a) u is confined; let s ∈ {1,2} be its site. Both letters occur in K after site 2, so n ≥ 2 and s+n ≥ 3. For each m the m letters after u have a predecessor u′ ≠ u of length n in L(K), at a site i_m, say. Here i_m ≠ s. If some value i occurred for infinitely many m, the suffixes of K from i+n and from s+n would be equal, and K would be eventually periodic, which it is not (Lemma 1(d)). So i_m → ∞, and the suffix K_{s+n}K_{s+n+1}… is recurrent.
*Going back one letter.* If the suffix from site i ≥ 4 is recurrent, so is the suffix from i−1. Indeed R(i−1) < ∞ by Theorem A, so every occurrence of a prefix of K_iK_{i+1}… of length at least R(i−1), other than at site 1, is preceded by the letter K_{i−1}. (10)
So K₃K₄K₅… is recurrent. K is not recurrent, since u occurs only once.

*The other direction.* Let K₃K₄K₅… be recurrent and K not. Some prefix of K has only finitely many occurrences. As K is not eventually periodic, a longer prefix occurs only at site 1. So there is n₀ such that for n ≥ n₀ the word K₁…K_n occurs only at site 1. The word K₂…K_{n+1} begins with 22. At any later occurrence it would be preceded by 1, which would give a later occurrence of K₁…K_{n+1}. So it occurs only at site 2. Let n ≥ n₀. For each m the word K₃…K_{n+m+1} occurs at arbitrarily late sites. There the m letters K_{n+1}…K_{n+m} and the m letters K_{n+2}…K_{n+m+1} are preceded by n-words that occur at late sites, and so are neither K₁…K_n nor K₂…K_{n+1}. So these two words have no forcing continuation. All others have one, by (a). ∎

*Proof of Corollary C1.* Let the suffix from site i be recurrent. If i ≤ 2, the suffix from 3 is a suffix of a recurrent sequence, so it is recurrent. If i ≥ 4, use (10) repeatedly. ∎

### 6.2 The exceptional case

Write H = K₃K₄K₅… = 2112122…. For a finite word w let [w] be the two-sided row that has w in the middle, H to its right, and the reversal of H to its left.

**Proposition C2.** *(a) The rows [212], [11221], [12211] lie in X. Reversal and Δ both fix [212] and exchange the other two. These are the only rows of X with right half H. (b) Let H be recurrent and K not. Let Y_K be the set of two-sided sequences all of whose factors occur in K. Then Y_K contains [11221] and [12211] and not [212], and the set of factors of points of Y_K is closed under reversal.*

*Proof.* (a) Reading K from site 3 we see the second 2 of run 2, then the runs 3, 4, …, with colours 1, 2, … and lengths H. So

H = 2·E₁(H). (11)

Expand the row [w] so that the first run of w gets colour 2. For w = 212, 11221, 12211 the number of letters of w is odd, so the last run of w has colour 2 too, and the adjacent runs outside have colour 1. The words w become 22122 = 2·212·2, 2122112 = 2·12211·2 and 2112212 = 2·11221·2. By (11) the last 2 together with the expansion of the right flank is H, and likewise on the left. So [212] is an expansion of itself, [12211] of [11221], and [11221] of [12211]. Hence all their derivatives are over {1,2}. The statement on reversal is clear. If there were a fourth row of X with right half H, there would be, for some n, four words of length n that precede every prefix of H in S. This contradicts Theorem 1.

(b) Prefixes of H occur in K at arbitrarily late sites. By compactness some row in Y_K has right half H; by (a) it is one of the three. The row [212] is z. If z ∈ Y_K, then every prefix of K occurs in K after arbitrarily long words, so K is recurrent. So [11221] or [12211] is in Y_K. Now ΔY_K ⊂ Y_K: if x ∈ Y_K, a factor of Δx is read from complete runs of x. These runs, with one more letter on each side, form a factor of x, which occurs in K. So the factor of Δx occurs in K, as the run-length sequence of K. So both rows are in Y_K. A factor of a point of Y_K occurs in K at arbitrarily late sites, since it occurs in K with arbitrarily long words before it. So it occurs in H, and its reversal occurs in the left flank of [11221] ∈ Y_K. ∎

*Remark.* It follows that *if some suffix of K is recurrent, then the set of words that occur infinitely often in K is closed under reversal*. By Corollary C1, H is recurrent. Suppose first that K is not recurrent. By compactness a word that occurs infinitely often in K is a factor of a point of Y_K, and the converse was shown in the proof of (b). So (b) gives the claim. If K is recurrent, every factor of K occurs infinitely often, and L(K) is closed under reversal by [DC, Theorem 3]. This also follows from (a): prefixes of K occur at arbitrarily late sites, so some row of Y_K has right half K. It has right half H preceded by 12, so it is [212] = z, and the left half of z is the reversal of K.

### 6.3 Theorem D

Write H_m for the prefix of length m of H, and w̄ for w with the letters 1 and 2 exchanged. We say that H_m *follows* site s if K_{s+1}…K_{s+m} = H_m. Note λ(2) = 2, and s < λ(s) for s ≥ 3. Put ν₀ = 0 and ν_{j+1} = 1 + (letter sum of H_{ν_j}); so ν = 0, 1, 3, 5, 8, 13, …. Since P(2+m) = 3 + (letter sum of H_m),

ν_j = P^j(2) − 2. (12)

Let ℓ(s) be the number of leading even terms of s, λ(s), λ²(s), …, with ℓ(s) = ∞ if all are even.

**Lemma 9 (forward).** *Let s ≥ 2 and let H_m follow s, m ≥ 0. Put m′ = 1 + (letter sum of H_m). If s is even, H_{m′} follows λ(s). If s is odd, the m′ letters after λ(s) are the word H̄_{m′}.*

*Proof.* Site λ(s)+1 = P(s) is the last site of run s, whose letter is 2 if s is even and 1 if s is odd. Then come the runs s+1, …, s+m, with lengths H_m and alternating colours, starting with 1 if s is even and with 2 if s is odd. Compare with (11). ∎

So if ℓ(s) ≥ j, then H_{ν_j} follows λ^j(s): start with m = 0 and apply Lemma 9 to s, …, λ^{j−1}(s).

**Lemma 10 (backward).** *Let t ≥ 3 and n ≥ 2, and let the n letters after t be H_n or H̄_n. Then t = λ(s) for some s with 3 ≤ s < t, where s is even in the first case and odd in the second. For every m with (letter sum of H_m) ≤ n−2, H_m follows s.*

*Proof.* H begins with 21, so K_{t+1} ≠ K_{t+2} and a run ends at t+1. So t+1 = P(s). As P(s) ≥ 4 and P(2) = 3, s ≥ 3, and so s < λ(s) = t. The letter K_{t+1} is 2 if and only if s is even. By (11) the letters after t+1 form runs of lengths H₁, H₂, …, the letters of H. Those of total length at most n−2 are followed by a further letter among the n given ones, so they are complete runs of K, namely the runs s+1, …, s+m. ∎

So if H_n follows t ≥ 3 and n is large enough, we can go back any prescribed number r of times: t = λ(s₁), s₁ = λ(s₂), …, s_{r−1} = λ(s_r), with all s_i ≥ 3 even. In particular ℓ(s_r) ≥ r.

**Step 1.** *H is recurrent if and only if for every r some s ≥ 3 has ℓ(s) ≥ r.* If H is recurrent and r is given, H_n follows some t ≥ 3 for each n; go back r times. Conversely, given n and N, take r ≥ N with ν_r ≥ n, and s ≥ 3 with ℓ(s) ≥ r. Then H_n follows λ^r(s) ≥ r+3 > N.

**Step 2.** *If for infinitely many r some s ≥ 3 has ℓ(s) = r, then L(K) = S.* By Step 1, H is recurrent. If ℓ(s) = r, then λ^r(s) is odd and is followed by H_{ν_r}. By Lemma 9, H̄_{ν_{r+1}} follows λ^{r+1}(s) ≥ 3. So H̄_n is a factor of H for every n, and the set L(H) of factors of H is closed under exchange of the letters. We show S ⊂ L(H) by induction on the length; this is Dekking's argument, applied to H. Let w ∈ S. If Dw is empty, w is empty or one of 1, 2, 12, 21, all in L(H). Otherwise Dw is smooth and shorter than w. By induction it is in L(H), and as H is recurrent it occurs in K beyond site 10. The runs of K indexed by this occurrence spell the runs of w that D keeps, or the same with the letters exchanged. The neighbouring runs have length at least 1, so they supply the deleted end letters. So w or w̄ is in L(H), and hence both are.

**Step 3.** *For s ≥ 3: ℓ(s) = ∞ if and only if the cuts s and 2 have the same column.* Let ℓ(s) = ∞. Then P^j(s) = λ^j(s) + ν_j for all j. This holds for j = 0, and since H_{ν_j} follows λ^j(s),

P(λ^j(s)+ν_j) = P(λ^j(s)) + (letter sum of H_{ν_j}) = λ^{j+1}(s) + 1 + (ν_{j+1} − 1).

So P^j(s) ≡ ν_j ≡ P^j(2) (mod 2) by (12). Conversely let s have the column of 2, and put s_j = P^j(s) − ν_j = P^j(s) − P^j(2) + 2, which is even. We show by induction that s_j = λ^j(s) and that H_{ν_j} follows s_j. For j = 0 this is clear. If it holds for j, then P^{j+1}(s) = P(s_j+ν_j) = P(s_j) + ν_{j+1} − 1. So s_{j+1} = P(s_j) − 1 = λ(s_j), and H_{ν_{j+1}} follows it by Lemma 9. So all λ^j(s) are even.

*Proof of Theorem D.* If some cut M ≥ 3 has the column of cut 2, then ℓ(M) = ∞ by Step 3, and H is recurrent by Step 1. If L(K) = S, let w be a prefix of K. By Lemma 1(c) and the reversal symmetry of S there are smooth words xw with x arbitrarily long. They occur in K, so w occurs at arbitrarily late sites. So K is recurrent, and so is H. Conversely let H be recurrent and L(K) ≠ S. By Step 2 there is r₀ such that no s ≥ 3 has r₀ ≤ ℓ(s) < ∞. By Step 1 some s ≥ 3 has ℓ(s) ≥ r₀. So ℓ(s) = ∞, and s has the column of cut 2 by Step 3. ∎

*The statement after Theorem D.* Suppose no cut M ≥ 3 has the column of cut 2. If H is recurrent, then L(K) = S by Theorem D; if L(K) = S, then K is recurrent, as just shown; and if K is recurrent, so is H.

*Proof of Proposition D1.* Put n_i = λ^i(M). By Step 3, ℓ(M) = ∞, so all n_i are even, and H_{ν_i} follows n_i. As M is even, M ≥ 4. Let W_i be the reversal of K₁…K_{n_i}. As n_i is even, run n_i has the letter 2. So the reversal of K₁…K_{P(n_i)} is E₂(W_i). Since n_{i+1} = P(n_i) − 1, we get

W_{i+1} = F(W_i), where F(w) is E₂(w) without its first letter. (12a)

*Centres.* For every word U

F(212U) = 212·2E₁(U), F(12211U) = 11221·2E₁(U), F(11221U) = 12211·2E₁(U).

*Start.* Neither 111 nor 222 occurs, and W_i has at least four letters. A word 21… goes under F to 212…, and 22… goes to 21…. A word 122… goes to 11221…, a word 11… goes to 122…, and 121… goes to 112…. So there is b ≤ 3 such that W_b begins with a word Z₀ ∈ {212, 12211, 11221}. Moreover Z₀ = 212 if and only if W₀ begins with 2, that is, K_M = 2.

*Reversals.* Put U₀ = ∅ and U_{j+1} = 2E₁(U_j). By (11), and since ν_{j+1} = 1 + (letter sum of H_{ν_j}), U_j = H_{ν_j}. By induction W_{b+j} begins with Z_jH_{ν_j}. Here either Z_j = 212 for all j, or Z_j is alternately 12211 and 11221. So K reads, at the cut n_{b+j}, which is marked by a bar,

(reversal of H_{ν_j}) · (reversal of Z_j) | H_{ν_j}.

*Distance.* Choose d with n_b ≤ P^d(2). As λ(n) ≤ P(n) and P(n) ≤ 2n, we have n_{b+j} ≤ P^{d+j}(2) ≤ 2^d P^j(2). Given l ≥ 1, let j be least with P^j(2) ≥ l+2. By (12), ν_j ≥ l. As P^{j−1}(2) ≤ l+1, P^j(2) ≤ 2(l+1). This gives (a) and (b) with C = 2^{d+1}. If K_M = 2, the two letters before the cut n_{b+j} are 12. As K = 12H, the prefix of K of length l+2 follows the cut n_{b+j} − 2. This cut is at most C(l+1), and it tends to infinity with j. This gives (c). ∎

*Proof of Corollary D2.* This is Theorem D together with Proposition D1. ∎

*Remark.* The three centres are those of Proposition C2. In case (c) the cut M−1 has the column 1^∞, and the letter after it is 2. This is condition 1 of Proposition 3.1 in our note [prefix-returns](../../returns/prefix-returns/NOTE.md). The letter K_{M−1} is not determined by this argument. For cuts that agree with cut 2 only on finitely many digits it can be a 2: the columns of the cuts 82,452 and 367,362 agree with that of cut 2 on exactly 16 and 22 digits, and both cuts come after the letters 22 (`code/cut2_heights.cpp`).

*Proof of Theorem D3.* As K is recurrent, H is recurrent by Corollary C1. As L(K) ≠ S, some cut M ≥ 3 has the column of cut 2 by Theorem D. From here on only this cut is used. Let C be the constant of Proposition D1. We may take it to be an integer; put A = 2C. For a word w and a number f let

err_w(N) = max_{0≤n≤N} |#_w(n) − fn|.

*Reversal.* Let w have k letters and let w^R be its reversal. We show, with the same f for both words,

err_{w^R}(N) ≤ 2·err_w(AN) + k + 2 for all N ≥ 1. (12b)

Let 1 ≤ l ≤ N. By Proposition D1(a) the reversal of H_l stands at the sites m+1, …, m+l of K for some m ≥ 0 with m+l ≤ C(l+1) ≤ AN. The word w^R occurs in H_l as often as w occurs inside these l sites. For l ≥ k this number is #_w(m+l) − #_w(m+k−1), since the other occurrences of w in K₁…K_{m+l} start at a site ≤ m. It differs from #_w(m+l) − #_w(m) by at most k−1, so it differs from fl by at most 2·err_w(AN) + k − 1. For l < k the number is 0, and #_w(m+l) − #_w(m) lies between 0 and l, so the same bound holds. Finally, H_l is K₁…K_{l+2} without its first two letters. So the number of w^R in H_l is at least #_{w^R}(l+2) − 2 and at most #_{w^R}(l+2), and #_{w^R}(l) lies between the same two bounds. This proves (12b).

If w has the natural frequency f, then err_w(N) = o(N), and (12b) gives (a). The frequency is needed along all n here, because both ends of the reversed copy enter.

*The two words together.* For every r ≥ 1

#_1122(P²(r)) + #_2211(P²(r)) = P²(r) − P(r) − ⌊r/2⌋. (12c)

Indeed neither 111 nor 222 occurs in K, so an occurrence of 1122 or 2211 consists of two complete runs of length 2 next to each other. The first P(r) runs of K fill the sites 1, …, P²(r). So the left side is the number of occurrences of 22 in K₁…K_{P(r)}, and this is the number of 2s minus the number of runs of 2s in this prefix. The number of 2s is P(P(r)) − P(r). The prefix consists of the first r runs, and ⌊r/2⌋ of them are runs of 2s.

*The density.* Let 1122 or 2211 have the natural frequency d. By (a) both words have it. Let err(N) be the larger of err_1122(N) and err_2211(N), with f = d. Then err(N) = o(N). By (12c) the sum of the two counts is at most P²(r) − P(r) ≤ P²(r)/2. So 2d ≤ 1/2, and 1 − 2d ≥ 1/2. The polynomial (1 − 2d)X² − X − 1/2 has two real roots with a negative product. Let x be the positive one. As X²/2 − X − 1/2 ≤ 0 at X = x, x ≤ 1 + √2. Moreover x ≥ 1, since the polynomial is negative at 1. Put δ(n) = P(n) − xn. By (12c)

(1 − 2d)P²(r) = P(r) + r/2 + ρ with |ρ| ≤ 2·err(P²(r)) + 1/2.

Subtract (1 − 2d)xP(r) on both sides. As (1 − 2d)x = 1 + 1/(2x),

(1 − 2d)·δ(P(r)) = −P(r)/(2x) + r/2 + ρ = −δ(r)/(2x) + ρ.

As 2x(1 − 2d) = 2 + 1/x, this is

δ(P(r)) = −(x/(2x+1))·δ(r) + ρ/(1 − 2d). (12d)

The factor x/(2x+1) is less than 1/2. Let N ≥ 1 and 1 ≤ n ≤ N, and let r be the largest number with P(r) ≤ n. Then n − P(r) ≤ 1, so |δ(n) − δ(P(r))| ≤ 2. Also r ≤ N, and P²(r) ≤ 2P(r) ≤ 2N. So for Q(N) = max_{n≤N} |δ(n)| we get from (12d)

Q(N) ≤ Q(N)/2 + 4·err(2N) + 3, that is, Q(N) ≤ 8·err(2N) + 6.

So P(n)/n → x. The number of 2s in K₁…K_n is P(n) − n, so the density of 2 exists and is x − 1.

*The value 1/18.* From (1 − 2d)x² = x + 1/2 we get d = 1/2 − 1/(2x) − 1/(4x²). This increases with x, so d and x determine each other. For x = 3/2 it is 1/2 − 1/3 − 1/9 = 1/18. ∎

*Remarks.* 1. The proof gives a rate: by (12b), max_{n≤N} |P(n) − xn| is at most a constant times 1 + err_1122(2AN).

2. The sum of the two counts needs no hypothesis. If 1122 and 2211 together have the frequency κ in K, then |κ − 1/9| < 1.852·10⁻⁵ [PL, Corollary J1(b)] (computer-assisted). So under the hypothesis of Theorem D3 a natural frequency d of 1122 satisfies |d − 1/18| < 10⁻⁵. This does not decide whether d = 1/18.

3. Without any hypothesis on K, if the density of 2 is 1/2, then 1122 and 2211 together have the frequency 1/9 [PL, Corollary J1]; the converse holds too, since after (12c) the proof above uses only the sum of the two counts, and it works with 1/9 in place of 2d.

*Proof of the remark on cut 1.* Let K be recurrent. *First, long runs of ones.* If a cut s ≥ 2 is followed by K₂K₃ = 22, then K_s = 1, since 222 does not occur. So s = P(i) for an odd i ≥ 2, and the runs after s have the lengths K_{i+1}, K_{i+2}, …. If a long prefix of K₂K₃… follows s, then so does a prefix of K₂K₃… of nearly half that length or more after i, because K₂K₃… = E₂(K₂K₃…). By recurrence, long prefixes of K follow cuts s−1 ≥ 1. Going back step by step, we find for every r a cut n ≥ 2 whose column begins with 1^r.

*Second, runs that end.* Suppose that for unboundedly many r some cut n ≥ 2 has a column that begins with 1^r0. Put t_j = P^j(n); then t₀, …, t_{r−1} are odd and t_r is even. Run t₀ has the letter 1, so the letter 2 = K₂ follows t₁. If t_j is odd and K₂…K_m follows t_j, then K₂…K_{P(m)} follows t_{j+1}. So a prefix of K₂K₃… whose length tends to infinity with r follows t_r. As t_r is even, the letter before the cut t_{r+1} is 2, and the word after this cut is E₁ of the prefix, that is, a prefix of K₂K₃… with the letters exchanged. Together with the 2 before it, this is a prefix of K with the letters exchanged. So L(K) is closed under exchange. As K is recurrent, the induction in Step 2 gives L(K) = S.

*Conclusion.* If L(K) ≠ S, there is r₀ such that every column of a cut n ≥ 2 that begins with 1^{r₀} is 1^∞. By the first part such a cut n exists. The cuts P^j(n) have the same column, and P(n) > n for n ≥ 2.

*The bound.* Let n ≥ 2 have the column 1^∞. Then n is odd, K_{P(n)} = 1, and P(n) has the column 1^∞. So the cut P(n)−1 ≥ 1 has the column 0^∞. By the scan in [prefix-returns](../../returns/prefix-returns/NOTE.md), §4.3, which was done by two programs, P(n)−1 ≥ 99,012,092,370. The cut n₀ = 66,008,055,103 has P(n₀) = 99,012,092,371 (`orbit.cpp` in that note). So n ≥ n₀. The column of n₀ begins with at least 41 ones, and we do not know whether it is 1^∞. ∎

*Data (computer-assisted).* No cut M with 3 ≤ M < 10⁸ has the column of cut 2. The longest agreement in this range is 27 digits, only at M = 30,729,566. This was found by two programs with different methods, `code/cut2_heights.cpp` and `code/cut2_walk.c`; both are run by `check.sh`. A longer range was searched by one program only, `scan34.cpp` in the note prefix-returns: no cut M with 3 ≤ M < 99,012,092,372 has the column of cut 2, and the longest agreement is 40 digits, at M = 79,161,021,732. A finite computation cannot show that there is no such cut.

## 7. Proof of Theorem 1

Let T_q(a) be E_q(a) without its first letter.

**Lemma 2 (decoding at a divergence).** *Let x¹, …, x^s ∈ X agree on the sites [−m,0), and let both letters occur among the x^i₀. Let r ≥ 1, m ≥ 1+g(r) and q = x^i₋₁. Then in every row a run starts at site −1. Let y^i = Δx^i, indexed so that y^i₀ is the length of this run. Then the y^i agree on [−r,0), both letters occur among the y^i₀, and x^i[0,∞) = T_q(y^i[0,∞)).*

*Proof.* As m ≥ 1+g(1) = 3, site −2 is common. If its letter were q, the row with x₀ = q would contain qqq. So a run starts at −1; its length is 1 where x₀ = q̄ and 2 where x₀ = q. This gives the last two claims. The r runs before site −1 occupy at most g(r) ≤ m−1 sites, so they lie in the common part. If two rows had different lengths there, go left from −1 to the first run where they differ. One row has a change of letter at the left end of a singleton, and the other continues the run one site further. That site belongs to one of the r runs, so it lies in the common part, a contradiction. ∎

**Lemma 3.** *Let a ≠ b be right-infinite sequences over {1,2} with longest common prefix c. Then the longest common prefix of T_q(a) and T_q(b) has length equal to the letter sum of c.*

*Proof.* E_q(a) and E_q(b) agree on the runs given by c. The next runs have lengths 1 and 2, so they agree on exactly one more site. Removing the first letter subtracts one. ∎

**Lemma 4 (three classes).** *Let a⁽⁰⁾, b⁽⁰⁾ be right halves of points of X that begin with the same one of the words 2, 11, 12. Let a⁽ʲ⁾ = T_{q_j}(a⁽ʲ⁻¹⁾) and b⁽ʲ⁾ = T_{q_j}(b⁽ʲ⁻¹⁾) for the same letters q_j, all of them right halves of points of X. Then a⁽ʲ⁾ and b⁽ʲ⁾ agree on at least t_j sites, for every j ≥ 0.*

*Proof.* Let a⁽⁰⁾ ≠ b⁽⁰⁾, and let d_j be the length of the common prefix at step j. By Lemma 3, d_{j+1} is the letter sum of the common prefix at step j.
- *Class 2.* d₀ ≥ 1 and d₁ ≥ 2. The sequences at step 1 begin with q₁q̄₁, which contains a 2, so d₂ ≥ 3.
- *Class 11.* d₀ ≥ 2 and d₁ ≥ 2. The sequences at step 1 begin with q̄₁q₁, so d₂ ≥ 3.
- *Class 12.* d₀ ≥ 2 and d₁ ≥ 3. Three letters of a word of S contain a 2, so d₂ ≥ 4.

For j ≥ 2, d_j ≥ t_j gives d_{j+1} ≥ t_{j+1}, since common prefixes are words of S. ∎

*Proof of Theorem 1.* *Continuations in S.* Let w¹, …, w^s be different continuations of v, s ≥ 2. Choose x^i ∈ X with v on [−m,0) and w^i on [0,n). Shift all rows by the length of the longest common prefix of the w^i. Now the rows agree on at least m sites to the left of 0, both letters occur at 0, and the words x^i[0,n) are still different. If k = k(n) = 0, then n = 1 and s ≤ 2. If k ≥ 1, apply Lemma 2 k times, with r = M_{k−1}, …, M₁, M₀. This is allowed because M_{j+1} = 1+g(M_j), and because each step returns rows of X with both letters at 0. We get rows y^i ∈ X with

x^i[0,∞) = T_{q_k}∘⋯∘T_{q₁}(y^i[0,∞)).

The letters q₁, …, q_k do not depend on i, since each is read in the common past. A right half of a point of X begins with 2, 11 or 12. If two rows y^i, y^j are in the same class, then by Lemma 4 x^i and x^j agree on t_k ≥ n sites, so i = j. Hence s ≤ 3.

*Predecessors in S.* S is closed under reversal, so the predecessors of v are the reversals of the continuations of the reversal of v. *L(K).* If uv ∈ L(K), then uv ∈ S by Lemma 1(b). So the lists for L(K) are contained in the lists for S. (It is not known whether L(K) is closed under reversal, and this is not used.) ∎

**Remark (three is best possible for S).** *For all n ≥ 2 and m ≥ 0 some v ∈ S of length m has at least three continuations of length n in S, and some v ∈ S of length m has at least three predecessors.* Call h ∈ S good if h2, h11 and h12 are in S. The empty word is good. Let h be good. Expand h into runs so that the run after it has the letter 2, and let h′ be this expansion followed by one letter 2. Every colouring of an expansion of a point of X is in X. So if h continues with 2, 11 or 12, the next runs are 22 and 1…, or 2 and 1 and 2…, or 2 and 11, and h′ continues with 21, 12 or 11. Hence h′ is good, and it is longer than h. Suffixes of good words are good, so there are good words of every length m. The continuations 2, 11, 12 extend to three different ones of length n. Reversal gives predecessors. ∎

## 8. Proof of Corollary 2

Suppose that α|w| − C₀ ≤ (letter sum of w) ≤ β|w| + C₀ for all w ∈ S, with 1 < α ≤ β. The lower rate controls the depth: t_{j+1} ≥ αt_j − C₀, and t_j → ∞ since t_{j+1} ≥ t_j+⌊t_j/3⌋ and t₂ = 3. So t_j ≥ cα^j for some c > 0, and k(n) ≤ log n/log α + O(1). The upper rate controls the past that is read: M_{j+1} ≤ βM_j + C₀ + 1, so M_j ≤ C₁β^j. Together M_{k(n)} ≤ C·n^{log β/log α}.

(a) A word of S contains neither 111 nor 222, so |w|+⌊|w|/3⌋ ≤ (letter sum) ≤ 2|w|−⌊|w|/3⌋, and α = 4/3, β = 5/3 are allowed.

(a′) By [DZ, Lemma 9.2], for each k there is C such that each letter has at most r_k|w| + C places in w ∈ S, where r₀ = 2/3 and r_{k+1} = 1/2 + r_k/(4(2−r_k)²). Here r₅ < 0.5697, so α = 1.4303 and β = 1.5697 are allowed, and log β/log α < 1.26. The later r_k give every θ > 1.2595, but not θ = 1.

(b) **(B)** *There is C₀ with 1.49992|w| − C₀ ≤ (letter sum of w) ≤ 1.50008|w| + C₀ for all w ∈ S.* By [CH, Proposition 5.1] (a preprint, which reports machine computations of Rao and Nilsson there), the lower limit of |w|₂/|w| over smooth words exceeds 1/2 − 0.00008. This is the left inequality for long words; exchanging the letters gives the right one, and C₀ covers the short words. ∎

*Bands for K.* These inequalities hold for all words of S, and so for all blocks of K. So the three pairs α, β in the table of §1.1 are allowed there, with c₀ = 2/3 in the first line.

(B) is the only input from a computer search, apart from the constant in the remark after Theorem E. In Corollary 2 the band is needed for all smooth words; a bound for prefixes of K would not be enough. If the extreme rates for S were equal, which is open, every θ > 1 would be allowed.

## 9. Proof of Corollary 3 and Theorem E

(a) Suppose F_m(u) = F_m(u′) for all u′ in a set U ∋ u. Take v ∈ F_m(u). Every u′ ∈ U is a predecessor of v, so |U| ≤ 3. ∎

(b) By reversal it is enough to find for each u ∈ S_n a word h ∈ S_m whose only continuation of length n is u. *Law:* only densities of sites in one sequence are used, and no probability.

*Branching cuts are rare.* Call the cut before site i of x ∈ X *branching* if some x′ ∈ X agrees with x on (−∞,i) and differs from it at i. By Lemma 2, with an infinite common past, a run of x then starts at i−1, and the cut of Δx before the letter given by this run is branching. So the branching cuts of x inject, in order, into those of Δx. A window of l sites meets at most 3l/4+2 runs. Repeating this j times, a window of l sites contains at most (3/4)^j·l + 8 branching cuts, for every j. So the branching cuts of every x ∈ X have density 0.

*Every u ∈ S occurs with positive upper density in some x ∈ X.* Use induction on |u|. If Du is empty, u is empty or one of 1, 2, 12, 21, and occurs in every x with bounded gaps. Otherwise Du occurs with positive upper density in some y ∈ X, hence at places of one parity. For one of the two colourings of the expansion of y the runs at these places have the letters that match u, and as in Lemma 1(a) each gives an occurrence of u.

*Conclusion.* Take such an x for u (density along the windows [−l,l]). As branching cuts have density 0, some occurrence x[i,i+n) = u has no branching cut before any of its sites. If x′ ∈ X agrees with x on (−∞,i), then x′[i,i+n) = u; otherwise the cut before the first difference would be branching. By compactness of X some finite past x[i−m,i) already has u as its only continuation, and so has every longer one. Let m₀(n) be the largest m needed for the finitely many u ∈ S_n. If F_m(u) = F_m(u′), the word v with the only predecessor u gives u′ = u. ∎

*Proof of Theorem E.* No law is used here. Fix α, β, θ as in Corollary 2, and an additive constant A₀ such that every word w of S has letter sum between α|w| − A₀ and β|w| + A₀.

*Following a block back to a short one.* Let u ∈ S_n occur in x₀ ∈ X at the sites of an interval I₀, |I₀| = n. For j ≥ 0 let x_{j+1} = Δx_j, with some indexing of the runs of x_j. If I_j is an interval of sites of x_j, let I_j⁺ be I_j together with the next site on the right, and let I_{j+1} be the set of indices of the runs of x_j that meet I_j⁺. This is an interval. The runs that meet an interval of l sites have total length at most l+2, so their number is at most (l+2+A₀)/α. Hence |I_{j+1}| ≤ (|I_j|+3+A₀)/α. Let k = ⌈log_α n⌉. Then |I_k| ≤ B := ⌈1+(3+A₀)/(α−1)⌉, which does not depend on n.

*Replacing the short block's future.* By Corollary 3(b), and since there are finitely many words of length at most B, there is L such that every word of S of length at most B has a forcing continuation in S of length L. Apply this to the word w that x_k has on I_k. Let x′_k ∈ X have w on the sites I_k, followed by a forcing continuation of w of length L. Go down again: for j = k−1, …, 0 let x′_j be the expansion of x′_{j+1} in which the runs with indices in I_{j+1} have the same colours and the same sites as in x_j. This is possible because x′_{j+1} and x_{j+1} agree on I_{j+1}. These runs cover I_j⁺, so x′_j and x_j agree on I_j⁺, and the runs of x′_j that meet I_j⁺ are again those with indices in I_{j+1}. In particular x′₀ ∈ X has u on I₀. Its letters after I₀ need not be those of x₀.

*The forcing word.* Put l_k = B+L and l_j = 1+g(l_{j+1}) for j < k. As g(l) ≤ βl + A₀, we have l₀ ≤ C₁β^k ≤ C·n^θ. Let m ≥ l₀, and let v be the m letters after I₀ in x′₀. Suppose that v has another predecessor of length n in S. Align it in a row y₀ ∈ X that has v on the same sites as x′₀. Let t₀ ∈ I₀ be the last site of I₀ at which y₀ and x′₀ differ. They agree on the l₀ sites after t₀. Apply the mirror image of Lemma 2: in both rows a run ends at site t₀+1, and if t₁ is its index in x′₁, and the derivative y₁ of y₀ is indexed so that this run has index t₁ there too, then y₁ and x′₁ differ at t₁ and agree on the l₁ sites after t₁. Since t₀+1 ∈ I₀⁺, t₁ ∈ I₁. Repeating this k times we get t_k ∈ I_k and y_k ∈ X that differs from x′_k at t_k and agrees with it on the B+L sites after t_k. These sites include the forcing continuation of w after I_k. So y_k must have the word w on I_k, a contradiction. ∎

*The constant in the remark after Theorem E.* Take α = 4/3, β = 5/3 and A₀ = 2/3. Then B = 12. Since l_j ≤ (5/3)l_{j+1} + 5/3, l₀ + 5/2 ≤ (5/3)^k(B+L+5/2), and (5/3)^k ≤ (5/3)n^θ. So C = (5/3)(B+L+3) is allowed. By the enumeration, L = 45 is allowed for the words of length at most 12, and then C = 100.

## 10. Proof of Theorem 4

Let N(v) = {u ∈ 𝓛_n : uv ∈ 𝓛}, so |N(v)| ≤ 3. If N(v) = ∅, Bob rejects in every protocol below. We have p(2) = 4, since 12, 22, 21, 11 occur in K, and p(3) = 6 for both languages; so p ≥ 4 for n ≥ 2 and p ≥ 6 for n ≥ 3.

**1.** Sending the index of u costs ⌈log₂ p⌉. If u and u′ give the same message, then F_m(u) = F_m(u′). So 2^c is at least the number of different sets F_m(u). By Corollary 3(a) this number is at least p/3. It is p for 𝓛 = S and m ≥ m₀(n) by Corollary 3(b), where m₀(n) ≤ C·n^θ is allowed by Theorem E, and for 𝓛 = L(K) and m ≥ m_K(n) by Theorem C(a).

**2.** *Three bits.* The shared bits define a uniformly random function h: 𝓛_n → {0,1}³. Alice sends h(u), and Bob accepts if h(u) ∈ h(N(v)). If uv ∈ 𝓛 he always accepts. If not, each of the at most three values h(u′), u′ ∈ N(v), misses h(u) independently, and he accepts with probability at most 1−(7/8)³ = 169/512 < 1/3. *Lower bound.* Without a message Bob's probability of accepting depends only on v. Take v with N(v) ≠ ∅. This probability is at least 2/3 because of the members of N(v), and at most 1/3 because some u′ ∈ 𝓛_n is not in N(v), as p ≥ 4; a contradiction.

*Two bits, with two-sided error.* Take h: 𝓛_n → {0,1}² and let j be the number of values in h(N(v)). If h(u) ∉ h(N(v)), Bob rejects. Otherwise he accepts with probability a(|N(v)|, j), using three more public fair bits: a(1,1) = 3/4; a(2,1) = 1, a(2,2) = 5/8; a(3,1) = a(3,2) = 1, a(3,3) = 1/8. For |N(v)| = 1, 2, 3 a member is accepted with probability 3/4, 23/32, 43/64, always at least 2/3, and a nonmember with probability 3/16, 19/64, 85/256, always below 1/3.

**3.** *Upper bound.* Take J independent uniformly random functions h₁, …, h_J: 𝓛_n → {0,1}⁴. Fix u and a set N ∌ u of three words; enlarging N(v) to three words other than u only increases the acceptance probability. The events h_j(u) ∈ h_j(N) are independent, each of probability at most 3/16. By Hoeffding's inequality more than J/3 of them occur with probability at most exp(−2J(7/48)²). This is below p⁻⁴ if J ≥ 95 ln p. There are at most p⁴ pairs (u,N), so some fixed choice of functions is good for all of them. *Change of law:* from here on the functions are fixed, and only the index is random. Let J = 2^b be the least power of two that is at least 95 ln p. Alice draws j uniformly with b private bits and sends (j, h_j(u)); Bob accepts if h_j(u) ∈ h_j(N(v)). He never errs when uv ∈ 𝓛, and errs with probability at most 1/3 otherwise. The cost is b+4 ≤ log₂(190 ln p)+4 < log₂ log₂ p + 12.

*Lower bound.* Choose one word from each class of words of 𝓛_n with equal F_m. This gives a set I with |I| ≥ p/3. Let P_u be the law of Alice's message on the G = 2^c strings. Bob's coins are independent of hers, so (u,v) is accepted with probability Σ_s P_u(s)a_v(s), where a_v(s) ∈ [0,1]. For u ≠ u′ in I some v lies in exactly one of F_m(u), F_m(u′), and there the two acceptance probabilities differ by at least 1/3. So ‖P_u − P_{u′}‖₁ ≥ 2/3. The ℓ¹ balls of radius 1/3 in ℝ^G about the points P_u, u ∈ I, have disjoint interiors and lie in the ball of radius 4/3 about 0. Comparing volumes, |I| ≤ 4^G. So G ≥ ½log₂(p/3) and c ≥ log₂ log₂(p/3) − 1. ∎

## 11. Limits

- **Nothing unconditional about density.** Apart from Theorem D3 and Remark 3 after its proof the results say nothing on the density of 2s in K, or on whether it exists. Bounds on letter frequencies go in, through the bands, and none comes out. Theorem D3 needs three things that are not known: that K is recurrent, that a smooth word is missing, and that 1122 or 2211 has a natural frequency.
- **Nothing about Dekking's conjecture or recurrence.** Theorem A compares K with all smooth words, so it holds whether or not they occur in K. Theorems C, D and D3, Proposition D1 and Corollary D2 describe what recurrence of K₃K₄K₅… would mean. They do not decide whether this sequence or K is recurrent, or whether every smooth word occurs in K.
- **What is special to K.** Theorems A to D and Proposition B1 use that K reads itself with aligned indices. Theorems 1, 4 and E and their corollaries use of K only that L(K) ⊂ S, that K is not eventually periodic, and the lists of its factors of length 2 and 3; Theorem 4.1 for L(K) also uses Theorem C.
- **All derivatives are needed.** Let X_d be the set of x for which only Δ^j x, j ≤ d, must be words over {1,2}. It is given by forbidden words of length at most W = 5·2^{d−1}−2: a triple in Δ^j x, j < d, is seen in a window of that length, because r letters of a derivative are read from at most 2r+2 letters one level below. So for |u|, |v| ≥ W, whether uv is allowed depends only on the last W letters of u and the first W of v. So D ≤ W for all n and m, and since the number of words grows with n, the lists of predecessors are not bounded (compare part 1 of §10).
- **Answered since version 1.** For S all follower sets differ already when m is of order n^θ (Theorem E). For L(K) they differ when m is large (Theorem C).
- **Open.** Whether (9) holds, that is, Pr(R(t) > m) ≤ C/m for t uniform on {3,…,N} (the lower bound of this order is Theorem B(c)); the best constant in Theorem B(c); whether θ can be lowered to 1 in Theorem 1 or in Theorem E; a bound for m_K(n) that depends only on n and is explicit; which case of Theorem C(b) holds; whether every n has a list of exactly three in L(K).

## 12. Credits

**Forced letters.** In the literature on smooth words a word w is called left simply extendable if only one of 1w, 2w is smooth, and left doubly extendable otherwise. So R(t) is the least m for which K_{t+1}…K_{t+m} is left simply extendable. Weakley [W] characterised the doubly extendable words; as reported in [FF1, Theorem 3.2], w is left doubly extendable if and only if w and all its derivatives longer than one letter begin with two different letters. We did not find a bound for R(t), its mean or its tail along K, or a count as in Proposition B1.

**Repetitions with a gap.** Carpi and D'Alonzo [CD] study the repetitivity index of smooth words. As reported by Fédou and Fici [FF1, p. 20], this is the least gap |z| of a repetition uzu with |u| = n, and it is at least a constant times n for large n. This bounds the length of a repeated word by the distance between its two places. Corollary A1(b) bounds it by the position of the first place, whatever the distance, when the letters before the two places differ. Neither statement contains the other. We know the result of [CD] only through [FF1].

**Recurrence.** Dekking [D] showed that recurrence follows if the set of factors of K is closed under exchange of the letters, and the induction in Step 2 of §6.3 is his. Della Corte [DC] proves that an ∞-regular prefix of K gives recurrence of K (Theorem 1), that recurrence implies closure under reversal (Theorem 3), and that recurrence implies closure under exchange if K has no ∞-regular factor (Theorem 2). His proof of Theorem 2 uses only that certain *prefixes* are not ∞-regular. So his Theorems 1 and 2 together contain, in substance, the statement that K is recurrent if and only if L(K) = S or K has an ∞-regular prefix. Theorem D is the same dichotomy with cut 2 in place of cut 0, and its proof follows the same method. We did not find a statement about recurrence of a proper suffix of K. Proposition D1(a) is a version, with distances and for cut 2, of the closure under reversal in his Theorem 3, and D1(b) and (c) correspond to his Theorem 1. The remark on cut 1 is contained in substance in his Lemmas 8 and 9. The relation to cuts with equal columns is explained in our note [marked-repetitions](../marked-repetitions/NOTE.md).

**One word and the density.** Formula (12c) is [PL, Corollary J1]; see also [AT, Lemma 10.1]. New in Theorem D3, as far as our own notes go, is the passage from one of the two words to the other by Proposition D1, and with it the density. In [PF, Theorem 3(d)] a word and its reversal have the same frequency under another hypothesis (the ages defined there are tight), which gives frequencies of all words. We made no outside search for Theorem D3.

**Three predecessors.** We did not find the bound by three, or the communication cost of concatenation, for smooth words or for factors of K. Fédou and Fici [FF, §5] show that the smooth words with a given left frontier extend to the right to a greater height in three ways. This is close in spirit to the three classes of Lemma 4; they do not treat extensions of a given length. Lemma 2 is a version with finite pasts and explicit lengths of the lifting of branching pasts in our notes ([parity-lock-morphicity](../parity-lock-morphicity/NOTE.md), Lemma 3, and [DZ, Lemma 9.3]). The communication argument is routine once the lists have size at most three: the bounds are the standard ones for EQUALITY; see Roughgarden's lectures [R] for the one-way model. Smooth words and their complexity are studied in [D], [W], [CH]; Cassaigne and Henry prove that p_S(n) lies between constant multiples of n^{2.7095} and n^{2.7098} [CH, Theorem 1.31, Corollary 1.38], far better than Lemma 1(d), and the bound behind (B) is quoted from them. The deterministic cost is the logarithm of the number of follower sets of n-words, restricted to continuations of length m; for follower set sequences of subshifts see [FOP], and for one-way communication and regular languages, with doubly logarithmic randomized costs, [GHLMS].

The searches were short, and no review database was used.

## References

- [AT] J. Paglino, *No affine trend for the Kolakoski sequence: local excursions about every line*, this repository, [results/discrepancy/no-affine-trend](../../discrepancy/no-affine-trend/NOTE.md), version 3.1. Lemma 10.1.
- [CD] A. Carpi, V. D'Alonzo, *On the repetitivity index of infinite words*, Internat. J. Algebra Comput. 19 (2009), 145–158 (known through [FF1]; not read).
- [CH] J. Cassaigne, R. Henry, *The complexity of smooth words over binary alphabets*, arXiv:2603.10733v6 (preprint).
- [D] F. M. Dekking, *What is the long range order in the Kolakoski sequence?*, Report 95-100, TU Delft (1995).
- [DC] A. Della Corte, *Kolakoski sequence: links between recurrence, symmetry and limit density*, Open J. Discrete Appl. Math. 4 (2021), 29–44; arXiv:2002.08306. Numbers are those of the arXiv version.
- [DZ] J. Paglino, *A zero-one law for opposite-parity repeats, and Dekking's conjecture*, this repository, [results/structure/dekking-zero-one](../dekking-zero-one/NOTE.md). Lemmas 9.2 and 9.3.
- [FF] J.-M. Fédou, G. Fici, *Vertical representation of C^∞-words*, arXiv:1202.5154v3.
- [FF1] J.-M. Fédou, G. Fici, *Automata and differentiable words*, Theoret. Comput. Sci. 443 (2012), 46–62; arXiv:1102.0913.
- [FOP] T. French, N. Ormes, R. Pavlov, *Subshifts with slowly growing numbers of follower sets*, arXiv:1509.01273.
- [GHLMS] M. Ganardi, D. Hucke, M. Lohrey, K. Mamouras, T. Starikovskaya, *Regular languages in the sliding window model*, arXiv:2402.13385.
- [PF] J. Paglino, *Two long beginnings and the frequencies of all words in the Kolakoski sequence, if it misses a smooth word*, this repository, [results/returns/prefix-frequencies](../../returns/prefix-frequencies/NOTE.md), version 1. Theorem 3(d).
- [PL] J. Paglino, *Parity lock is equivalent to morphicity for the Kolakoski word*, this repository, [results/structure/parity-lock-morphicity](../parity-lock-morphicity/NOTE.md), Appendix C. Corollary J1.
- [R] T. Roughgarden, *Communication complexity (for algorithm designers)*, arXiv:1509.06257.
- [W] W. D. Weakley, *On the number of C^∞-words of each length*, J. Combin. Theory Ser. A 51 (1989), 55–62.
