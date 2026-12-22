# A long smooth word has at most three predecessors of each length

**Author:** Johnny Paglino

**Abstract.** A finite word over {1,2} is smooth if its run lengths, the run lengths of those, and so on, are again words over {1,2}. We prove that for each n every smooth word v that is long enough has at most three predecessors of length n: at most three words u of length n such that uv is smooth. The number of smooth words of length n grows like a power n^{2.7…} [CH], so a long smooth word excludes all but three of a growing number of candidates. For smooth words three is best possible. Here "long enough" means |v| ≥ C·n^θ, with θ = 1.26 by a proof by hand, and θ = 1.00027 if a published computer-assisted bound on letter frequencies is used. The bound by three also holds for factors of the Kolakoski sequence K. So at most three words of length n share a follower set; for smooth words all follower sets are different. As a corollary we find how many bits one player must send another to decide whether two words concatenate to a smooth word: about log₂ p(n) without coins, at most 2 with public coins, and log₂ log₂ n + O(1) with private coins, where p(n) is the number of words of length n. Nothing follows for the density or the recurrence of K.

**Status.** Proved. Two independent referees, the first on an earlier write-up and the second on this text, checked every step, and the repairs they asked for are applied. The remark in §3 that three is best possible was proved by the second referee and checked by a second reader. One exponent (Corollary 2(b)) rests on a cited computer-assisted bound. `check.sh` tests the statements on short words; no proof uses it.

**Disclosure.** This result was discovered with AI research tools, directed by the author. The proof was checked by independent AI referees.

---

## 1. Results

**Languages.** For x ∈ {1,2}^ℤ without constant tails let Δx be the two-sided sequence of its run lengths, defined up to a shift. X is the set of x with Δ^j x ∈ {1,2}^ℤ for all j ≥ 0. It is closed, and invariant under shifts, reversal, exchange of the letters, and Δ. Let S be the set of finite factors of points of X, and L(K) the set of factors of K = 1221121221…. **A denotes S or L(K)**, A_n is the set of its words of length n, and p(n) = p_A(n) = |A_n|. By Lemma 1 below, S is the set of smooth words and L(K) ⊂ S.

**Two recursions.** Let g(r) be the largest letter sum of a word of S of length r. Put M₀ = 1 and M_{j+1} = 1+g(M_j). Put t₀ = 1, t₁ = 2, t₂ = 3, and for j ≥ 2 let t_{j+1} be the least letter sum of a word of S of length t_j. For n ≥ 1 let k(n) be the least k with t_k ≥ n.

**Theorem 1.** *Let n ≥ 1 and m ≥ M_{k(n)}. Every v ∈ S of length m has at most three predecessors u ∈ {1,2}^n with uv ∈ S, and at most three continuations w ∈ {1,2}^n with vw ∈ S. The same holds with L(K) in place of S.*

For S, three cannot be replaced by two when n ≥ 2 (remark at the end of §3). The list may be empty for L(K), since K is not known to be recurrent; for S it is never empty.

**Corollary 2.** *There are constants C with M_{k(n)} ≤ C·n^θ for all n, in each of these cases:*
- *(a) θ = log(5/3)/log(4/3) = 1.77566…, using only that 111 and 222 do not occur;*
- *(a′) θ = 1.26, using a letter-frequency bound proved by hand in our note [DZ];*
- *(b) θ = log(1.50008)/log(1.49992) = 1.00026…, using the bound (B) of §4, which is computer-assisted. This C is not effective.*

**Follower sets.** For u ∈ A_n let F_m(u) = {v ∈ A_m : uv ∈ A}. It is not empty (Lemma 1).

**Corollary 3.** *(a) If m ≥ M_{k(n)}, at most three words of A_n share the same F_m. So there are at least p(n)/3 different sets F_m(u), u ∈ A_n.*
*(b) For A = S and every n there is m₀(n) such that for all m ≥ m₀(n) and all u ∈ S_n some v ∈ S_m has u as its only predecessor of length n. So the sets F_m(u), u ∈ S_n, are pairwise different.*

We do not compare m₀(n) with M_{k(n)}. The proof of (b) does not cover L(K), because a factor of K is not known to recur in K.

**Communication.** Fix A, n and m, known to both players. Alice holds u ∈ A_n and Bob holds v ∈ A_m. Alice sends one string of c bits, and Bob must say whether uv ∈ A. The cost is c. There is no limit on computation.
- *D* is the least cost without coins, when Bob is always right.
- *R^pub*: both players see one string of fair bits, which is not charged.
- *R^priv*: each player has a string of fair bits that the other does not see. The two strings are independent.

*Law.* In R^pub and R^priv Bob may err with probability at most 1/3 **for every input pair** (u,v). The probability is over the coins only. No law is placed on words.

**Theorem 4.** *Let m ≥ M_{k(n)} and p = p(n).*
1. *log₂(p/3) ≤ D ≤ ⌈log₂ p⌉.* *For A = S and m ≥ m₀(n), D = ⌈log₂ p⌉.*
2. *1 ≤ R^pub ≤ 2 for n ≥ 2. With three public bits Bob need never err when uv ∈ A.*
3. *log₂ log₂(p/3) − 1 ≤ R^priv ≤ log₂ log₂ p + 12 for n ≥ 3.*

By Lemma 1(d), log₂ p = Θ(log n), so these costs are Θ(log n), Θ(1) and log₂ log₂ n + O(1). The bounds do not depend on m.

## 2. Facts about the two languages

For a finite word w let Dw be the list of its run lengths, where a run of length 1 at either end is deleted. The word w is *smooth* if every D^i w is a word over {1,2}.

**Lemma 1.** *(a) S is the set of smooth words. (b) L(K) ⊂ S. (c) In S and in L(K) every word has continuations of every length. (d) n+1 ≤ p_{L(K)}(n) ≤ p_S(n) ≤ 24·n^{4.82} for n ≥ 1.*

*Proof.* (b) Put z_i = K_{|i|+1}, i ∈ ℤ. The run of z₀ = 1 is a singleton, as z_{±1} = 2. To its right the run lengths are K₂, K₃, …, and the same to its left. So Δz = z and z ∈ X. (c) is clear.

(a) Let w be a factor of x ∈ X. The runs kept by D are complete runs of x, so Dw is a factor of Δx, shorter than w; use induction. Conversely let w be smooth. If w is empty, has one run, or is 12 or 21, it occurs in K. Otherwise Dw is nonempty, shorter than w and smooth, so it is a factor of some y ∈ X. Expand y into runs, with the letters that match w. The runs next to those of Dw have length at least 1, so they contain a deleted end run of w. So w is a factor of a point of X.

(d) *Lower bound.* K is not eventually periodic. Otherwise let P be its least eventual period; P ≥ 2, since K is not eventually constant. A period contains an even number ρ ≤ P of runs, and K, as its own run-length sequence, has eventual period ρ. So ρ = P and all late runs have length 1, a contradiction. By Morse and Hedlund, p(n) ≥ n+1. *Upper bound.* Let w ∈ S_n occur in x ∈ X. It is determined by its first letter, the number (1 or 2) of its sites in the run of x through that letter, and the next R = ⌈3n/4⌉ run lengths. For among three consecutive letters of a word of S there is a 2, so these runs cover at least R+⌊R/3⌋ ≥ n−1 sites. So p_S(n) ≤ 4·p_S(⌈3n/4⌉). As ⌈3n/4⌉−3 ≤ (3/4)(n−3), after at most log_{4/3} n + 1 rounds the length is at most 3, and p_S(3) = 6. This gives 24·n^{log 4/log(4/3)}. ∎

## 3. Proof of Theorem 1

For q ∈ {1,2} let q̄ = 3−q. For a sequence a = a₀a₁… over {1,2} let E_q(a) = q^{a₀} q̄^{a₁} q^{a₂}…, and let T_q(a) be E_q(a) without its first letter.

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

## 4. Proof of Corollary 2

Suppose that α|w| − C₀ ≤ (letter sum of w) ≤ β|w| + C₀ for all w ∈ S, with 1 < α ≤ β. The lower rate controls the depth: t_{j+1} ≥ αt_j − C₀, and t_j → ∞ since t_{j+1} ≥ t_j+⌊t_j/3⌋ and t₂ = 3. So t_j ≥ cα^j for some c > 0, and k(n) ≤ log n/log α + O(1). The upper rate controls the past that is read: M_{j+1} ≤ βM_j + C₀ + 1, so M_j ≤ C₁β^j. Together M_{k(n)} ≤ C·n^{log β/log α}.

(a) A word of S contains neither 111 nor 222, so |w|+⌊|w|/3⌋ ≤ (letter sum) ≤ 2|w|−⌊|w|/3⌋, and α = 4/3, β = 5/3 are allowed.

(a′) By [DZ, Lemma 9.2], for each k there is C such that each letter has at most r_k|w| + C places in w ∈ S, where r₀ = 2/3 and r_{k+1} = 1/2 + r_k/(4(2−r_k)²). Here r₅ < 0.5697, so α = 1.4303 and β = 1.5697 are allowed, and log β/log α < 1.26. The later r_k give every θ > 1.2595, but not θ = 1.

(b) **(B)** *There is C₀ with 1.49992|w| − C₀ ≤ (letter sum of w) ≤ 1.50008|w| + C₀ for all w ∈ S.* By [CH, Proposition 5.1] (a preprint, which reports machine computations of Rao and Nilsson there), the lower limit of |w|₂/|w| over smooth words exceeds 1/2 − 0.00008. This is the left inequality for long words; exchanging the letters gives the right one, and C₀ covers the short words. ∎

This is the only place where a computer search enters. The band is needed for all smooth words; a bound for prefixes of K would not be enough. If the extreme rates for S were equal, which is open, every θ > 1 would be allowed.

## 5. Proof of Corollary 3

(a) Suppose F_m(u) = F_m(u′) for all u′ in a set U ∋ u. Take v ∈ F_m(u). Every u′ ∈ U is a predecessor of v, so |U| ≤ 3. ∎

(b) By reversal it is enough to find for each u ∈ S_n a word h ∈ S_m whose only continuation of length n is u. *Law:* only densities of sites in one sequence are used, and no probability.

*Branching cuts are rare.* Call the cut before site i of x ∈ X *branching* if some x′ ∈ X agrees with x on (−∞,i) and differs from it at i. By Lemma 2, with an infinite common past, a run of x then starts at i−1, and the cut of Δx before the letter given by this run is branching. So the branching cuts of x inject, in order, into those of Δx. A window of l sites meets at most 3l/4+2 runs. Repeating this j times, a window of l sites contains at most (3/4)^j·l + 8 branching cuts, for every j. So the branching cuts of every x ∈ X have density 0.

*Every u ∈ S occurs with positive upper density in some x ∈ X.* Use induction on |u|. If Du is empty, u is empty or one of 1, 2, 12, 21, and occurs in every x with bounded gaps. Otherwise Du occurs with positive upper density in some y ∈ X, hence at places of one parity. For one of the two colourings of the expansion of y the runs at these places have the letters that match u, and as in Lemma 1(a) each gives an occurrence of u.

*Conclusion.* Take such an x for u (density along the windows [−l,l]). As branching cuts have density 0, some occurrence x[i,i+n) = u has no branching cut before any of its sites. If x′ ∈ X agrees with x on (−∞,i), then x′[i,i+n) = u; otherwise the cut before the first difference would be branching. By compactness of X some finite past x[i−m,i) already has u as its only continuation, and so has every longer one. Let m₀(n) be the largest m needed for the finitely many u ∈ S_n. If F_m(u) = F_m(u′), the word v with the only predecessor u gives u′ = u. ∎

## 6. Proof of Theorem 4

Let N(v) = {u ∈ A_n : uv ∈ A}, so |N(v)| ≤ 3. If N(v) = ∅, Bob rejects in every protocol below. We have p(2) = 4, since 12, 22, 21, 11 occur in K, and p(3) = 6 for both languages; so p ≥ 4 for n ≥ 2 and p ≥ 6 for n ≥ 3.

**1.** Sending the index of u costs ⌈log₂ p⌉. If u and u′ give the same message, then F_m(u) = F_m(u′). So 2^c is at least the number of different sets F_m(u). Use Corollary 3.

**2.** *Three bits.* The shared bits define a uniformly random function h: A_n → {0,1}³. Alice sends h(u), and Bob accepts if h(u) ∈ h(N(v)). If uv ∈ A he always accepts. If not, each of the at most three values h(u′), u′ ∈ N(v), misses h(u) independently, and he accepts with probability at most 1−(7/8)³ = 169/512 < 1/3. *Lower bound.* Without a message Bob's probability of accepting depends only on v. Take v with N(v) ≠ ∅. This probability is at least 2/3 because of the members of N(v), and at most 1/3 because some u′ ∈ A_n is not in N(v), as p ≥ 4; a contradiction.

*Two bits, with two-sided error.* Take h: A_n → {0,1}² and let j be the number of values in h(N(v)). If h(u) ∉ h(N(v)), Bob rejects. Otherwise he accepts with probability a(|N(v)|, j), using three more public fair bits: a(1,1) = 3/4; a(2,1) = 1, a(2,2) = 5/8; a(3,1) = a(3,2) = 1, a(3,3) = 1/8. For |N(v)| = 1, 2, 3 a member is accepted with probability 3/4, 23/32, 43/64, always at least 2/3, and a nonmember with probability 3/16, 19/64, 85/256, always below 1/3.

**3.** *Upper bound.* Take J independent uniformly random functions h₁, …, h_J: A_n → {0,1}⁴. Fix u and a set N ∌ u of three words; enlarging N(v) to three words other than u only increases the acceptance probability. The events h_j(u) ∈ h_j(N) are independent, each of probability at most 3/16. By Hoeffding's inequality more than J/3 of them occur with probability at most exp(−2J(7/48)²). This is below p⁻⁴ if J ≥ 95 ln p. There are at most p⁴ pairs (u,N), so some fixed choice of functions is good for all of them. *Change of law:* from here on the functions are fixed, and only the index is random. Let J = 2^b be the least power of two that is at least 95 ln p. Alice draws j uniformly with b private bits and sends (j, h_j(u)); Bob accepts if h_j(u) ∈ h_j(N(v)). He never errs when uv ∈ A, and errs with probability at most 1/3 otherwise. The cost is b+4 ≤ log₂(190 ln p)+4 < log₂ log₂ p + 12.

*Lower bound.* Choose one word from each class of words of A_n with equal F_m. This gives a set I with |I| ≥ p/3. Let P_u be the law of Alice's message on the G = 2^c strings. Bob's coins are independent of hers, so (u,v) is accepted with probability Σ_s P_u(s)a_v(s), where a_v(s) ∈ [0,1]. For u ≠ u′ in I some v lies in exactly one of F_m(u), F_m(u′), and there the two acceptance probabilities differ by at least 1/3. So ‖P_u − P_{u′}‖₁ ≥ 2/3. The ℓ¹ balls of radius 1/3 in ℝ^G about the points P_u, u ∈ I, have disjoint interiors and lie in the ball of radius 4/3 about 0. Comparing volumes, |I| ≤ 4^G. So G ≥ ½log₂(p/3) and c ≥ log₂ log₂(p/3) − 1. ∎

## 7. Limits

- **Nothing about density or recurrence.** The results say nothing on the density of K, on whether K is recurrent, or on Dekking's conjecture that every smooth word occurs in K. They are not special to K: only L(K) ⊂ S, the fact that K is not eventually periodic, and the lists of its factors of length 2 and 3 are used.
- **All derivatives are needed.** Let X_d be the set of x for which only Δ^j x, j ≤ d, must be words over {1,2}. It is given by forbidden words of length at most W = 5·2^{d−1}−2: a triple in Δ^j x, j < d, is seen in a window of that length, because r letters of a derivative are read from at most 2r+2 letters one level below. So for |u|, |v| ≥ W, whether uv is allowed depends only on the last W letters of u and the first W of v. So D ≤ W for all n and m, and since the number of words grows with n, the lists of predecessors are not bounded (compare part 1 of §6).
- **Open.** Whether θ can be lowered to 1; whether for S all follower sets already differ when m is of order n^θ; whether they differ for L(K) when m is large; whether every n has a list of exactly three in L(K).

## 8. Credits

We did not find the bound by three, or the communication cost of concatenation, for smooth words or for factors of K. The search was short. Fédou and Fici [FF, §5] show that the smooth words with a given left frontier extend to the right to a greater height in three ways. This is close in spirit to the three classes of Lemma 4; they do not treat extensions of a given length. Lemma 2 is a version with finite pasts and explicit lengths of the lifting of branching pasts in our notes ([parity-lock-morphicity](../parity-lock-morphicity/NOTE.md), Lemma 3, and [DZ, Lemma 9.3]). The communication argument is routine once the lists have size at most three: the bounds are the standard ones for EQUALITY; see Roughgarden's lectures [R] for the one-way model. Smooth words and their complexity are studied in [D], [W], [CH]; Cassaigne and Henry prove that p_S(n) lies between constant multiples of n^{2.7095} and n^{2.7098} [CH, Theorem 1.31, Corollary 1.38], far better than Lemma 1(d), and the bound behind (B) is quoted from them. The deterministic cost is the logarithm of the number of follower sets of n-words, restricted to continuations of length m; for follower set sequences of subshifts see [FOP], and for one-way communication and regular languages, with doubly logarithmic randomized costs, [GHLMS].

## References

- [CH] J. Cassaigne, R. Henry, *The complexity of smooth words over binary alphabets*, arXiv:2603.10733v6 (preprint).
- [D] F. M. Dekking, *What is the long range order in the Kolakoski sequence?*, Report 95-100, TU Delft (1995).
- [DZ] J. Paglino, *A zero-one law for opposite-parity repeats, and Dekking's conjecture*, this repository, [results/structure/dekking-zero-one](../dekking-zero-one/NOTE.md). Lemmas 9.2 and 9.3.
- [FF] J.-M. Fédou, G. Fici, *Vertical representation of C^∞-words*, arXiv:1202.5154v3.
- [FOP] T. French, N. Ormes, R. Pavlov, *Subshifts with slowly growing numbers of follower sets*, arXiv:1509.01273.
- [GHLMS] M. Ganardi, D. Hucke, M. Lohrey, K. Mamouras, T. Starikovskaya, *Regular languages in the sliding window model*, arXiv:2402.13385.
- [R] T. Roughgarden, *Communication complexity (for algorithm designers)*, arXiv:1509.06257.
- [W] W. D. Weakley, *On the number of C^∞-words of each length*, J. Combin. Theory Ser. A 51 (1989), 55–62.
