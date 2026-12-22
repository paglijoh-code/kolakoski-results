# The complexity exponent of the Kolakoski sequence exists

**Author:** Johnny Paglino

**Abstract.** Let K = 1221121221… be the Kolakoski sequence and p_K(n) the number of its factors of length n. We prove that p_K(n) has a growth exponent: log p_K(n)/log n converges, to a number 1 + d_K with d_K ≥ 0. The same exponent is already reached by the factors whose starting sites have positive upper Banach density. For their number p₊(n) we prove p₊(n) ≥ c·n^{1+d_K}/log(2n). The logarithm can be removed if all shift-invariant probabilities on the hull of K give the letter 2 the same mass, or if d_K > 0.7757, and by a computer-assisted frequency bound it can be removed unless 0 < d_K < 1/12000. These factors are exactly the words that some shift-invariant probability on the hull of K charges, so K has the same complexity exponent as the measure centre of its hull. For the number p(n) of all smooth words of length n over {1,2}, with exponent 1 + d, we prove p(n) ≥ c·n^{1+d}. Finally suppose that K omits a smooth word. Put D = log 2/log(3/2) and ρ = 1 + D = 2.7095…. Then either p_K(n) ≤ n^{ρ−ε} for some ε > 0 and all large n, or an explicit moment of order −D grows at least linearly in the number of generations, and p(n) ≥ c·n^ρ·log n. **The theorem says that the exponent exists. It does not give its value, and d_K = 0 is not excluded.** Whether K contains every smooth word is still open. Nothing follows for the density of 2s in K.

**Status.** Proved, with the inputs named in §1.4; Theorem 6(b) and (c) are computer-assisted (for the level of review of the search see Remark 1 at the end of §4.6). An independent reader checked the proofs of version 1 on an earlier write-up, wrote the proof of Proposition 2 and found the constant 6 in §4.4; a blind reader then checked the whole text of version 1 line by line. Theorem 6 is new in version 2. A further blind reader checked all new text of version 2 line by line, rebuilt the proof of Theorem 6, found no gap in it, and asked for repairs to one remark, to the list of inputs and to some wording, which are applied. Corollary 7, new in version 3, is a short consequence of Theorem 1 and [PL]; it was read line by line by one further reader. The paragraph after Corollary 7 was changed in version 4. It quotes [FM], and one further reader compared it with that note. `check.sh` tests identities and inequalities on small cases; no proof depends on it.

**Disclosure.** These results were discovered with AI research tools, directed by the author. The proofs were checked by independent AI referees.

---

## 1. Results

### 1.1 Setting

**The sequence.** K = K₁K₂K₃… is the sequence over {1,2} with K₁ = 1 whose i-th run has length K_i. Its i-th run consists of the letter 1 if i is odd and 2 if i is even. The *sites* of K are 1, 2, 3, …. Put P(i) = K₁ + … + K_i and P(0) = 0, so run i ends at site P(i). L(K) is the set of factors (finite blocks of consecutive letters) of K, and p_K(n) is the number of those of length n.

**Upper Banach density.** For a word w let ν_w(L) be the largest number of sites at which w starts in a window of L consecutive sites of K. As ν_w(L+L′) ≤ ν_w(L) + ν_w(L′), the limit

BD(w) = lim_{L→∞} ν_w(L)/L = inf_L ν_w(L)/L

exists. It is the *upper Banach density* of the set of starting sites of w. The windows that realise it may depend on w. Let L₊(K) be the set of words w with BD(w) > 0, and p₊(n) the number of those of length n. So p₊(n) ≤ p_K(n).

**Smooth words.** The finite derivative of a word with runs of length at most 2 is the list of its run lengths, where a 1 at either end is deleted (for the one-run words cc and c it is 2 and the empty word). A word over {1,2} is *smooth* if it can be derived again and again, always over {1,2}, down to the empty word ε. Factors of K are smooth. Dekking's conjecture says that K contains every smooth word; it is open. Let p(n) be the number of smooth words of length n. We fix

q = 3/2, D = log 2/log q = 1.70951…, ρ = 1 + D = log 3/log(3/2) = 2.70951…, so q^D = 2.

By our note [OA, Theorem 2] the limit of log p(n)/log n exists; it is called **1 + d**, and d ≥ D. By [CH, Corollary 1.38], d < D + 0.00023 (computer-assisted). It is not known whether d = D.

**Padded words.** For a word w over {1,2} and q′ ∈ {1,2} let J_{q′}(w) be the word that consists of

- one letter (the left pad), different from the letter after it,
- runs of lengths w₁, w₂, …, w_{|w|} with alternating letters, the last run having the letter 3 − q′,
- the letter q′ (the right pad).

Put J_{q′}(ε) = (3−q′)q′. So J₁(ε) = 21 and J₂(21) = 1 22 1 2. A *record* is a word p = p₁p₂⋯p_k over {1,2}, k ≥ 0, and

M(p) = J_{p₁}(J_{p₂}(⋯J_{p_k}(ε)⋯)), M(ε) = ε, Y(p) = |M(p)| + 4.

**New letters are added on the left.** So p_k is the first step and p₁ the last one, the *children* of p are 1p and 2p, and the *ancestors* of p are its suffixes. We call k = |p| the *depth*. The words M(p) are the bispecial smooth words of Weakley and of Cassaigne and Henry that come from ε (§1.4). As J₁(w) and J₂(w) are complementary, Y(1p) = Y(2p). We write

N(p) = Y(1p) = Y(2p).

**The moment.** Let p be uniform among the 2^k records of depth k, that is, let its letters be independent and fair. Then Y(p) has the mean 4q^k (§2). Put X_k = Y(p)/(4q^k). Since q^D = 2,

E X_k^{−D} = 4^D·Σ_{|p|=k} Y(p)^{−D}.  (1.1)

This is the moment that decides the exact order of p(n): p(n) = Θ(n^ρ) if and only if sup_k E X_k^{−D} < ∞ [OA, Theorem 4 and its proof].

### 1.2 Statements

**Theorem 1 (the exponent of K).** There is a number d_K with 0 ≤ d_K ≤ d such that

lim_{n→∞} log p_K(n)/log n = lim_{n→∞} log p₊(n)/log n = 1 + d_K.

More precisely, there is a constant c > 0, and for every ε > 0 a constant C_ε, such that for all n ≥ 1

c·n^{1+d_K}/log(2n) ≤ p₊(n) ≤ p_K(n) ≤ C_ε·n^{1+d_K+ε}.

The number d_K is the unique zero of the function f(s) = lim_k (1/k)·log Σ Y(p)^{−s}, s ≥ 0, where the sum runs over the records p of depth k for which M(p) is a factor of K.

This theorem uses no computation. By a computer-assisted bound the factor log(2n) can be dropped unless 0 < d_K < 1/12000 (Theorem 6(b)).

The theorem also holds for every set of words between L₊(K) and L(K), for example for the words that occur infinitely often in K.

Let X_K be the *hull* of K: the set of two-sided sequences all of whose factors are in L(K). It is compact and invariant under the shift S. "Invariant probability" means a Borel probability on X_K invariant under S, and μ[w] is the μ-mass of the set of x with x₀x₁⋯x_{|w|−1} = w. The *measure centre* Z_K of X_K is the closure of the union of the supports of all invariant probabilities. It is the smallest closed set that has full measure for all of them.

**Proposition 2 (the restricted language is that of the measure centre).** For every nonempty word w, BD(w) is the maximum of μ[w] over the invariant probabilities μ on X_K. Hence

L₊(K) = {w : μ[w] > 0 for some invariant probability μ on X_K} = the set of factors of points of Z_K.

So by Theorem 1 the number of words of length n in Z_K has the same growth exponent as that in X_K. The measure μ depends on w. Nothing is said about the size of the frequencies.

**Theorem 3 (if K omits a smooth word).** Suppose that K omits a smooth word. Then one of the following holds.

- (i) d_K < D. Then p_K(n) ≤ n^{ρ−ε} for some ε > 0 and all large n.
- (ii) d_K ≥ D. Then there is c > 0 such that, for all large k and n,

 E X_k^{−D} ≥ c·k and p(n) ≥ c·n^ρ·log n.  (1.2)

*What (1.2) really says.* If d > D, both parts of (1.2) hold anyway, whether or not K omits a word: by (4.1) the moment grows exponentially, and p(n) ≥ c·n^{1+d} by Theorem 4. **So the content of (ii) is the case d = D.** Then d_K = D as well, the critical moment is unbounded, and it grows at least linearly in k. As k generations correspond to lengths n with log n of order k, this is a divergence at least like log n.

**Theorem 4 (the count of all smooth words).** There is c > 0 with

#{records p : |M(p)| < n} ≥ c·n^d and p(n) ≥ c·n^{1+d} for all large n.

*If d = D, this is known:* it is the lower bound of Cassaigne and Henry [CH, Theorem 1.31]. If d > D, the bound known before was n^{1+d−o(1)}, from [OA, Theorem 2]. Since 0 ≤ d − D < 0.00023 and d = D is expected, Theorem 4 is a clean endpoint and not a new number.

**Corollary 5 (a test).** Suppose that liminf_k E X_k^{−D}/k = 0. This is true in particular if liminf_n p(n)/(n^ρ log n) = 0. Then d = D, and

K contains every smooth word if and only if lim log p_K(n)/log n = ρ.

Whether the hypothesis holds is not known. It is weaker than the conjecture p(n) = Θ(n^ρ).

**Removing the logarithm.** Let θ₋ and θ₊ be the least and the largest mass μ[2] of the letter 2 over the invariant probabilities μ on X_K. Both are attained, and 1/3 ≤ θ₋ ≤ θ₊ ≤ 2/3, since among three consecutive letters of K there are a 1 and a 2.

**Theorem 6 (the bound without the logarithm).** *(a)* If d_K = 0, or if

(1+θ₋)^{1+d_K} > 1+θ₊,

then there is c > 0 with p₊(n) ≥ c·n^{1+d_K} for all n ≥ 1.

*(b) (computer-assisted)* p₊(n) ≥ c·n^{1+d_K} for all n ≥ 1, with some c > 0, unless 0 < d_K < 1/12000.

*(c) (computer-assisted)* In the exceptional case 0 < d_K < 1/12000 we have p_K(n) = O(n^{1+1/12000}). The number of records of depth k for which M(p) is a factor of K grows exponentially in k, at a rate below 5·10^{−5} (natural logarithm). K is then not morphic, and it omits a smooth word.

*What (a) says.* Suppose that the bound fails. Then d_K > 0, and X_K carries two invariant probabilities that give the letter 2 different masses. So the logarithm can be removed, for every value of d_K, if all invariant probabilities on X_K give the letter 2 the same mass, whatever this mass is. It can also be removed if d_K > log(5/3)/log(4/3) − 1 = 0.7756…. This includes the case that K contains every smooth word, where d_K = d ≥ D, and case (ii) of Theorem 3. Part (a) uses no computation.

It is not known whether all invariant probabilities on X_K give the letter 2 the same mass, nor whether d_K lies in the exceptional interval.

**When is d_K > 0?** Taking run lengths maps the minimal subsystems of X_K onto minimal subsystems of X_K [PL, Lemma 1]. If there are finitely many, this map is a permutation of them.

**Corollary 7 (finitely many minimal subsystems).** Suppose that X_K has finitely many minimal subsystems. Then K is morphic, or d_K ≥ 1/p > 0, where p is the length of some cycle of this permutation, namely of one that contains a complement-invariant minimal subsystem.

*Proof.* If K is not morphic, [PL, Theorem A and §2(b)] gives p_K(n+1) − p_K(n) ≥ c·n^{1/p} for all large n, with some c > 0, and with p the length of the cycle used there. So p_K(n) ≥ c′·n^{1+1/p}, and Theorem 1 gives 1 + d_K ≥ 1 + 1/p. ∎

*More is true* [FM]. Suppose that X_K has finitely many minimal subsystems and K is not morphic. Then d_K is attained: one fixed minimal subsystem A of X_K has at least c·n^{1+d_K} factors of length n for every n ≥ 1, and p_K(n) and p₊(n) have the same order. So the bound without the logarithm holds in this case, without a computation. Moreover, either K contains every smooth word, or d_K < 1.205 and every cycle with a complement-invariant member has length at least 3. No example of the second case is known, and it is not known whether X_K has finitely many minimal subsystems. If K is morphic, then X_K has finitely many minimal subsystems [PL, Lemmas 1 and 5] and d_K = 0, also without a computation [FM]. By Corollary 7, if K is not morphic and d_K = 0, then X_K has infinitely many minimal subsystems. If X_K has at most two, K is morphic or contains every smooth word [OM, Corollary 4.2]; if K is recurrent, at most five suffice [OM, Corollary 4.3].

### 1.3 What is random, and what is counted

- *Counting.* p_K, p₊, p and all sums over records count words, each once. "Fair" records of depth k are the uniform law on 2^k records; it is used one depth at a time.
- *Upper Banach density* is a property of the set of starting sites of one word in K. For different words different windows may be used. It is not turned into one law for all words.
- *An auxiliary law* on the records of one depth, with weights Y(p)^{−a}, is used in §4.3 to count. It is marked there **[change of law]**, also where we return to counting. In §4.6 the same weights are put on triples of a record, a site and a start; this is a weighted count and not a law.
- *Invariant probabilities* (a site in a random two-sided sequence) occur in Proposition 2 and §5, in Theorem 6 through the two numbers θ₋ and θ₊, and, as Dekking's law (In4), in Remark 1 of §4.5.
- The rest is worst case. No statement is made about a uniformly chosen site or cut of K, or about ancestors of a random site; Remark 3 of §4.6 only names a condition on random tags, which is not proved.

### 1.4 Inputs

- **(In1)** [CH, §3], in the form of [OA, §2]: the words M(p) are pairwise different, and p(n+1) − p(n) = 1 + #{p : |M(p)| < n} for n ≥ 0. (In [OA] the tree T over the alphabet {a,b} = {1,2} consists of the words M(p). It is shown there, from [CH, Lemma 3.8], that p(n) = 1 + n + Σ_{1≤j<n} #{p : |M(p)| < j} if b = a+1.)
- **(In2)** [OM, Lemmas 0.1 and 0.2]: every smooth word is a factor of a word obtained from the single letter 2 by h successive expansions with suitable starting letters, for some h ≥ 1. (An expansion of w is a word with run lengths w₁, w₂, ….)
- **(In3)** [OA, Theorem 2]: log p(n)/log n converges. We use only the name d; the zero defined in §4.1 is the same number, and §4 proves the convergence again.
- **(In4)** [CO, §2, (2.1)]: there is a shift-invariant probability on the two-sided sequences over {1,2} (Dekking's law) under which exactly the smooth words have positive mass. It is used only in Remark 1 of §4.5.
- **(In5)** [PL, Lemma 1]: X_K has no periodic point. This part is used only for the bound p₊(n) ≥ n + 1 in §4.6.
- **(In6)** [BI, §2, (10)] (computer-assisted): the bound (4.8) for the sum of 15 consecutive rows. It is used only in Theorem 6(b).
- **(In7)** [PL, Appendix A(ii)] (computer-assisted): if K is morphic, then p_K(n) = O(n log n). It is used only for "K is not morphic" in Theorem 6(c) and in Remark 2 of §4.5.
- **(In8)** [PL, Lemma 1, Theorem A and §2(b)]: the derivative maps the minimal subsystems of X_K onto minimal subsystems of X_K; and if there are finitely many and K is not morphic, then p_K(n+1) − p_K(n) ≥ c·n^{1/p} for the length p of some cycle. It is used only for Corollary 7. No computation is used.

Everything else is proved here, except the remarks that quote a source. All results of §1.2 except Theorem 6(b) and (c) are proved without a computation. (The bound d < D + 0.00023 and the remark at the end of §6 are only comments.)

## 2. Records, and where they occur in K

**Sizes.** *For every record p and c ∈ {1,2}*

Y(cp) = Y(p) + 2 + #₂(M(p)), (4/3)Y(p) ≤ Y(cp) ≤ (5/3)Y(p), N(1p) + N(2p) = 3N(p).  (2.1)

*Here #₂(w) is the number of 2s in w.*

*Proof.* Let ℓ = |M(p)| and t = #₂(M(p)). Then |M(cp)| = 2 + ℓ + t, which gives the first formula. All M(p) have runs of length at most 2, so among three consecutive letters there are a 1 and a 2. So (ℓ−2)/3 ≤ ⌊ℓ/3⌋ ≤ t ≤ ℓ − ⌊ℓ/3⌋ ≤ (2ℓ+2)/3. Hence Y(cp) = ℓ + t + 6 lies between (4/3)(ℓ+4) and (5/3)(ℓ+4). Finally M(1p) and M(2p) are complementary of the common length m = N(p) − 4. By the first formula N(cp) = Y(cp) + 2 + #₂(M(cp)) = m + 6 + #₂(M(cp)). The two numbers of 2s add up to m, so N(1p) + N(2p) = 3m + 12 = 3N(p). ∎

By (2.1), 4(4/3)^k ≤ Y(p) ≤ 4(5/3)^k for |p| = k. The mean of Y over depth k is 4q^k: for k = 0, 1 it is 4 and 6, and for k ≥ 1 the records of depth k are the pairs 1p, 2p, so by the third formula the mean over depth k+1 is 3/2 times the mean over depth k.

**Blocks under one expansion.** We write (a,b] for the block of letters with numbers a+1, …, b; it is empty if a = b. In both lemmas a word M(p) with p = ε is the empty word.

**Lemma 2.1.** *Let w be a word over {1,2} without 111 and 222, let c ∈ {1,2}, and put F(a) = 1 + w₁ + … + w_a for 0 ≤ a ≤ |w|. For 0 ≤ a ≤ b ≤ |w| let θ(a,b) = (F(a) − 1, F(b) + 1], a block of J_c(w).*
- *(i) If the block (a,b] of w is M(p), then the block θ(a,b) of J_c(w) is M(ep), where e is the letter number F(b)+1 of J_c(w).*
- *(ii) For given w and b, the letter e is a bijective function of c.*
- *(iii) If a block (a′,b′] of w begins at least 6 letters after (a,b] ends, a′ − b ≥ 6, then θ(a′,b′) begins at least 6 letters after θ(a,b) ends.*

*Proof.* In J_c(w) the runs that expand w₁, …, w_a end at place F(a), after the left pad. So the runs that expand w_{a+1}, …, w_b fill the places F(a)+1, …, F(b).

(i) The letter at place F(a) is the left pad or the last letter of the previous run, so it differs from the letter at place F(a)+1. The letter at place F(b)+1 is the first letter of the next run or the right pad, so it differs from the one at place F(b). So θ(a,b) consists of runs of lengths w_{a+1}, …, w_b with one different letter on each side, and its last letter is e. This is J_e(M(p)) = M(ep). If a = b, the two places F(a), F(a)+1 carry different letters, and the block is J_e(ε).

(ii) J₁(w) and J₂(w) are complementary.

(iii) The distance is F(a′) − 1 − (F(b) + 1) = w_{b+1} + … + w_{a′} − 2. Among three consecutive letters there is a 2, so six consecutive letters add up to at least 8, and the distance is at least 6. ∎

**The same in K.** For a ≥ 1 put λ(a) = P(a) − 1 and r(a) = P(a) + 1. For g ≥ 1 and j ≥ 0 let I_j(g) = (λ^j(g), r^j(g)], a block of sites of K; it is defined if λ^i(g) ≥ 1 for all i < j. So I₀(g) is empty: it is the *gap* between the sites g and g+1.

**Lemma 2.2.** *(i) If I_j(g) is defined, K on I_j(g) is M(p) for some p of depth j. If g ≥ 2, then I_j(g) is defined for all j.*
*(ii) Let |p| = j ≥ 1. Every occurrence of M(p) in K is the block I_j(g) for exactly one g ≥ 1. If j ≥ 2 and p = ep′, then the occurrence I_j(g) = (λ(a), r(b)] of M(p) comes from the occurrence (a,b] = I_{j−1}(g) of M(p′).*
*(iii) If g′ ≥ g + 6 and both blocks are defined, then λ^j(g′) ≥ r^j(g) + 6. So these blocks are disjoint.*

*Proof.* (i) Let 1 ≤ a ≤ b and let K on (a,b] be M(p). Runs a+1, …, b of K have the lengths K_{a+1}, …, K_b and fill the sites P(a)+1, …, P(b). The site P(a) belongs to run a, and the site P(b)+1 to run b+1. As in Lemma 2.1(i), K on (P(a)−1, P(b)+1] is M(ep) with e = K_{P(b)+1}. Start with the empty block (g,g] and repeat. Since P(2) = 3 and P(a) − a does not decrease, λ(a) ≥ a for a ≥ 2.

(ii) First let j ≥ 2, and let M(p) = J_e(M(p′)) occur at (a′,b′]. The inner runs are bounded by a different letter on both sides, so they are complete runs of K, say runs a+1, …, b. The left pad belongs to run a, so a ≥ 1 and a′ = P(a) − 1, and b′ = P(b) + 1. The lengths of these runs are K_{a+1}, …, K_b, so K on (a,b] is M(p′). For j = 1 the word is 12 or 21; its two sites lie in two consecutive runs g and g+1, and the occurrence is (P(g)−1, P(g)+1] = I₁(g) with g ≥ 1. By induction every occurrence is some I_j(g). The gap g is unique because P, and so λ, is strictly increasing.

(iii) True for j = 0. If a′ ≥ b + 6, then P(a′) − 1 ≥ P(b) + 8 − 1 = (P(b)+1) + 6, since six consecutive letters of K add up to at least 8. ∎

**The dictionaries.** Let 𝓡 be the set of records p with M(p) ∈ L(K), and 𝓡⁺ the set of records with BD(M(p)) > 0. Let 𝓦 be the set of all records. The index k denotes the records of depth k in each of them. So 𝓡⁺ ⊂ 𝓡 ⊂ 𝓦.

**Lemma 2.3.** *𝓡 and 𝓡⁺ are closed under passing to ancestors (deleting letters on the left). 𝓡⁺_k is not empty for any k ≥ 0.*

*Proof.* The empty word starts at every site, so ε ∈ 𝓡⁺. Let p = ep′ with p′ ≠ ε. By Lemma 2.2(ii) an occurrence of M(p) at (λ(a), r(b)] gives one of M(p′) at (a,b]. If the starts of M(p) lie in a window of L sites, the numbers λ(a) lie in a window of L integers, and so do the numbers a, because λ increases by at least 1 at each step. Different starts give different a. So ν_{M(p)}(L) ≤ ν_{M(p′)}(L) for every L. This proves both closures.

*Not empty.* Let k ≥ 1 and G ≥ 2. For 2 ≤ g ≤ G the blocks I_k(g) start at different sites λ^k(g) + 1, all at most 2^kG, because λ(a) ≤ 2a − 1. They carry words M(p) with |p| = k. By the pigeonhole principle, for one of the 2^k records p there are infinitely many G for which at least (G−1)/2^k of these blocks carry M(p). For them ν_{M(p)}(2^kG) ≥ (G−1)/2^k. So BD(M(p)) ≥ 4^{−k}. ∎

## 3. The block inequality

For s ≥ 0 put

S_k(s) = Σ_{p∈𝓦_k} Y(p)^{−s}, Z_k(s) = Σ_{p∈𝓡_k} Y(p)^{−s}, Z_k⁺(s) = Σ_{p∈𝓡⁺_k} Y(p)^{−s}.

All are finite and positive. For records b and v the record bv is a descendant of v, |b| generations later.

**Proposition 3.1.** *Let s ≥ 0.*
- *(a) For every v ∈ 𝓡 and h ≥ 0,* Σ_{b : |b|=h, bv∈𝓡} Y(bv)^{−s} ≤ 72^s·Y(v)^{−s}·Z_h(s). *The same holds with (𝓡⁺, Z⁺) and with (𝓦, S) in place of (𝓡, Z). So*

 Z_{j+h}(s) ≤ 72^s·Z_j(s)·Z_h(s) for all j, h ≥ 0, *and the same for Z⁺ and for S.*  (3.1)

- *(b) For every h there is a j₀(h) such that for all j ≥ j₀(h) and all s ≥ 0*

 Z_{j+h}(s) ≤ 2·144^s·Z_j(s)·Z_h⁺(s).  (3.2)

In (b) only j₀ depends on h; the constant does not.

*Proof.* If h = 0, then (a) and (b) hold because Z₀(s) = Z₀⁺(s) = S₀(s) = 4^{−s}. Let h ≥ 1.

*Marks.* Let v be a record and ℓ = |M(v)|. Take the empty blocks (i,i] of M(v) for i = 0, 6, 12, … with i ≤ ℓ. Their number is

m = ⌊ℓ/6⌋ + 1 ≥ (ℓ+1)/6 ≥ (ℓ+4)/24 = Y(v)/24, and m ≤ Y(v).

Let b = c_h⋯c₂c₁, so c₁ is added to v first. Apply Lemma 2.1 h times, to the words M(v), M(c₁v), …. The h-th images of the marks are m blocks in M(bv). By Lemma 2.1(iii) they are pairwise disjoint, and by (i) block i carries a word M(p_i(b)) with |p_i(b)| = h.

*For each fixed i the map b ↦ p_i(b) is a bijection of {1,2}^h.* Write p_i(b) = e_h⋯e₁. Given c₁, …, c_{t−1}, the word M(c_{t−1}⋯c₁v) and the image of the mark in it are determined. So by Lemma 2.1(ii) e_t is a bijective function of c_t.

*The words stay in the dictionary.* M(p_i(b)) is a factor of M(bv). If M(bv) occurs in K, so does M(p_i(b)). If BD(M(bv)) > 0, then BD(M(p_i(b))) > 0, because each start of M(bv) gives a start of M(p_i(b)) at a fixed distance.

*Convexity.* Let I be a nonempty set of m′ marks. As |M(p)| ≥ 2 for |p| ≥ 1, we have Y(p) ≤ 3|M(p)|. The blocks are disjoint, so Y(bv) ≥ Σ_{i∈I} |M(p_i(b))| ≥ (1/3)·Σ_{i∈I} Y(p_i(b)). The function x^{−s} is convex and nonincreasing on (0,∞). So

Y(bv)^{−s} ≤ 3^s·(m′)^{−s}·((1/m′)Σ_{i∈I} Y(p_i(b)))^{−s} ≤ 3^s·(m′)^{−s−1}·Σ_{i∈I} Y(p_i(b))^{−s}.  (3.3)

(a) Use all marks, m′ = m, and sum (3.3) over the b with bv ∈ 𝓡. For each fixed i the words p_i(b) are different and lie in 𝓡_h, so the sum over b is at most Z_h(s). There are m marks. So the left side of (a) is at most 3^s·m^{−s}·Z_h(s) ≤ 72^s·Y(v)^{−s}·Z_h(s). The same proof works for 𝓡⁺ and 𝓦. For (3.1) sum over v ∈ 𝓡_j. This gives all of Z_{j+h}(s), because bv ∈ 𝓡 implies v ∈ 𝓡 (Lemma 2.3).

(b) Fix h. The set Q = 𝓡_h ∖ 𝓡⁺_h is finite, and BD(M(p)) = 0 for p ∈ Q. So there is an L₀ such that for all L ≥ L₀ every window of L consecutive sites of K contains at most (3/5)^h·L/48 starts of words M(p), p ∈ Q, all these p together. Let v ∈ 𝓡_j and bv ∈ 𝓡. Fix one occurrence of M(bv) in K. It is a window of length L = |M(bv)|, where Y(v) − 4 ≤ L ≤ (5/3)^h·Y(v) by (2.1). Since Y(v) ≥ 4(4/3)^j, there is a j₀(h) such that L ≥ L₀ for all j ≥ j₀(h), v and b. Call the mark i *bad for b* if p_i(b) ∈ Q. The blocks of the bad marks are disjoint and not empty, so they start at different sites of the window. So at most Y(v)/48 ≤ m/2 marks are bad for b.

For each b let I_b be the set of the other marks. It has m_b ≥ m/2 > 0 elements and may depend on b. By (3.3)

Σ_{b : bv∈𝓡} Y(bv)^{−s} ≤ 3^s·(m/2)^{−s−1}·Σ_i Σ_{b : bv∈𝓡, i∈I_b} Y(p_i(b))^{−s}.

For fixed i the inner sum runs over a set of b on which b ↦ p_i(b) is injective with values in 𝓡⁺_h. So it is at most Z_h⁺(s), and the whole is at most 2·6^s·m^{−s}·Z_h⁺(s) ≤ 2·144^s·Y(v)^{−s}·Z_h⁺(s). Sum over v ∈ 𝓡_j. ∎

*Where K is used.* Upper Banach density enters through all windows: a word of zero upper Banach density is rare in **every** long window, so also in the window M(bv), wherever it occurs. Zero density along the prefixes of K would not be enough for this step.

## 4. Proof of Theorems 1 and 4

### 4.1 The limits

Let W_k be one of S_k, Z_k, Z_k⁺. By (3.1) the numbers log(72^s·W_k(s)) are subadditive in k. So the limit f_W(s) = lim_k (1/k)·log W_k(s) exists and equals inf_{k≥1} (1/k)·log(72^s·W_k(s)). It is finite, since W_k(s) ≥ (4(5/3)^k)^{−s}. Hence

W_k(s) ≥ 72^{−s}·e^{k·f_W(s)} for all k ≥ 1 and s ≥ 0.  (4.1)

For 0 ≤ s < t the bounds 4(4/3)^k ≤ Y ≤ 4(5/3)^k give

(t−s)·log(4/3) ≤ f_W(s) − f_W(t) ≤ (t−s)·log(5/3).

So f_W is continuous and strictly decreasing, and it tends to −∞. Also f_W(0) ≥ 0, because W_k(0) ≥ 1 counts records. So f_W has exactly one zero in [0,∞).

*The zero of f_S is d.* This is the definition of d in [OA, Theorem 2 and its proof, (4)]: there S_k(−s) = Σ(|w|+c)^{−s} over the words of generation k, and c = 4 for {1,2}. It also follows from §§4.2 and 4.3 below, which show that log p(n)/log n tends to 1 plus this zero.

*𝓡 and 𝓡⁺ have the same limits.* Clearly f_{Z⁺} ≤ f_Z. Fix h ≥ 1. By (3.2), Z_{j₀+rh}(s) ≤ (2·144^s·Z_h⁺(s))^r·Z_{j₀}(s) for j₀ = j₀(h) and r ≥ 1. Hence

f_Z(s) ≤ (1/h)·log(2·144^s·Z_h⁺(s)).

Let h → ∞. The right side tends to f_{Z⁺}(s). So f_Z = f_{Z⁺} =: f. **Let d_K be the zero of f.** As Z_k ≤ S_k, f ≤ f_S and 0 ≤ d_K ≤ d.

### 4.2 The upper bounds

**Lemma 4.1** [OM, Lemma 7.4(b)]. *p_K(n+1) − p_K(n) ≤ 4·#{p ∈ 𝓡 : |M(p)| < n} for n ≥ 1.*

This is published in our note [OM]. For convenience the proof is repeated in §7.

Let s > d_K. Then f(s) < 0, so C = Σ_k Z_k(s) is finite. If |M(p)| < n, then Y(p) < n + 4. So #{p ∈ 𝓡 : |M(p)| < n} ≤ (n+4)^s·C, and summation of Lemma 4.1 gives p_K(n) = O(n^{1+s}). This is the upper bound in Theorem 1. In the same way (In1) gives p(n) = O(n^{1+s}) for every s larger than the zero of f_S.

### 4.3 Counting stopped records

For n ≥ 1 let 𝓕(n) be the set of records z with Y(z) ≥ n + 4 whose proper ancestors all have Y < n + 4. So z ∈ 𝓕(n) means |M(z)| ≥ n for the first time, and by (2.1)

n ≤ |M(z)| < (5/3)(n+4) − 4 = (5n+8)/3.  (4.2)

As Y increases along every line of descent by a factor at least 4/3, each long enough record has exactly one ancestor in 𝓕(n) (we count a record among its own ancestors).

**Lemma 4.2.** *There is c > 0 such that for all n ≥ 1: #𝓕(n) ≥ c·n^d and #(𝓕(n) ∩ 𝓡⁺) ≥ c·n^{d_K}.*

*Proof.* We treat both cases together. Let (𝓓, W, a) be (𝓦, S, d) or (𝓡⁺, Z⁺, d_K), and put U_k = W_k(a). By (4.1), U_k ≥ 72^{−a}. There are a constant C and infinitely many k with

max_{i≤k} U_i ≤ C·U_k.

If (U_k) is unbounded, take C = 1 and the k at which U_k is larger than all earlier values. If U_k ≤ B for all k, take C = B·72^a and all k.

Let 𝒦 be the set of these k, and C₁ = 72^a·C. Fix n, and choose k ∈ 𝒦 with 4(4/3)^k ≥ n + 4. **[Change of law: counting → weights.]** Give each u ∈ 𝓓_k the probability Y(u)^{−a}/U_k. Let v ∈ 𝓓 have depth j ≤ k. The records u ∈ 𝓓_k with ancestor v are the u = bv with |b| = k − j. By Proposition 3.1(a) they have together the probability at most

72^a·Y(v)^{−a}·U_{k−j}/U_k ≤ C₁·Y(v)^{−a}.  (4.3)

Each u ∈ 𝓓_k has exactly one ancestor in 𝓕(n), and this ancestor is in 𝓓, by Lemma 2.3 if 𝓓 = 𝓡⁺. So the probabilities (4.3) of the v ∈ 𝓕(n) ∩ 𝓓 of depth at most k add up to 1. For these v we have Y(v) ≥ n + 4, so each term is at most C₁·n^{−a}. **[Back to counting.]** An upper bound for each term gives a lower bound for their number: there are at least n^a/C₁ of them, and C₁ does not depend on n. ∎

*The order of the letters matters.* In (4.3) v collects the steps that were taken first. The weights and this estimate are used only in this order.

**Proof of Theorem 4.** The records with |M(p)| < n, that is Y(p) < n+4, are the interior vertices of a finite binary tree in which every interior vertex has two children. Its leaves are the elements of 𝓕(n). A binary tree has one leaf more than interior vertices. So with (In1), for n ≥ 1,

p(n+1) − p(n) = 1 + #{p : |M(p)| < n} = #𝓕(n).  (4.4)

By Lemma 4.2 this is at least c·n^d. This is the first statement for large n (if d > 0, and d ≥ D > 0), with a smaller c. Summation gives p(n) ≥ c′·n^{1+d}. ∎

### 4.4 The lower bound for p₊

p₊ does not decrease: if BD(w) > 0, then ν_w ≤ ν_{w1} + ν_{w2}, so BD(w1) > 0 or BD(w2) > 0, and different w have different extensions. Also p₊(n) ≥ 1.

**Lemma 4.3.** *Let n ≥ 1 and j ≥ 1, and let V be the set of records of depth j in 𝓕(n) ∩ 𝓡⁺. Then p₊(4n) ≥ n·#V/6.*

*Proof. Longer words around M(v).* Let v ∈ V and 0 ≤ l ≤ n − 1. By (4.2), l + |M(v)| < (8n+5)/3, so l + |M(v)| ≤ 4n (for n ≥ 2 because (8n+5)/3 ≤ 4n; for n = 1 because |M(v)| < 13/3 and l = 0). For each start i > l of M(v) look at the word of length 4n that starts at i − l. It has M(v) at offset l, that is, after l letters. There are finitely many words of length 4n, and ν is subadditive over them; the at most l starts i ≤ l do not change densities. As BD(M(v)) > 0, one of these words, x = x(v,l), has BD(x) > 0. So x ∈ L₊(K), and M(v) occurs in x at offset l.

*Each x is used at most 6 times.* Let x ∈ L₊(K) have length 4n, and let y ≥ 0 be such that K on (y, y+4n] is x. Every pair (v,l) with x(v,l) = x gives an occurrence of M(v) at (y+l, y+l+|M(v)|]. By Lemma 2.2(ii) this block is I_j(g) for some g = g(v,l). The block determines l by its left end, and it determines v by its word, since M is injective. So different pairs have different g. Let (v,l) and (v′,l′) be two different pairs with g ≡ g′ mod 6. By Lemma 2.2(iii) their blocks are disjoint, and both have length at least n. So their left ends differ by at least n. But both left ends are among the n consecutive integers y, …, y+n−1, a contradiction. So each residue class mod 6 contains at most one of the g, and at most **6** pairs use x.

There are n·#V pairs (v,l), and each has a word x(v,l) in L₊(K) of length 4n. So p₊(4n) ≥ n·#V/6. ∎

**End of the proof of Theorem 1.** Fix n ≥ 1. By Lemma 4.2 the set 𝓕(n) ∩ 𝓡⁺ has at least c·n^{d_K} elements. If v is one of them and j its depth, then j ≥ 1, and the ancestor of depth j − 1 has 4(4/3)^{j−1} ≤ Y < n + 4. So there are at most 1 + log((n+4)/4)/log(4/3) ≤ C·log(2n) possible depths. Therefore some depth j occurs for at least

#V ≥ c·n^{d_K}/log(2n)  (4.5)

elements v. By Lemma 4.3, p₊(4n) ≥ c′·n^{1+d_K}/log(2n). For N ≥ 4 put n = ⌊N/4⌋ and use that p₊ does not decrease; for N < 4 use p₊(N) ≥ 1. This gives p₊(N) ≥ c″·N^{1+d_K}/log(2N) for all N ≥ 1, and with §4.2 Theorem 1 is proved. ∎

*The logarithm.* It is lost only in (4.5), in the choice of one depth. For a fixed depth a window is used at most 6 times. For different depths the blocks I_j(g) can be nested, and we have no good bound for the number of pairs of all depths that use one window. The constant 6 does not help here. In §4.6 all depths are counted together, in another way: a window, an ancestor of the record and the place of the last derivative in it determine the record.

*Words that occur infinitely often.* They form the language of X_K. Indeed a factor of a point of X_K extends to the left to arbitrarily long factors of K, so it occurs in K arbitrarily far to the right; the converse is compactness. This set lies between L₊(K) and L(K). ∎

### 4.5 Remarks

1. *Whether L₊(K) = L(K) is open.* Equality would imply that every factor of K occurs infinitely often, that is, that K is recurrent, and this is not known. If K contains every smooth word, then equality holds: then almost every sequence under Dekking's law (In4) has only smooth factors, so it is in X_K. The law charges every smooth word, and Proposition 2 applies.
2. *What is known about d_K.* We know 0 ≤ d_K ≤ d < D + 0.00023, and d_K = d if K contains every smooth word. We cannot show d_K > 0. By §4.1, d_K = 0 if and only if the number of records of depth k in 𝓡 is e^{o(k)}. So Theorem 1 gives no new explicit lower bound for p_K: for d_K = 0 its bound is weaker than the known p_K(n) ≥ 8n − O(1) [PL, Theorem B] (computer-assisted). For p₊ we have p₊(n) ≥ n + 1 always (§4.6, *The case d_K = 0*, whose proof does not use d_K = 0). If K is morphic, then p_K(n) = O(n log n) [PL, Appendix A(ii)], so d_K = 0. So d_K > 0 would prove that K is not morphic. K is not known to be morphic or not morphic.
3. *For general sequences nothing like Theorem 1 holds.* Let x = 1 0 1 00 1 000 1 0000 1 …. A factor of x of length n with at least two letters 1 is determined by the number of 0s before its first 1 and between its first two 1s, so x has at most n² + n + 1 factors of length n. Among them are the words 0^a 1 0^b 1 0^c with a < b, c ≤ b+1 and a + b + c = n − 2, and their number is at least c₀n², c₀ > 0, for large n. So the exponent is 2. But a window of L letters of x contains only O(√L) letters 1. So 0^n is the only factor of length n with positive upper Banach density, and the measure centre is one fixed point. In K the expansion rule excludes this, through (3.2).

### 4.6 Proof of Theorem 6

**The case d_K = 0.** We show p₊(n) ≥ n + 1 for all n ≥ 0, whatever d_K is. By Proposition 2, L₊(K) is the set of factors of points of the nonempty shift-invariant closed set Z_K. So every word of L₊(K) of length n has an extension to the right in L₊(K), and p₊(n+1) ≥ p₊(n). If equality held for some n, every word of length n would have only one such extension. Then each point of Z_K would be determined to the right by any n consecutive letters of it, and as there are finitely many words of length n it would be periodic to the right of every place, with bounded periods, hence periodic. This contradicts (In5). As p₊(0) = 1, the claim follows by induction. ∎

From now on a = d_K > 0.

**Growth of blocks.** For a block I = (i,j] of K and r ≥ 0 let I^{(r)} = (P^r(i), P^r(j)]. We call it the r-fold *image* of I. The image of a single site is a block, and the images of different sites are disjoint and in the same order. |I^{(r+1)}| is the sum of the letters of K on I^{(r)}. For 1 < α ≤ β let (G) be the statement:

> (G) There is a constant C such that |I^{(r)}| ≤ C·β^r·|I| for all blocks I of K and all r ≥ 0, and |I^{(r)}| ≥ C^{−1}·α^r·|I| if also |I| ≥ 3.

**Proposition 4.4.** *Suppose (G) holds for some 1 < α ≤ β, and α^{1+a} ≥ β. Then there is c > 0 with p₊(n) ≥ c·n^{1+a} for all n ≥ 1.*

*Proof.* C, C₁, C₂, … and c, c₁, … are positive constants that do not depend on n, k or on records. It is enough to treat large n, since p₊(n) ≥ 1.

*Derivatives of a window.* For a word x over {1,2} with runs of length at most 2 let ∂x be the list of the lengths of its runs, **without the first and the last run**; it is empty if x has fewer than three runs. Let ∂⁰x = x, and let

h(x) = min{h ≥ 0 : |∂^h x| ≤ 30}.

If |x| ≥ 31, then x has at least 16 runs, so |∂x| ≥ 14. If x is a factor of K, so is ∂x: the inner runs are complete runs of K. As l letters of K add up to at least (4l−2)/3, and the inner runs have together at most |x| − 2 letters, |∂x| < (3/4)|x|. So for a factor x of K of length n ≥ 31

14 ≤ |∂^{h(x)}x| ≤ 30 and 1 ≤ h(x) ≤ 1 + log n/log(4/3).  (4.6)

*Records.* Put U_k = Z_k⁺(a), and let 𝒦 be the infinite set of §4.3, so max_{i≤k} U_i ≤ C·U_k for k ∈ 𝒦. For z ∈ 𝓡⁺_k let z_h be the ancestor of depth k − h, that is, z without its first h letters, and put m_h = Y(z)/Y(z_h). By (2.1), m₀ = 1 and m_h grows by a factor between 4/3 and 5/3 at each step. Fix n > 10⁴ and let

h₀ = h₀(z) = min{h : m_h ≥ n/10⁴}, so that n/10⁴ ≤ m_{h₀} < n/6000.

So h₀ ≥ 1 and h₀ ≤ 1 + log n/log(4/3). Choose k ∈ 𝒦 so large, depending on n, that |M(z_h)| ≥ 100n² for all z ∈ 𝓡⁺_k and all h ≤ 1 + log n/log(4/3).

*M(z) as a block of K.* Fix an occurrence of M(z) in K. By Lemma 2.2(ii) it comes, generation by generation, from occurrences of M(z₁), M(z₂), …, and we read all rows there. M(z_i) consists of a left pad, the runs whose lengths are the letters of M(z_{i+1}), and a right pad. For a site y of M(z_{h₀}) let D(y) be its h₀-fold image. It is a block of M(z).

*Step 1: tags.* Let L = |M(z_{h₀})| ≥ 100n². For a site y of M(z_{h₀}) that is not among the first or last 100 let S(y) be the sum of |D(y′)| over the 201 sites y′ with |y′ − y| ≤ 100. The blocks D(y′) are disjoint, so Σ_y S(y) ≤ 201·|M(z)| ≤ 201·Y(z). So the number of y with S(y) > n/4 is at most 804·Y(z)/n = 804·m_{h₀}·Y(z_{h₀})/n ≤ 0.134·(L+4). Discard these y, and also the first 2n and the last 2n sites. At least L/2 sites y remain. For each of them take the starts s of blocks x of length n in M(z) such that the first letter of D(y) is the letter number t of x with n/3 ≤ t ≤ 2n/3. There are at least n/4 such s, because there are at least 2n letters of M(z) on both sides of D(y). We call (y,s) a *tag* of z. **Each z has at least L·n/8 tags.** As S(y) ≤ n/4, the window x of a tag contains the images D(y′) of all 201 sites y′.

*Step 2: h(x) > h₀ for the window x of a tag.* For 0 ≤ i ≤ h₀ let D_i be the (h₀−i)-fold image of the block of the 201 sites, a block of M(z_i). So D_{h₀} is the block of the 201 sites, D₀ is contained in x, and all |D_i| ≥ 201. For i < h₀ the block D_i consists of complete runs, whose lengths are the letters of D_{i+1}. We claim that ∂^i x contains all of D_i except at most 4 letters at each end. This is true for i = 0. Let it be true for i < h₀, and let t ≤ 4 letters of D_i be missing at the left end.
- If t = 0, the first run of ∂^i x is outside D_i, or it is the first run of D_i. So at most one letter of D_{i+1} is missing in ∂^{i+1}x.
- If the t letters end inside a run, then the rest of this run is the first run of ∂^i x. The t letters meet this run and complete runs before it with at most 3 letters. Three run lengths add up to at least 4, so these are at most 2 complete runs, and at most 3 letters of D_{i+1} are missing.
- If the t letters end with a run, they are complete runs with at most 4 letters, so at most 3 runs. The next run is the first one of ∂^i x. So at most 4 letters of D_{i+1} are missing.

The right end is the same. So |∂^i x| ≥ 193 for all i ≤ h₀. Hence h(x) > h₀, and ∂^{h₀}x contains the site y.

*Step 3: the window determines the record.* Let x be a block of length n of M(z), with start s, and h = h(x). By (4.6) and the choice of k, h < k. The pads of M(z_i) are its first and last run. So the inner runs of a block of M(z_i) are runs that come from letters of M(z_{i+1}), and by induction ∂^i x is a block of M(z_i) for all i ≤ h. **Claim: the word x, the record z_h and the place of the block ∂^h x in M(z_h) determine z and s.** Suppose that z_{i+1} and the place of ∂^{i+1}x in M(z_{i+1}) are known, i < h. The word ∂^i x is known, because x is. Its second run is the run of M(z_i) that comes from the first letter of ∂^{i+1}x, whose place is known. The letter of this run is read in ∂^i x. Runs alternate, so all letters of M(z_i) are now known, in particular the right pad. So z_i is known. The place of the second run in M(z_i) and the length of the first run of ∂^i x give the place of ∂^i x. For i = 0 we get z and s. ∎ (Claim)

Then h₀ = h₀(z) is determined as well.

*Step 4: the count.* Give each tag (y,s) of z ∈ 𝓡⁺_k the weight

Y(z)^{−a}/(n·Y(z_{h₀})).

By Step 1 the tags of z have together at least the weight Y(z)^{−a}/16, since L ≥ Y(z_{h₀})/2. So the total weight is at least U_k/16.

Now fix a word x of length n, a record w ∈ 𝓡⁺_{k−h}, h = h(x), and a place of a block in M(w). By Step 3 at most one pair (z,s) belongs to them. Suppose that this pair has a tag, and put r = h − h₀ ≥ 1. We estimate the weight of all its tags (y,s).

- *Their number.* By Step 2 the site y lies in ∂^{h₀}x, so there are at most |∂^{h₀}x| tags. The block ∂^i x is the image of ∂^{i+1}x with at most 2 letters more on each side. So ∂^{h₀}x is contained in the union of the r-fold image of ∂^h x, a block of at most 30 letters, and the images of these additional letters. By (G), |∂^{h₀}x| ≤ 30C·β^r + 4C·Σ_{0≤i<r} β^i ≤ C₁·β^r.
- *The sizes.* M(z_{h₀}) contains the r-fold image of M(w), and |M(w)| ≥ 100n². By (G), Y(z_{h₀}) ≥ c₁·α^r·Y(w). So Y(z) = m_{h₀}·Y(z_{h₀}) ≥ c₂·n·α^r·Y(w).

So the weight of these tags together is at most

C₁β^r·(c₂·n·α^r·Y(w))^{−a}·(n·c₁·α^r·Y(w))^{−1} = C₂·n^{−1−a}·Y(w)^{−1−a}·(β/α^{1+a})^r ≤ C₂·n^{−1−a}·Y(w)^{−1−a}.  (4.7)

**There is no sum over r here,** because x, w and the place determine r. There are at most Y(w) places in M(w). So for a fixed word x the weight is at most

C₂·n^{−1−a}·Σ_{w∈𝓡⁺_{k−h(x)}} Y(w)^{−a} = C₂·n^{−1−a}·U_{k−h(x)} ≤ C₂C·n^{−1−a}·U_k.

Each x that occurs is a factor of some M(z) with z ∈ 𝓡⁺, so x ∈ L₊(K), and there are at most p₊(n) such words. Together, U_k/16 ≤ p₊(n)·C₂C·n^{−1−a}·U_k. As U_k > 0, this gives p₊(n) ≥ c·n^{1+a} for n > 10⁴. ∎

**Lemma 4.5.** *Let 1 < α ≤ β and c₀ ≥ 0, and suppose that α|w| − c₀ ≤ Σw ≤ β|w| + c₀ for all factors w of K, where Σw is the sum of the letters of w. Then (G) holds with these α and β.*

*Proof.* Let l_r = |I^{(r)}|, so αl_r − c₀ ≤ l_{r+1} ≤ βl_r + c₀. The upper bound gives l_r ≤ β^r·(l₀ + c₀/(β−1)). For the lower bound let l₀ ≥ 3. A block of l ≥ 3 letters has an image of at least l + ⌊l/3⌋ letters. So there is a fixed r₀ with l_r ≥ 2c₀/(α−1) for r ≥ r₀, and then l_r − c₀/(α−1) ≥ α^{r−r₀}·(l_{r₀} − c₀/(α−1)) ≥ α^{r−r₀}·l₀/2. For r < r₀ use l_r ≥ l₀. ∎

**Proof of Theorem 6(a).** Let ε > 0. We claim that there is an L_ε such that every factor w of K with |w| ≥ L_ε has a proportion of 2s between θ₋ − ε and θ₊ + ε. Otherwise there are factors w_j with |w_j| → ∞ for which this fails. Take the construction of μ_L in §5 along these factors: L = |w_j|, and w_j stands at the sites a_L+1, …, a_L+L. A weak limit is an invariant probability μ on X_K, and μ[2] is a limit of the proportions of 2s in w_j. So μ[2] is not in the interval (θ₋−ε, θ₊+ε), a contradiction.

Since Σw = |w| + #₂(w), the hypothesis of Lemma 4.5 holds with α = 1 + θ₋ − ε, β = 1 + θ₊ + ε and c₀ = 2L_ε. If (1+θ₋)^{1+a} > 1+θ₊, then α > 1 and α^{1+a} ≥ β for small ε, and Proposition 4.4 gives the bound. Finally, θ₋ ≥ 1/3 and θ₊ ≤ 2/3, so the condition holds if (1+a)·log(4/3) > log(5/3). ∎

**Proof of Theorem 6(b).** Let b = 1/20000, α = (3−b)/2 = 1.499975 and β = (3+b)/2 = 1.500025. We show (G) for these numbers. Let I be a block of K, l_i = |I^{(i)}|, and let Δ_i be the number of 2s minus the number of 1s of K on I^{(i)}. Then l_{i+1} = (3l_i + Δ_i)/2. For i ≥ 28 put S_i = l_i + l_{i−1} + … + l_{i−14}. By (In6), applied to the smooth word of K on I^{(i−28)} and its next 28 images,

|Δ_i + Δ_{i−1} + … + Δ_{i−14}| ≤ b·S_i + 3600.  (4.8)

Add the 15 formulas for l_{i+1}, …, l_{i−13}. This gives

α·S_i − 1800 ≤ S_{i+1} ≤ β·S_i + 1800 for i ≥ 28.

The numbers l_i do not decrease, so l_i ≤ S_i ≤ 15·l_i, and l₂₈ ≤ 2²⁸·l₀. Now (G) follows as in Lemma 4.5.

By Proposition 4.4 the bound holds if a > 0 and (1+a)·log α ≥ log β. And log(1.500025)/log(1.499975) − 1 = 8.221…·10^{−5} < 1/12000. The case a = 0 is contained in (a). ∎

**Proof of Theorem 6(c).** Let 0 < a < 1/12000. The first statement is the upper bound of Theorem 1 with a small ε. The number of records of depth k in 𝓡 is Z_k(0), its exponential rate is f(0), and by §4.1 0 < a·log(4/3) ≤ f(0) − f(a) = f(0) ≤ a·log(5/3) < 5·10^{−5}. By Remark 2 in §4.5, K is not morphic, since a > 0. If K contained every smooth word, a would be d ≥ D. ∎

*Remarks.* (1) The input (In6) rests on an exhaustive search that was run with two independently written programs, whose totals agree exactly. The line-by-line review, with a third program, was made for the weaker constant 80·10^{−6} in place of b [DB, status]. With that constant the same proof gives 1/7600 in place of 1/12000. (2) A better constant b shrinks the interval nearly in proportion, but with this proof no b > 0 closes it. (3) The proof bounds the growth of single blocks from above by the largest possible growth. Less would be enough: there are R and δ > 0, independent of n, k and z, such that for every z ∈ 𝓡⁺_k, k ∈ 𝒦, at least the share δ of its tags (y,s) has h(x) ≤ h₀ + R. Then (4.7) holds for these tags without (G). Here y is uniform among the remaining sites of the row h₀. For a start s that is uniform in M(z) the corresponding bound always holds, by Markov's inequality, but this is not enough. We cannot prove the condition for the tags. (4) Version 1 of this note compared the loss with the corner of the function f at d_K: if f is differentiable at d_K, then the loss is o(log n). That theorem is correct and uses no computation. By part (b) it is now needed only for 0 < d_K < 1/12000, and it has been left out; it can be read in version 1, in the history of this repository.

## 5. Proof of Proposition 2

Let w be a nonempty word and [w] = {x : x₀x₁⋯x_{|w|−1} = w}.

*BD(w) ≥ μ[w] for every invariant probability μ on X_K.* For L ≥ 1 the mean under μ of the number of i ∈ {1, …, L} with S^i x ∈ [w] is L·μ[w]. So some x ∈ X_K has at least L·μ[w] such i. The block x₁⋯x_{L+|w|−1} is a factor of K. So a window of L sites of K has at least L·μ[w] starts of w, and ν_w(L) ≥ L·μ[w] for every L.

*Some μ has μ[w] = BD(w).* Let y be the two-sided sequence with y_i = K_i for i ≥ 1 and y_i = 1 for i ≤ 0. For each L choose a_L ≥ 0 such that ν_w(L) starts of w lie in (a_L, a_L+L], and put

μ_L = (1/L)·Σ_{i=a_L+1}^{a_L+L} δ_{S^i y}.

Then μ_L[w] = ν_w(L)/L. Let μ be a weak limit of these probabilities on {1,2}^ℤ along a sequence L → ∞. Since μ_L and its image under S differ by at most 2/L in total mass, μ is invariant. The set [w] is open and closed, so μ[w] = BD(w). *μ is carried by X_K:* let u be a word that is not in L(K), and t ∈ ℤ. If S^i y, i ≥ 1, has u at the places t, …, t+|u|−1, then u stands in y from place i + t on. So i + t ≤ 0, and this holds for at most |t| values i ≥ 1. So the μ_L-mass of the set of sequences with u at place t is at most |t|/L, and its μ-mass is 0. There are countably many pairs (u,t). So μ(X_K) = 1.

This proves the first statement and the first equality for L₊(K).

*The measure centre.* A word w ≠ ε is a factor of a point of Z_K if and only if S^{−t}[w] meets Z_K for some t. As S^{−t}[w] is open, this means that it meets the support of some invariant probability μ, that is, μ(S^{−t}[w]) = μ[w] > 0. ∎

*One-sided version.* The orbit closure of K in {1,2}^ℕ is the set of one-sided sequences with all factors in L(K). An invariant probability on it and one on X_K correspond to each other by the values μ[w] (Kolmogorov's extension theorem). So L₊(K) is also the language of the measure centre of the one-sided orbit closure.

## 6. Proof of Theorem 3 and Corollary 5

**Lemma 6.1.** *For every record p and m ≥ 0, Σ_{|b|=m} N(bp)^{−D} ≥ N(p)^{−D}. More generally, this holds for the sum of N(z)^{−D} over the leaves z of any finite binary tree of descendants of p, with root p, in which each interior vertex has both its children.*

*Proof.* By (2.1), convexity and q^D = 2, N(1p)^{−D} + N(2p)^{−D} ≥ 2·(3N(p)/2)^{−D} = N(p)^{−D}. Use induction. ∎

**Lemma 6.2.** *Let n ≥ 1 and let k ≥ 0 satisfy 4(5/3)^k < n + 4. Then* #𝓕(n) ≥ ((n+4)/5)^D·E X_k^{−D}, *and* p(2n) ≥ n·((n+4)/5)^D·E X_k^{−D}.

*Proof.* All records of depth k have Y < n + 4, so they are interior vertices of the tree with leaves 𝓕(n). By Lemma 6.1, applied below each of them, and by N ≤ (5/3)Y,

Σ_{z∈𝓕(n)} N(z)^{−D} ≥ Σ_{|p|=k} N(p)^{−D} ≥ (3/5)^D·S_k(D).

For z ∈ 𝓕(n) we have N(z) ≥ (4/3)Y(z) ≥ (4/3)(n+4). So #𝓕(n) ≥ ((4/3)(n+4)·(3/5))^D·S_k(D) = (4(n+4)/5)^D·S_k(D), and E X_k^{−D} = 4^D·S_k(D) by (1.1). By (4.4) #𝓕 does not decrease in n, and p(2n) ≥ Σ_{n≤i<2n} #𝓕(i) ≥ n·#𝓕(n). ∎

**Lemma 6.3** [OM, Lemma 7.5(a)]. *Let K omit a smooth word u. There is an h ≥ 1 such that for every p ∈ 𝓡, p ≠ ε, there is a b ∈ {1,2}^h with bp ∉ 𝓡.*

*Proof.* By (In2) take h and starting letters e₁, …, e_h such that u is a factor of the word made from a single 2 by h expansions with these starting letters. M(p) contains a letter 2. Fix one, and let B₀ be this block of one letter. When letters c₁, c₂, … are added to p on the left, the block B_{t−1} is expanded to a block B_t: the runs that expand its letters. The first letter of B_t is a bijective function of c_t, given c₁, …, c_{t−1}, because J₁(w) and J₂(w) are complementary. So we can choose c₁, …, c_h such that the first letters of B₁, …, B_h are e₁, …, e_h. Then B_h contains u, and B_h is a factor of M(bp) for b = c_h⋯c₁. So M(bp) is not a factor of K. ∎

**Proof of Theorem 3.** *(i)* Let d_K < D and ε = (D−d_K)/3. By Theorem 1, p_K(n) ≤ C_ε·n^{1+d_K+ε} = C_ε·n^{ρ−2ε} ≤ n^{ρ−ε} for all large n.

*(ii)* Let d_K ≥ D, and let h be as in Lemma 6.3. As f decreases, f(D) ≥ f(d_K) = 0. So by (4.1)

Z_j(D) ≥ 72^{−D} for every j ≥ 1.  (6.1)

For each v ∈ 𝓡 with v ≠ ε choose b(v) of length h with b(v)v ∉ 𝓡. For j ≥ 1 let Q_j = {b(v)v : v ∈ 𝓡_j}. This is a set of #𝓡_j records of depth j + h outside 𝓡.

*No record in Q_1 ∪ Q_{1+h} ∪ Q_{1+2h} ∪ … is an ancestor of another one.* Two records of one depth are not. Let j < j′ be two of the indices, so j + h ≤ j′. Let z′ = b(v′)v′ with v′ ∈ 𝓡_{j′}. The ancestors of z′ of depth at most j′ are ancestors of v′, so they are in 𝓡 by Lemma 2.3. A record z ∈ Q_j has depth j + h ≤ j′ and is not in 𝓡. So z is not an ancestor of z′.

Let k > h. For different z in the union of the Q_j with j ≡ 1 mod h and 1 ≤ j ≤ k − h, the sets of descendants of depth k are disjoint. For z = b(v)v we have N(z) ≤ (5/3)Y(z) ≤ (5/3)^{h+1}·Y(v). For |p| = k we have N(p) ≥ (4/3)Y(p). With Lemma 6.1

S_k(D) ≥ (4/3)^D·Σ_{|p|=k} N(p)^{−D} ≥ (4/3)^D·Σ_z N(z)^{−D} ≥ (4/5)^D·(5/3)^{−hD}·Σ_j Z_j(D),  (6.2)

where j runs over the ⌊(k−1)/h⌋ numbers 1, 1+h, 1+2h, … that are at most k − h. By (6.1) the right side is at least c·k for k ≥ 2h, with c > 0 depending on h. By (1.1) this is the first part of (1.2). (Only ONE factor (4/5)^D is paid for the change between Y and N, however many generations follow.)

For the second part let k be the largest integer with 4(5/3)^k < n + 4. Then k ≥ c·log n for large n, and Lemma 6.2 gives p(2n) ≥ n·(n/5)^D·c·k ≥ c′·n^ρ·log n. As p does not decrease, this gives the bound for all large lengths. ∎

*The case d > D.* Here f_S(D) > f_S(d) = 0. By (4.1) and (1.1), E X_k^{−D} ≥ 18^{−D}·e^{k·f_S(D)} without any hypothesis on K. This proves the remark after Theorem 3.

**Proof of Corollary 5.** *The second hypothesis implies the first.* Let N_i → ∞ with p(N_i) = o(N_i^ρ·log N_i). Put n = ⌊N_i/2⌋ and let k be the largest integer with 4(5/3)^k < n + 4. By Lemma 6.2, E X_k^{−D} ≤ p(N_i)/(n·(n/5)^D) = o(log N_i) = o(k), and k → ∞.

Now let liminf E X_k^{−D}/k = 0. Then d = D, because for d > D the moment grows exponentially. If K contains every smooth word, then p_K = p, and the exponent is 1 + d = ρ. If K omits a smooth word, then d_K ≥ D is impossible by (1.2). So the exponent 1 + d_K is smaller than ρ. ∎

*What was known, and what is new here.* If K omits a smooth word and sup_k E X_k^{−D} < ∞, then K loses a power of n: this is [OM, Theorem 7.1(c)] (there the hypothesis is p(n) = O(n^ρ)). Theorem 3 replaces "bounded" by "not at least linear". Another necessary condition for an omission without a loss is [OM, Theorem 7.2]: arbitrarily long complementary pairs of factors of K with a fixed imbalance of the letters. Moreover, by [OM, Theorem 7.1(a)] (computer-assisted), case (ii) of Theorem 3 can occur only if h ≥ 33 for every smooth word that K omits.

*Computed values say nothing about (1.2).* E X_k^{−D} was computed up to k = 15 and is about 1.0055 there [CO, after Theorem 6]. But by [OM, §7.5] (computer-assisted) for a smooth word that K omits the h in our proof of Lemma 6.3 is at least 27. With h = 27 the constant c that our proof gives in the first part of (1.2) is about 10^{−14}.

## 7. Proof of Lemma 4.1

*This is the proof in [OM, §7.2].*

*J_{q′} takes suffixes to suffixes:* if w is a suffix of w′, then J_{q′}(w) is a suffix of J_{q′}(w′). Both end with the runs that expand w, in the same letters, and the pad q′. The letter of J_{q′}(w′) before these runs is the left pad or belongs to the previous run, so it is different from the letter after it, like the left pad of J_{q′}(w). If w = ε, note that J_{q′}(w′) ends with (3−q′)q′. If w ≠ w′, then J_{q′}(w) is a proper suffix, because J_{q′}(w′) is longer.

Every factor of K can be extended to the right inside K. So p_K(n+1) − p_K(n) is the number of *right-special* words of length n, the words v with v1, v2 ∈ L(K). Let v be right special and not constant, with last letter q′. Runs of K have length at most 2 and vq′ is a factor, so the last visible run of v is the single letter q′. In vq̄ with q̄ = 3 − q′ it is a complete run of length 1, and in vq′ it is a complete run of length 2. Let v′ be the list of the lengths of the visible runs of v without the last one, and without the first one if its visible length is 1. A first run of visible length 2 is complete. So the letters of v′ are lengths of complete, consecutive runs of K, and v′1, v′2 ∈ L(K), because K is its own run-length sequence. Moreover |v′| < |v|, and

v is J_{q′}(v′), or v is J_{q′}(v′) without its first letter.  (7.1)

The first case occurs if a first run of visible length 1 was left out, the second case otherwise. If v′ ≠ ε, then v′ is right special again. Repeat this until a word t is constant or t′ = ε. A constant right-special word is 1 or 2, since 111 and 222 are not factors of K, and if t′ = ε, then t is 12 or 21. So t is one of the four words 1, 2, 12, 21. Let p = p₁p₂⋯p_k be the letters q′ that were removed, p₁ being the first.

*M(p) is a proper suffix of v.* For the last word t and the empty record this is clear. Suppose that w is a proper suffix of v′. Let x be the letter of v′ before the suffix w. The run of v that x describes ends with a letter different from the first letter after it. So v ends with J_{q′}(w). This is a proper suffix of v: if x is the first letter of v′ and the first run of v was kept, then this run has two visible letters and J_{q′}(w) contains one of them; otherwise a still earlier run of v is visible. The induction goes from t back to v.

So M(p) ∈ L(K), p ∈ 𝓡 and |M(p)| < n. By (7.1) and the first paragraph v is a suffix of J_{p₁}(⋯J_{p_k}(t)⋯), so v is determined by p, t and n. There are four choices of t. ∎

## 8. What is not proved

- **The value of d_K.** Theorem 1 defines it as the zero of a limit function. We know only 0 ≤ d_K ≤ d. We do not know how to compute it, because it is not known which records occur in K.
- **Whether K contains every smooth word.** Theorem 3 and Corollary 5 are conditional, and neither case of Theorem 3 is excluded.
- **The logarithm for 0 < d_K < 1/12000, if X_K has infinitely many minimal subsystems.** We do not know whether p₊(n) ≥ c·n^{1+d_K} holds there, nor whether d_K can lie there. If there are finitely many, the bound holds by [FM]. Theorem 6(a) would settle it if all invariant probabilities on X_K gave the letter 2 the same mass. The same is open for p_K(n).
- **An upper bound of exact order.** We do not know whether p_K(n) = O(n^{1+d_K}).
- **The hypothesis of Corollary 5.** It is implied by the conjecture p(n) = Θ(n^ρ), but it is not proved.
- **Letter frequencies.** Nothing here bears on the density of 2s in K.

## 9. Credits and earlier work

- The study of the complexity of K goes back to Dekking (1981), who introduced smooth words for it and bounded their number by a power of n (see [CH, §1.2]).
- **Cassaigne and Henry** [CH] prove p(n) = Ω(n^ρ) over every binary alphabet {a,b}, with ρ = log(a+b)/log((a+b)/2) [CH, Theorem 1.31]. This is Theorem 4 for d = D. Over {1,2} they prove p(n) = O(n^{ρ+0.00023}) [CH, Corollary 1.38], and they conjecture, following Dekking and Sing, that p(n) = Θ(n^ρ) [CH, Conjecture 1.19]. The tree of padded words and (In1) are theirs, after Weakley. For K itself they show: if K contains every smooth word, then p_K has the exponent bounds just named, and if it does not and K is uniformly recurrent, then p_K(n) = Θ(n) [CH, Theorem 1.40]. Theorem 1 assumes neither. A preprint of Correia [Co], not peer reviewed, gives d − D < 0.00000002.
- **Our note [OA]** proves that the exponent of p(n) exists over every two-letter alphabet. It does so with the sums S_k and a submultiplicative inequality like (3.1), for a tree in which all colours are allowed. For two odd letters it has the exact order of p(n) [OA, Theorem 3]. If the critical moment is unbounded, then p(n)/n^ρ → ∞ [OA, Theorem 4]. New here is the version inside K: by Lemma 2.1 the descendants of all marks stay in the language of K, and words of zero upper Banach density can be removed on the way (3.2). Also new, for {1,2}, is that a bound on the masses from one side is enough for the lower count (§4.3).
- **Our note [OM]** contains Lemma 4.1 and the upper bound that follows from it when Σ_{p∈𝓡} Y(p)^{−s} converges [OM, Lemma 7.4(c)], the bound (2.1) for N, Lemma 6.3 and the results quoted at the end of §6.
- **Topological entropy** is carried by the measure centre of a system, by the variational principle. Theorem 1 is an analogue at polynomial scale for one sequence. Remark 3 in §4.5 shows that it is not automatic.
- **The tools are standard:** subadditivity, the zero of a pressure function, stopping a tree at a size, and empirical measures. Proposition 2 is a standard fact on orbit closures; we include the proof because the exact form is used.
- We did not find the existence of the exponent of p_K, its equality with that of p₊, Theorem 3 or Theorem 6 in the literature. The search was short.

## References

Our notes (Johnny Paglino, this collection):
- [BI] *Block discrepancy of the Kolakoski sequence: any o(N) cutting has mean |#2 − #1| at most 84.81 ppm*, [results/density/block-discrepancy](../../density/block-discrepancy/NOTE.md). §2, (10), computer-assisted.
- [CO] *Smooth words over {1,2}: when the count and the entropy have exactly the critical order*, [results/entropy/critical-order](../../entropy/critical-order/NOTE.md). §2, (2.1); the value after Theorem 6.
- [DB] *The frequency of 2s in the Kolakoski sequence lies in [0.499975, 0.500025]*, [results/density/density-bound](../../density/density-bound/NOTE.md). Status paragraph.
- [FM] *What follows if the Kolakoski sequence has finitely many minimal subsystems*, [results/structure/finitely-many-subsystems](../finitely-many-subsystems/NOTE.md). Proposition 1, Corollary 5. Used only for the paragraph after Corollary 7 and for one remark in §8.
- [OA] *Smooth words over two letters: the growth exponent exists, and over two odd letters it is larger than conjectured*, [results/relatives/odd-alphabet-complexity](../../relatives/odd-alphabet-complexity/NOTE.md). §2, Theorems 2, 3, 4.
- [OM] *If the Kolakoski sequence misses a phase type, every ergodic law or its derivative has a parity marker*, [results/structure/omission-markers](../omission-markers/NOTE.md), version 5. Corollaries 4.2, 4.3; Lemmas 0.1, 0.2, 7.4, 7.5; Theorems 7.1, 7.2; §7.5.
- [PL] *Parity lock is equivalent to morphicity for the Kolakoski word*, [results/structure/parity-lock-morphicity](../parity-lock-morphicity/NOTE.md). Lemmas 1, 5, Theorem A, §2(b); Theorem B and Appendix A(ii), both computer-assisted.

Literature:
- [CH] J. Cassaigne, R. Henry, *The complexity of smooth words over binary alphabets*, preprint, arXiv:2603.10733v6. Theorems 1.31, 1.40, Corollary 1.38, Conjecture 1.19, §3.
- [Co] T. Correia, *An upper factor-complexity exponent within 0.00000002 of log(3)/log(3/2) for smooth binary words*, preprint, not peer reviewed, 8 December 2026, doi:10.5281/zenodo.24974212.
