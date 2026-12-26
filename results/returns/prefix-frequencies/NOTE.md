# Two long beginnings and the frequencies of all words in the Kolakoski sequence, if it misses a smooth word

**Author:** Johnny Paglino

*Version 1.1 (26 December 2026).* The new §3.1 gives upper and lower frequency tests without the series hypothesis. An independent blind AI reader checked both implications and the branching argument.

**Abstract.** Let K = 1221121221… be the Kolakoski sequence, which starts with 1 and is its own run-length sequence, and let P(m) be the sum of its first m letters. Dekking conjectured that every smooth word occurs in K. Suppose that this is false, and that Σ Pⁿ(2)λ^{−n} diverges, where λ = limsup Pⁿ(2)^{1/n}. We prove that there is a length L₀ with the following property: if for one n ≥ L₀ the first n and the first 2n letters of K both have a positive natural frequency in K, then every word that occurs in K has one, and the letter 2 has the density λ − 1. The frequencies then form one ergodic law. If the series is not known to diverge, two positive frequencies for certain neighbouring lengths still give the density of 2 and a positive frequency for every beginning with at least L₀ letters. The main tool is a criterion that does not need a missing word. The *parent* of a letter of K is the letter that gives the length of its run. The *age* of a letter is the number of steps, from parent to parent, up to the first letter that looks like the second letter of K: it is a 2, and the number m of letters before it and all the numbers P(m), P(P(m)), … are odd. The criterion says when only few letters have a large age. **Everything said about K is conditional.** We know no bound for L₀. Dekking's conjecture is open, the divergence is not proved, no long beginning is known to have a positive frequency, and nothing is excluded for K. The density λ − 1 is not shown to be 1/2.

**What is known, and what is not.**
- If K is recurrent and misses a smooth word, then infinitely many places of K have the same history of parities as the second letter (cut 1 in Section 1) [TP, remark on cut 1]; in substance this is due to Della Corte [DC]. It says nothing about frequencies.
- A positive frequency of a long beginning, the second alternative of Corollary 2, and tight ages all need such a place besides the second letter. None has ever been seen, and there is none below 6.6·10¹⁰ (computer-assisted, [PR], [TP]). So nothing is excluded for K here, and nothing is shown to happen.
- That a first-return series equal to 1 and a finite series of avoiding paths give a law fixed under run lengths is [BFL, Theorem 1(a)]. Such renewal theory for countable matrices goes back to Vere-Jones [VJ]; for substitutions on infinite alphabets see Ferenczi [Fe]. The limit arguments are classical in kind: (2.2) is an equation of Choquet–Deny type, solved here with de Finetti's theorem, and (3.4) is the renewal theorem of Erdős, Feller and Pollard [EFP]. We give the short proofs.
- New here, as far as we know, is the step from frequencies in K itself to these conditions and back. We made no literature search for this note.
- Theorem 5 is separate. It uses neither the growth hypothesis nor ages: if K misses a smooth word, has a second place with this history and is not morphic, its two-sided limits contain a smaller system without any long beginning of K.

**Status.** The theorems are proved by hand; Theorem 5 uses theorems of our earlier notes. The numbers in Section 6 are computer-assisted: they rest on a long scan and a computer-assisted lemma of [PR] and on the range of λ in [DB]. The main theorem, Theorem 1, Corollary 2, Theorem 7 and most of Theorem 4 were found by a second AI tool that worked in parallel, the rest by AI readers. An independent AI reader checked every proof line by line, proved Theorem 1 again before seeing the sources, checked the main theorem from its first written proof and then in the present form, and recomputed the numbers 0.0484, 0.0252 and 19,400,955 with separate programs. The reader found no gap. The repairs asked for concern wording, one added line in Step 2 of Section 2, and credits; they are entered. The same reader then checked the Proposition after the main theorem with its proof, and all parts of the merged text that had changed, with the numbering and the references between sections. The long scan was not repeated. The papers [VJ], [Fe], [EFP] and [BS] were not opened; the data of [EFP] were compared with the publisher's page.

**Disclosure.** This result was discovered with AI research tools, directed by the author.

---

## 1. Setting and results

**The main result.** Letters are K₁, K₂, …, and P(m) = K₁ + … + K_m, P(0) = 0. Exponents on P denote iteration, and λ = limsup Pⁿ(2)^{1/n}. A finite word is *smooth* if its run lengths, the run lengths of those, and so on, are again words over {1,2} (runs at the ends may be incomplete). All words of K are smooth. A word w of length l has *natural frequency* d_w in K if #{m < M : K_{m+1}…K_{m+l} = w}/M → d_w as M → ∞, along all M.

> **Main theorem.** Suppose that some smooth word does not occur in K, and that Σ_n Pⁿ(2)λ^{−n} = ∞. Then there is a length L₀ with the following property. If for one n ≥ L₀ the first n letters and the first 2n letters of K both have a positive natural frequency in K, then every word that occurs in K has a positive natural frequency, and the letter 2 has the density λ − 1.

> **Proposition (no hypothesis on the series).** Suppose that some smooth word does not occur in K. Let H₀ = 2 and H_h = P(H_{h−1}) + 1, and let L₀ be the length from the proof in Section 3. If for one h with H_h ≥ L₀ the beginnings of the lengths H_h and H_h + 1 have positive natural frequencies d and d′ in K, then P(M)/M → d/d′ = λ as M → ∞. So the letter 2 has the density λ − 1. Moreover every beginning of K with at least L₀ letters has a positive natural frequency.

The numbers H₁, H₂, … are 4, 7, 11, 18, 28, 43, 65, …. For *all* words our proof needs the divergence of the series.

We know no bound for L₀. It depends on how long a beginning of K can occur in K with the letters 1 and 2 exchanged. If a smooth word is missing, this length is finite, but the proof gives no bound for it, even if the missing word is given. Our proof cannot work with beginnings of 19,400,955 letters or fewer (computer-assisted, Section 6). Finite data cannot verify the hypothesis, since it speaks of limits. We do not know whether K misses a smooth word, whether the series diverges, or whether any long beginning has a positive frequency. So nothing is excluded for K.

**Cuts and keys.** The *cut* m ≥ 0 is the place before K_{m+1}. Its *column* is the sequence C(m) = (m, P(m), P²(m), …) mod 2, and its *key* is the pair (K_{m+1}, C(m)). Run m+1 of K consists of the letters after the cuts P(m), …, P(m+1) − 1. Its letter is 1 if m is even and 2 if m is odd. We call these cuts the *children* of the cut m; there are K_{m+1} of them. For example K = 1 22 11 2 …, and the cuts 3 and 4, before the two letters of the third run 11, are the children of cut 2, since K₃ = 2.

The key of a cut determines the keys of its children: C(P(m)) is C(m) without its first digit, and the column after a letter depends only on this letter and the column before it, by a bijection [PR, Section 6]. So the keys that occur in K carry a substitution τ, on a countable alphabet. For a key t let |τⁿ(t)| be the number of its descendants after n steps.

**The seed.** Let s be the key of cut 1. As P(1) = 1, s = (2, 1^∞), and the first child of cut 1 is cut 1. The second child is cut 2, whose column begins with 0. The descendants of cut 1 after n steps are the cuts 1, …, Pⁿ(2) − 1; we write W_n = τⁿ(s) for this row of keys. Put

N_n = |W_n| = Pⁿ(2) − 1, U_n = the number of cuts with key s in W_n.

Then also λ = limsup N_n^{1/n}, and the series in the main theorem diverges if and only if Σ_n N_nλ^{−n} does.

Neither 111 nor 222 occurs in K, so 4/3 ≤ λ ≤ 5/3. Also N_n ≤ 2N_{n−1}. By the computer-assisted bounds in [DB], 1.499975 ≤ λ ≤ 1.500025.

**Ages.** Choose a cut of W_n uniformly. Its *age* A_n is the least number of steps up to an ancestor with key s (A_n = 0 if it has key s itself). So 0 ≤ A_n ≤ n. The ages are *tight* if sup_n Pr(A_n > J) → 0 as J → ∞. **[Law: a uniform cut of W_n.]** They are never bounded. If no cut m ≥ 2 has key s, the last cut of W_n has age n. If one has, the cut P(m) − 1 has the key (1, 0^∞) [PR, Proposition 3.1]; this key has only itself as child, so the ages grow without end along its descendants. So tightness is a statement about most cuts, not about all. Ages are the main tool.

**Frequencies.** For keys and words of keys natural frequencies are defined as for words.

> **Theorem 1.** The following are equivalent.
> (i) The ages are tight.
> (ii) Σ_n N_nλ^{−n} = ∞, and the letter 2 and the key s have natural frequencies in K, that of s positive.
> If they hold, all words of keys have natural frequencies in K, which sum to 1 at each length, every word that occurs in K has a positive one, N_{n+1}/N_n → λ, and the letter 2 has the density λ − 1.

If the ages are tight, s is the key of a second cut m ≥ 2 (Section 2, Step 5). We do not know whether there is one.

The *growth hypothesis* is

liminf N_n/λⁿ > 0.  (G)

It implies that Σ_n N_nλ^{−n} diverges.

> **Corollary 2.** Suppose that some smooth word does not occur in K, and that (G) holds. Then exactly one of the following is true.
> (A) Every sufficiently long beginning of K has natural frequency zero.
> (B) Every word that occurs in K has a positive natural frequency. Moreover the ages are tight, N_n/λⁿ and U_n/λⁿ have finite positive limits, and the letter 2 has the density λ − 1.

Neither the main theorem nor Corollary 2 contains the other. Under (G) one long beginning that does not have frequency zero is enough, and its frequency need not exist. The main theorem needs only the divergence of the series, but it asks for two frequencies that exist and are positive.

*The two forms of (A).* If no cut m ≥ 2 has the column 1^∞, then long beginnings of K occur only once (Section 3, Step 2), and K is not recurrent. If such a cut exists, K is recurrent, the beginning of length n returns within a distance O(n) [PR, Proposition 3.1], and in case (A) it still has frequency zero.

**One law.** Let X_K be the set of two-sided sequences all of whose words occur in K, S the shift, and Δx the sequence of run lengths of x. If the ages are tight, μ[w] = d_w defines a shift-invariant probability μ on X_K, the law of a uniform place of K. With the keys we write μ̂.

> **Theorem 3.** Let the ages be tight.
> (a) μ and μ̂ are ergodic.
> (b) If x has the law μ conditioned on a run start at place 0, then Δx, read from there, again has the law μ. The mean letter of μ is λ. The same holds with keys, for μ̂.
> (c) If K misses a smooth word, −1 is an eigenvalue of (μ, S), and outside a null set the column at a place is a function of the two-sided sequence.
> (d) A word and its reversal have the same frequency in K. More generally, let ν be an ergodic law on two-sided sequences with keys (each place carries a letter and a column, and the columns before and after a letter are related as in K) that is fixed as in (b), has mean letter λ and gives s positive mass. Then ν without the keys is μ.

If λ ≠ 3/2, this μ is a law of the kind given by [BFL, Theorem 1(a)]. No example of such a law is known.

**Without tightness.** Let F_k be the number of paths of k steps from s to s that do not meet s in between, and B_m the number of paths of m steps from s that avoid s after the start, B₀ = 1. The next theorem also allows returns with an infinite mean, Σ kF_kλ^{−k} = ∞.

> **Theorem 4.** Suppose that Σ_n N_nλ^{−n} = ∞ and B = Σ_m B_mλ^{−m} < ∞. Then there are an ergodic law μ on X_K, positive on every word of K, and a set G of heights with
> Σ_{n≤L, n∈G} N_nλ^{−n} / Σ_{n≤L} N_nλ^{−n} → 1 as L → ∞,
> such that for every word w its frequency in the first M letters of K tends to μ[w] as M → ∞ with N_{n−1} ≤ M ≤ N_n, n ∈ G.

These are natural frequencies only along the heights in G. The hypotheses again need a second cut with key s. The proof of ergodicity does not need a finite mean. Here a *height* is a number n of steps below cut 1.

**A smaller system.** K is *morphic* if it is a letter-to-letter image of a fixed point of a substitution on a finite alphabet. Whether K is morphic is open.

> **Theorem 5.** Suppose that some smooth word does not occur in K, that some cut m ≥ 2 has the same column as cut 1, and that K is not morphic. Then X_K contains a nonempty closed shift-invariant set Y ≠ X_K with ΔY = Y in which no sufficiently long beginning of K occurs. In particular the gaps between the occurrences of each long beginning in K are unbounded.

> **Corollary 6.** If K is recurrent and X_K has no nonempty closed shift-invariant subset Y ≠ X_K with ΔY ⊆ Y, then K is morphic or contains every smooth word.

In case (B) a cut as in Theorem 5 exists, and K is recurrent. So (B) would be impossible for a non-morphic K if one knew that a recurrent, non-morphic K contains every smooth word. If the longest and the shortest expansions of a letter grow at the same rate, the conclusion of Theorem 5 follows, without "not morphic", from [DZ, Theorems 28 and 29(b)]: a smallest subsystem Y of X_K with ΔY = Y then contains no fixed point of Δ, while X_K contains one if a cut m ≥ 2 has the column of cut 1. In Theorem 5 "not morphic" replaces the hypothesis on the rates.

**Many periodic sequences.** For a key t let F_n(t) be the number of paths of n steps from t to t that do not meet t in between.

> **Theorem 7.** Suppose that cλⁿ ≤ N_n ≤ Cλⁿ for all n, with 0 < c ≤ C. Let t be the key of a cut m ≥ 1, and suppose that |τⁿ(t)| ≥ c′λⁿ for some c′ > 0 and all large n. Then Σ 1/i over the cuts i ≥ 1 with key t is infinite if and only if Σ_n F_n(t)λ^{−n} = 1. If this holds, let δ be the greatest common divisor of the n with F_n(t) > 0. Then for the multiples n of δ there are at least λ^{n−o(n)} sequences in X_K that have least period n under Δ.

Here the run that contains place 0 becomes the new place 0. The period has nothing to do with shifts. If t does not occur again among its own descendants, the sum is finite. If it is infinite and λ is rational, for instance 3/2, then F_n(t) > 0 for infinitely many n: otherwise λ would be a rational root of a monic integer polynomial, hence an integer. In case (B) all hypotheses hold for t = s, with δ = 1.

## 2. Proof of Theorem 1

Write u_n, f_n, b_n, a_n for U_n, F_n, B_n, N_n divided by λⁿ. Splitting a path from s at the first and at the last visit to s gives

U_n = Σ_{k=1}^{n} F_kU_{n−k} (n ≥ 1), N_n = Σ_{m=0}^{n} U_{n−m}B_m, Pr(A_n = m) = U_{n−m}B_m/N_n.  (2.1)

As the first child of s is s and the second is not, F₁ = 1 and U_n does not decrease.

**Step 1: ratios.** Let the ages be tight. Choose J with Pr(A_n ≤ J) ≥ 1/2 for all n. Then N_n ≤ 2U_nΣ_{m≤J}B_m, so U_n ≥ cN_n with some c > 0. Take a sequence of n along which all limits r_j = lim U_{n−j}/U_n exist, j ≥ 0. Since N_n ≤ 2^jN_{n−j}, all r_j are positive. We claim

r_j = Σ_{k≥1} F_k r_{j+k} for all j ≥ 0.  (2.2)

A first return at step k comes from a path that avoids s for k − 1 steps, so F_k ≤ 2B_{k−1}; and U_{i−k} ≤ U_{i−(k−1)}. Hence the terms with k > J in (2.1), for i = n − j in place of n, are together at most 2N_{n−j}Pr(A_{n−j} ≥ J) ≤ (2/c)U_n·Pr(A_{n−j} ≥ J). This is small compared with U_n, uniformly in n, and (2.2) follows.

Consider the chain on 0, 1, 2, … that starts at 0 and goes from j to j + k with probability F_kr_{j+k}/r_j. Its first steps are k₁, …, k_L with probability F_{k₁}⋯F_{k_L}·r_{k₁+…+k_L}. So the steps are exchangeable, and the first j steps are all 1 with probability r_j. By de Finetti's theorem there is a random X in [0,1] with 𝔼X^j = r_j for all j. Let F(x) = Σ F_kx^k. By (2.2) for j = 0 and j = 1,

𝔼F(X) = 1, 𝔼XF(X) = 𝔼X.

Let X′ be an independent copy of X. Then 𝔼(X − X′)(F(X) − F(X′)) = 0. The product is not negative, and F is strictly increasing where it is finite. So X is constant, and its value x is the only solution of F(x) = 1. As this does not depend on the chosen sequence, U_{n−j}/U_n → x^j for every j. Since cN_n ≤ U_n ≤ N_n, x = 1/λ. So

Σ_k f_k = 1.  (2.3)

By (2.1), N_n/U_n = Σ_m B_mU_{n−m}/U_n, and the terms with m > J are at most Pr(A_n > J)/c. So N_n/U_n → B := Σ_m b_m ≤ 1/c. Hence N_{n+1}/N_n → λ and

Pr(A_n = m) → b_m/B for every m, and these numbers have the sum 1.  (2.4)

**Step 2: frequencies in W_n.** Let B_m(t) count the paths in B_m that end at key t. The share of the key t in W_n is Σ_m U_{n−m}B_m(t)/N_n. By (2.4) it tends to Q_t = Σ_m λ^{−m}B_m(t)/B, and the sum over t of the absolute differences tends to 0. No mass is lost, although there may be infinitely many keys. Now let w be a word of length l, with or without keys, and fix h. Cut W_n into the tiles τ^h(t) of the cuts of W_{n−h}. The number of places of w inside a tile is a function of t, bounded by 2^h. So the sum of these numbers, divided by N_n, converges. Places of w that cross the end of a tile have a share of at most (l−1)N_{n−h}/N_n → (l−1)λ^{−h}. Let h → ∞: the share of the places of w in W_n tends to a number d_w. For fixed l they have the sum 1: a tile τ^h(t) contains at least |τ^h(t)| − l + 1 places of words of length l, so the sum is at least λ^{−h}Σ_t Q_t(|τ^h(t)| − l + 1) = 1 − (l − 1)λ^{−h} for every h. So here too no mass is lost, and the shares of countable unions of words converge as well. These numbers define the laws μ̂ and μ.

**Step 3: ergodicity.** Go up from a uniform cut of W_n. The first cut with key s has the age m with probability U_{n−m}B_m/N_n. Given that, it is uniform among the cuts with key s in W_{n−m}, and the next one is k steps higher with probability F_kU_{n−m−k}/U_{n−m} → f_k. By (2.3) and (2.4) no probability is lost in the limit. So for every i, with probability tending to 1 as first n → ∞ and then J → ∞, at least i ancestors within J steps have key s. An ancestor with key s, h steps up, means that the cut lies in a copy of W_h. For h ≤ J this can be read off from boundedly many keys around the cut, away from the ends: a run is a group of children, its length is the parent's letter, and its letter and the column of its first child give the parent's column. So under μ̂ almost surely the origin lies in copies of W_h for infinitely many h. In these intervals, whose lengths tend to infinity, every word w has a share that tends to d_w. By Birkhoff's theorem the averages of the indicator of w to the right and to the left of the origin converge almost surely to its conditional mean given the invariant events. So this conditional mean is d_w almost surely, for every w. Hence μ̂ is ergodic, and so is μ.

**Step 4: all beginnings.** Let I_n be intervals of W_n with |I_n| ≥ εN_n. The shares of words in I_n are at most 1/ε times their shares in W_n. So along a subsequence they converge to a shift-invariant law η ≤ μ̂/ε. As μ̂ is ergodic, η = μ̂. So the shares of w in I_n tend to d_w. For N_{n−1} < M ≤ N_n the cuts 1, …, M are such an interval with ε = 1/2. So w has the natural frequency d_w in K.

**Step 5: positivity.** By (2.3) and f₁ = 1/λ < 1 some other F_k is positive, so some cut q ≥ 2 has the key s. For h ≥ 1 its image τ^h(s) starts at the cut P^h(q). The letter before this cut is that of run number P^{h−1}(q), an odd number, so it is 1 = K₁. So every beginning of K, and hence every word w of K, lies in some row W_h. For n ≥ h the row W_n contains U_{n−h} disjoint copies of W_h. So d_w ≥ λ^{−h}/B > 0. (Words of keys at the cuts m ≥ 1 are covered in the same way.) The letters of W_n have the sum N_{n+1}, so the mean letter is λ and the density of 2 is λ − 1. The key s has the frequency 1/B. By (2.3) Σu_n = 1/(1 − Σf_k) = ∞, and a_n ≥ u_n. This proves (ii) and the last part of the theorem.

**Step 6: (ii) implies (i).** The frequency of 2 gives a limit of N_{n+1}/N_n, which must be λ. Let d > 0 be the frequency of s. Then U_n/N_n → d. By (2.1), for 0 < z < 1,

(Σ_n u_nzⁿ)/(Σ_n a_nzⁿ) = 1/Σ_m b_mz^m.

As Σa_n = ∞, the left side tends to d for z → 1. So Σb_m = 1/d. By (2.1) Pr(A_n = m) → d·b_m for every m, and these numbers have the sum 1. So the ages are tight. ∎

## 3. Proofs of the main theorem, the Proposition and Corollary 2

**Step 1: columns with many ones.** *If K misses a smooth word, there is E₀ such that every cut m ≥ 1 whose column begins with E₀ ones has the column 1^∞.*

Suppose that there are cuts m ≥ 1 with C(m) = 1^E0…, E arbitrarily large. If K_{m+1} = 1, replace m by P(m); then the next letter is 2, and E drops by 1. So let K_{m+1} = 2, as at cut 1. The letters of the descendants after j steps depend only on this letter and on the first letters 1 + (Pⁱ(m) mod 2), i < j, of the rows. So after the cut P^E(m) there is the word K₂…K_{P^E(2)}, as after cut 1. In the next expansion the first letter is 1 + (P^E(m) mod 2) = 1, and at cut 1 it is 2. So after the cut P^{E+1}(m) there is the word K₂…K_{P^{E+1}(2)} with the letters 1 and 2 exchanged. The letter before this cut is the letter of run number P^E(m), an even number, so it is 2, the exchange of K₁. Hence K contains the exchange of arbitrarily long beginnings of K, and the set of words of K is closed under exchange. Each word of K has one of its two expansions in K, and so now both. By induction on the length K contains every smooth word (Dekking [De]), a contradiction.

**Step 2: long beginnings show the seed.** By the staircase theorem [PR, Theorem 2], if a beginning of K of length n > 4 occurs with an offset a ≥ 1, then a + 1 = P^{j+1}(m) for a cut m > 1 with K_{m+1} = 2 whose column begins with j + 1 ones, where j → ∞ as n → ∞. For large n Step 1 applies to m. So C(m) = 1^∞, hence C(a+1) = 1^∞, and the letter after the cut a + 1 is K₂ = 2. *So every occurrence of a sufficiently long beginning, except the first, has the key s at its second letter.*

**Proof of the main theorem.** *Which beginnings.* Put H₀ = 2 and H_h = P(H_{h−1}) + 1. For h ≥ 1 let *band* h be the set of lengths from H_{h−1} + 1 to H_h. The bands cover all lengths from 3 on. By the staircase theorem [PR, Theorem 2] a beginning with a length in band h occurs exactly with the offset 0 and with the offsets P^h(m) − 1, where m ≥ 2 is a cut before a letter 2 whose column begins with h ones. Let E₀ ≥ 1 be as in Step 1, and L₀ = H_{E₀−1} + 1. A length n ≥ L₀ lies in a band h ≥ E₀. So by Step 1 the offsets are exactly

P^h(m) − 1 for the cuts m ≥ 1 with key s,  (3.1)

since m = 1 gives the offset 0. As K₁ = 1, we have P(m) ≤ 2m − 1 and H_h ≤ 2H_{h−1} < 2n ≤ 2H_h for n in band h. So 2n lies in a band h + q with q ≥ 1.

*One frequency.* Let the beginnings in a band h ≥ E₀ have the natural frequency d > 0. As P is increasing, an offset (3.1) is less than N_{i+h} = P^{i+h}(2) − 1 if and only if m < Pⁱ(2), that is, m ≤ N_i. So there are exactly U_i of them, and U_i/N_{i+h} → d as i → ∞. In normalised form

u_i/a_{i+h} → c := dλ^h > 0.

Since Σa_i = ∞, the quotient Σ_i u_izⁱ/Σ_i a_{i+h}zⁱ tends to c as z ↑ 1. Σ_i a_{i+h}zⁱ and Σ_i a_izⁱ differ by the factor z^{−h} and by finitely many terms, so Σ_i u_izⁱ/Σ_i a_izⁱ → c too. By (2.1) this quotient is 1/Σ_m b_mz^m. So

B = Σ_m b_m = 1/c < ∞, d = 1/(Bλ^h).  (3.2)

Also Σu_i = ∞. The series Σu_izⁱ = 1/(1 − Σf_kz^k) converges for 0 < z < 1, so Σf_k = 1.

*Two frequencies.* Now let the beginnings in the bands h and h + q both have a positive natural frequency. By (3.2) the constant c is 1/B for both. So u_i/a_{i+h} and u_i/a_{i+h+q} both tend to 1/B, hence a_{i+q}/a_i → 1 and u_{i+q}/u_i → 1. We claim that

u_{i+1}/u_i → 1.  (3.3)

Since 1 ≤ N_{i+1}/N_i ≤ 2, the quotients a_{i+t}/a_i, and so the quotients u_{i+t}/u_i, stay between two positive constants for each fixed integer t and large i. So every sequence of i that tends to infinity has a subsequence along which v(t) = lim u_{i+t}/u_i exists for all integers t, with 0 < v(t) < ∞. Then v(t+q) = v(t) and v(0) = 1. The terms in u_{i+t} = Σ_k f_ku_{i+t−k} are not negative. So by Fatou's lemma

v(t) ≥ Σ_{k≥1} f_kv(t−k) for all t.

As v is periodic, it has a least value, say at t₀. Since Σf_k = 1, the right side for t = t₀ is at least v(t₀). So there is equality, and v(t₀−k) = v(t₀) for each k with f_k > 0. Now f₁ = 1/λ > 0. So v(t₀−1) = v(t₀), and by repetition and periodicity v is constant, v = 1. This proves (3.3).

*End.* By (3.3) and u_i/a_{i+h} → 1/B, first a_{i+1}/a_i → 1 and then u_i/a_i → 1/B. So by (2.1), for every m,

Pr(A_n = m) = u_{n−m}b_m/a_n → b_m/B,

and these numbers have the sum 1. So the ages are tight, and Theorem 1 gives the claim. ∎

**Proof of the Proposition.** The lengths H_h and H_h + 1 lie in the bands h and h + 1, and h ≥ E₀. For a band j ≥ E₀ let C_j(M) be the number of offsets of its beginnings that are less than M. By (3.1) the offsets in band h are the numbers x − 1 with x = P^h(m), and those in band h + 1 are the numbers P(x) − 1, for the same cuts m, the cuts m ≥ 1 with key s. The missing word is used only through (3.1). As P is increasing, x − 1 < M ⟺ x < M + 1 ⟺ P(x) − 1 < P(M+1) − 1. So

C_{h+1}(P(M+1) − 1) = C_h(M) for all M.

Divide by M. The right side tends to d, and C_{h+1}(P(M+1) − 1)/(P(M+1) − 1) → d′ > 0. So P(M+1)/M → d/d′ =: ρ, and P(M)/M → ρ. Along M = N_n + 1 this gives N_{n+1}/N_n → ρ, so ρ = λ. The mean of the first M letters is 1 plus the share of the letter 2, so this share tends to λ − 1.

*Back to the key s.* In the same way m ≤ M ⟺ P^h(m) − 1 < P^h(M+1) − 1. So the number of cuts m with key s and 1 ≤ m ≤ M is C_h(P^h(M+1) − 1). Since P(M)/M → λ, we have P^h(M+1)/M → λ^h, and the key s has the natural frequency dλ^h > 0. *Forward to each band j ≥ E₀.* For a given M let M′ be the number of m ≥ 1 with P^j(m) − 1 < M. Then C_j(M) is the number of cuts m ≤ M′ with key s, and M/M′ → λ^j. So the beginnings in band j have the natural frequency dλ^{h−j} > 0. ∎

If also Σ_i a_i = ∞, then the letter 2 and the key s satisfy (ii) of Theorem 1. So for neighbouring bands this is a second, shorter proof of the main theorem.

**Remarks.** (1) The proof of the main theorem uses only that the two lengths are at least L₀ and lie in different bands, and that the two frequencies exist and are positive along the lengths N_i of beginnings of K. The first bands are 3–4, 5–7, 8–11, 12–18, 19–28, 29–43.

(2) Conversely, let the ages be tight and let K miss a smooth word. Then every beginning with a length in a band h ≥ E₀ has the frequency 1/(Bλ^h), by (3.1). So the frequency falls by the factor λ from band to band.

(3) One length n ≥ L₀ is enough if the letter 2 has a natural density. Then N_{i+1}/N_i has a limit, which must be λ. So a_{i+1}/a_i → 1, and "One frequency" and "End" give the claim.

(4) Without the divergence of Σa_i the step (3.2) fails, and we do not know whether the main theorem holds. The Proposition is what we can prove then.

**Proof of Corollary 2.** Suppose that (A) fails. By Step 2 the cuts with key s have positive upper density. Since N_{n+1} ≤ 2N_n, also limsup U_n/N_n > 0, and with (G) p := limsup u_n > 0. As U_n ≤ N_n, Σu_nzⁿ converges for 0 < z < 1; it is 1/(1 − Σf_kz^k). So Σf_k ≤ 1 and u_n ≤ 1. If Σf_k < 1, then Σu_n < ∞, which is impossible. So Σf_k = 1.

Let u_n → p along a subsequence. In u_n = Σ_k f_ku_{n−k} the terms with k ≥ 2 have upper limit at most (1 − f₁)p, and f₁ = 1/λ > 0. So u_{n−1} → p, and then u_{n−k} → p for every fixed k, along the same subsequence. The same holds with q = liminf u_n. Put t_m = Σ_{k>m} f_k. The sum Σ_{m=0}^{n} u_{n−m}t_m does not depend on n, so it is 1. The first subsequence gives pΣt_m ≤ 1, and then by dominated convergence pΣt_m = 1 = qΣt_m. Hence

u_n → p = 1/Σ_k kf_k > 0.  (3.4)

Along a subsequence a_n ≤ u_n/ε ≤ 1/ε, for some ε > 0. By (2.1) and (3.4) all finite sums of the b_m are at most 1/(εp). So B = Σb_m < ∞, a_n → a = pB, and Pr(A_n = m) → b_m/B with the sum 1. So the ages are tight, and Theorem 1 gives (B). Clearly (B) excludes (A). ∎

**On the growth hypothesis.** (G) holds, for instance, if for one constant Q and all n no n-fold expansion of a letter of K is longer than Q·N_n. Then QN_n is submultiplicative, and N_n ≥ λⁿ/Q. We do not know whether (G) holds.

### 3.1 A single beginning and the class of the seed

Assume only that some smooth word is missing. For any fixed beginning of length at least L₀ we have both equivalences.

* Its upper frequency is positive exactly when limsup Uᵢ/Nᵢ > 0.
* Its lower frequency is positive exactly when liminf Uᵢ/Nᵢ > 0.

In particular each positivity test has the same answer for all these beginnings. Neither test requires divergence of the series or existence of a natural frequency.

**Proof.** Fix the band h ≥ E₀ of the beginning and count its starting offsets below M by A(M). Set Sᵢ = N_{i+h}. By (3.1), A(Sᵢ) = Uᵢ. Since P(m) ≤ 2m−1, we have Nᵢ ≤ Sᵢ ≤ 2^h Nᵢ and Sᵢ₊₁ ≤ 2Sᵢ. Thus for Sᵢ ≤ M < Sᵢ₊₁,

    Uᵢ/(2Sᵢ) ≤ A(M)/M ≤ 2Uᵢ₊₁/Sᵢ₊₁.

The estimates and the exact counts along Sᵢ give both equivalences. Restricting to complete occurrences changes A(M) by at most the fixed beginning length. If the lower frequency is d, the exact counts also give liminf Uᵢ/Nᵢ ≥ d.

In the directed graph of keys with edges to child keys, let the class of s consist of keys reachable from s that can also reach s. Positive upper frequency makes this class branching. Indeed Uᵢ ≥ 2 for some i. One path to s follows the first child at every step. Another must take the second child at its first departure and eventually return to s. Both child slots therefore stay in the class. Moreover s itself occupies a share bounded away from zero in its own descendant rows along a subsequence. In this sense the class is critical. ∎

## 4. Proofs of Theorems 3 and 4

*Proof of Theorem 3.* (a) is Step 3 of Section 2.

(b) The run lengths of K are K itself. The run starts are the cuts P(i), and the runs after P(i) have the lengths K_{i+1}, K_{i+2}, …. So the run starts with following run lengths v have the frequency d_v/λ, and all run starts have the frequency 1/λ. The same holds with keys.

(c) *Eigenvalue.* Digit 0 of the column at the cut m is m mod 2, so it changes at each step. The law of the pair (x, digit 0) under μ̂ is therefore invariant under T(x,c) = (Sx, 1 − c). Suppose that −1 is not an eigenvalue of (μ, S). Then the product of μ with a fair digit is ergodic under T. The law of the pair and its image under the exchange of the digits add up to twice this product. So the law of the pair is absolutely continuous with respect to an ergodic invariant law, hence equal to it: given x, digit 0 is fair. **[Change of law]** By (b) the sequence around the cut P(m), for a uniform cut m, has the law μ conditioned on a run start. It is the expansion of x whose first letter is 1 plus digit 0. So this law, and with it μ, is invariant under the exchange of 1 and 2. As all words of K have positive mass, the set of words of K is closed under exchange, and K contains every smooth word, as at the end of Step 1 of Section 3, a contradiction. So there is a function χ with values ±1 and χ(Sx) = −χ(x) almost surely. (This also follows from (a) and [LL, Theorem 3].)

*The column.* As μ̂ is ergodic, the quotient of χ and the sign given by digit 0 is constant. So digit 0 is almost surely a function φ₀(x). Let Ex be the expansion of x whose run number 0 starts at place 0 and has the letter 1 + φ₀(x). This is the sequence around P(m), if x is the one around m. Its law is again not μ but μ conditioned on a run start, which is absolutely continuous with respect to μ. So digit 1 is almost surely φ₀(Ex). In the same way the cuts P^j(m) have frequency λ^{−j}, the law of E^jx is at most λ^jμ, and digit j is almost surely φ₀(E^jx).

(d) *The second statement.* Let α > 0 be the ν-mass of s. As ν is fixed with mean letter λ, the places with key t whose nearest ancestor with key s is m steps up have the mass αλ^{−m}B_m(t). Sum over m: the key t has ν-mass at least αB·Q_t. Now count words inside the tiles of height h, as in Step 2 of Section 2, and let h → ∞. This gives ν[w] ≥ αB·μ̂[w] for all words w of keys. So μ̂ is absolutely continuous with respect to ν. Both are ergodic, so they are equal.

*Reversal.* Reverse a sequence with its columns. The run that starts at a cut of the reversed sequence is the one that ended there, and it has the other letter than the run that started there. So every digit of the column is replaced by the other one. With this rule the reversal of μ̂ is ergodic, fixed and has the mean letter λ. It remains to show that it gives s positive mass, that is, that the cuts with column 0^∞ and the letter 2 before them have positive frequency in K. Let m₀ be a cut with key s and m = P²(m₀). These cuts m have positive frequency. C(m) = 1^∞, and K_m = 1 is the letter of run number P(m₀), which is odd. So m − 1 has the column 0^∞, since crossing a 1 is a bijection of columns that takes C(0) = 0^∞ to C(1) = 1^∞. The length of run number P(m₀) is the letter K_{P(m₀)}, the last one of run m₀, which is odd, so it is 1. So the letter before the cut m − 1 is 2. ∎

*Proof of Theorem 4.* We have Σa_n = Σu_n·Σb_m, so Σu_n = ∞, and Σf_k = 1, u_n ≤ 1 as in Section 3. Choose a height n ≤ L with probability proportional to a_n, and then a uniform cut of W_n. **[Law: this mixture of levels, not a uniform place of a beginning of K.]** The probability of the key t is Σ_m λ^{−m}B_m(t)Σ_{n≤L−m}u_n / Σ_{n≤L}a_n. As Σ_{n≤L−m}u_n/Σ_{n≤L}u_n → 1 for fixed m, it tends to Q_t, again without loss of mass. As in Step 2 of Section 2 the shares of all words converge, to a law μ̂ with μ̂(s) = 1/B. Going up as in Step 3, the first age has the limit law b_m/B, and the further steps are independent with the law f.

*Ergodicity.* Let x have key s at the origin. By the last sentence the origin lies in copies of W_{S_j}, j ≥ 1, where S_j is a sum of j independent steps with law f. As in Step 3, the conditional mean of the indicator of w given the invariant events is almost surely the limit of the share of w in W_{S_j}. This share is a function of the number S_j alone. So the limit does not change if finitely many of the steps are permuted, and by the Hewitt–Savage zero–one law it is constant. Almost every place lies in a copy of some W_h, whose first cut has key s. So the constants hold on almost every orbit, and μ̂ is ergodic. So is its image μ without the keys. Every word of K has positive mass as in Step 5 of Section 2.

*The set G.* Let m_n be the distribution of the words over {1,2} in W_n. The mixtures of the m_n, n ≤ L, with weights a_n tend to μ. Consider the distribution of the random law m_n, if n ≤ L is chosen with weight a_n. Every limit of it, as L → ∞, is carried by shift-invariant laws and has the mean μ. As μ is ergodic, it is an extreme point, so the limit is concentrated on μ. So for every word w and ε > 0 the heights n at which the share of w in W_n differs from μ[w] by more than ε have the weight 0 in the sense of the theorem. Let E_k be the set of heights that are bad in this sense for one of the first k words with ε = 1/k. These sets increase. Choose L₁ < L₂ < … such that E_k has a share below 1/k of the weight in [0,L] for all L ≥ L_k, and let G be the complement of the union of the sets E_k ∩ [L_k, L_{k+1}). Then G has the full weight, and the shares of all words in W_n tend to their μ-measures as n → ∞ in G. Step 4 of Section 2, with μ in place of μ̂, gives the statement for M. ∎

## 5. Proofs of Theorems 5 and 7

Call a word v of K *forcing* if all its occurrences in K have the same column at their first letter. As the column before a letter and the one after it determine each other, every word of K that contains a forcing word is forcing.

*Proof of Theorem 5.* (1) *Long beginnings are forcing.* Steps 1 and 2 of Section 3 do not use (G). At every occurrence of a long beginning the second letter has the column 1^∞, so the first letter, a 1, has the column 0^∞.

(2) *K is recurrent.* If m ≥ 2 has the column 1^∞, then P(m), P²(m), … have it too, with the next letter 2. So by [PR, Theorem 2] every beginning of K occurs infinitely often. Hence the words of X_K are the words of K.

(3) *Expansions.* Let v be forcing, and let V be a word of K that consists of complete runs with the lengths v and one more letter at each end. At each place of V in K, the word v stands one row higher, at a cut with a fixed column. So the first of these runs starts at a cut with a fixed column, and V is forcing.

(4) Let W be the set of all x in X_K that contain no forcing word. It is closed and shift-invariant. By (3) ΔW ⊆ W.

(5) *W is not empty.* Otherwise, by compactness, there is an L such that every word of X_K of length L contains a forcing word. By (2) these are all words of K of length L. So all of them are forcing, and each occurs at places of one parity only. Then K is morphic [PL, Theorem A], against the hypothesis. (If K is morphic, every long word is forcing and W is empty, so this proof needs the hypothesis.)

(6) Let Y be the intersection of the sets ΔⁿW, n ≥ 0. It is a decreasing intersection of nonempty compact sets, so it is not empty, and ΔY = Y. By (1) no long beginning of K occurs in Y, and by (2) Y ≠ X_K. If some long beginning occurred in K with bounded gaps, it would occur in every element of X_K, also in Y. ∎

*Proof of Corollary 6.* Let K be recurrent, and suppose that K misses a smooth word. By [TP, remark on cut 1] some cut m ≥ 2 has the column 1^∞. If K were not morphic, Theorem 5 would give a set Y as excluded. ∎

*Proof of Theorem 7.* Let V_n and T_n be the numbers of cuts with key t among the descendants after n steps of a cut with key s and t.

*The series.* Σ_n λ^{−n}V_n = Σ_i Σ_{n: N_n ≥ i} λ^{−n}, over the cuts i ≥ 1 with key t. By the two bounds for N_n the inner sum lies between two positive constants times 1/i. Let H_j count the paths from s to a first visit to t at step j (only H₀ = 1, if t = s). First visits have disjoint sets of descendants. So Σ_{j≤J} H_jc′λ^{n−j} ≤ N_n ≤ Cλⁿ for large n, and 0 < Σ_j H_jλ^{−j} < ∞. The power series of V is the product of those of H and T. So the reciprocal sum is infinite if and only if Σ_n T_nλ^{−n} = ∞. As t occurs at a finite step below cut 1, T_n ≤ C″λⁿ. So for 0 < x < 1/λ we have ΣT_nxⁿ = 1/(1 − ΣF_n(t)xⁿ). Let x → 1/λ: ΣF_n(t)λ^{−n} ≤ 1, with equality if and only if ΣT_nλ^{−n} = ∞.

*Growth.* T_{m+n} ≥ T_mT_n, and T_n > 0 for all large multiples n of δ. So T_n^{1/n} converges along these multiples to its supremum. The limit is at most λ, and at least λ if the series diverges. So T_n ≤ λⁿ always, and T_n = λ^{n−o(n)} on the multiples of δ.

*Sequences.* Take a cut of key t in τⁿ(t) that is neither the first nor the last one, and repeat this choice of a descendant for ever. The tiles τ^{kn}(t) are then nested around the chosen place, with at least one more letter on each side at each repetition. Their limit is a sequence x in X_K with Δⁿx = x. The places of the origin in its runs, for x, Δx, …, Δ^{n−1}x, together with the key t determine the path. So different choices give different x.

*Smaller periods.* Suppose that x has the smaller period e, which divides n. The column at the origin is read off from the sequences below x, following first children, so it has the period e too. So the cut e steps above the origin on the path also has key t, and the path repeats a path of e steps from t to t. There are at most T_e ≤ λ^e such paths. So at least T_n − 2 − nλ^{n/2} of the sequences have least period n. ∎

## 6. Numbers for tight ages, and a control

**How rare the seed would be.** The key s occurs at a cut m ≥ 2 if and only if the column 0^∞ occurs at a cut b ≥ 1; if m is such a cut, b = P(m) − 1 is one [PR, Proposition 3.1]. *(Computer-assisted.)* By [PR, Theorem 4′] no cut b with 1 ≤ b ≤ 99,012,092,369 has the column 0^∞, and P⁶⁰(2) = 72,214,051,912 [PR, Section 4.3]. So m > P⁵⁹(2), and F_k = 0 for 2 ≤ k ≤ 59. Hence:

- In case (B), by (3.4), p = lim U_n/λⁿ ≤ 1/(1/λ + 60(1 − 1/λ)) ≤ 0.0484, for λ = 3/2 and for all λ in the range of Section 1.
- For 1 ≤ m ≤ 59 the only cut with key s in W_m is the first one, so B_m = N_m − N_{m−1}. If the ages are tight, the cuts with key s have the frequency 1/B. With the exact N_m for m ≤ 40 and P(x) − x ≥ (2499/5000)x − 184 for the steps 41 to 59 [PR, Lemma 4.2], Σ_{m≤59} b_m > 39.7. So **the seed has frequency at most 0.0252**.

The inputs are the scan and the lemma of [PR], the range of λ from [DB], and `code/check.py`. This does not exclude tight ages. For that it is enough to show that no cut b ≥ 1 has the column 0^∞, that is, that no beginning of K is infinitely regular in the sense of Della Corte. This is contained in his Conjecture 1 [DC]. With it, (A) holds whenever K misses a smooth word, also without (G).

**Which lengths the proof can use.** *(Computer-assisted.)* The cut b = 79,161,021,730 has a column that begins with exactly 40 zeros [PR, scan result in Section 4.3, item 2]. Crossing the letter 1 after the cut P(b) turns the remaining 39 zeros into ones and the next digit into 0. So the column of the cut P(P(b) + 1) begins with exactly 38 ones, and the next letter is 2. It is not the column of the seed. So E₀ ≥ 39 in Step 1 of Section 3, whichever word is missing, and L₀ > H₃₈ = 19,400,955.

**A control: the letters 1 and 3.** For the sequence 1, 3, 3, 3, 1, 1, 1, 3, 3, 3, 1, 3, … over {1,3} all letters are odd, so the parity of the cut determines the column and there are four keys. Here s = (3, odd), F₁ = 2, F₃ = 1 and all other F_k are 0, so 2/λ + 1/λ³ = 1, λ = 2.205569…. By direct computation the ages are tight, all words have positive frequencies, the seed has frequency 0.4147, and the letter 3 has the density (λ − 1)/2 = 0.6028. So an argument against (B) must use something that fails for {1,3}, for instance that columns over {1,2} carry more than one parity. The sequence over {1,3} was studied by Baake and Sing [BS].

**The check.** `code/check.py` also tests (2.1) in finite systems made from K: keep the first 3, 5 or 7 digits of the columns and fill in the missing digit by 1. These systems agree with K for the first steps only and say nothing about its λ.

## 7. What is not proved

- Whether K contains every smooth word, whether Σ_n Pⁿ(2)λ^{−n} diverges, whether (G) holds, whether any long beginning of K has a positive frequency, whether the ages are tight, whether K is morphic, whether a set Y as in Theorem 5 is possible, and which of (A) and (B) holds if K misses a word.
- That the density of 2 is 1/2. If the ages are tight, or under the hypotheses of the Proposition, it exists and is λ − 1, which is only known to lie within 0.000025 of 1/2. Otherwise nothing follows here.
- Uniform frequencies: all frequencies here are taken along beginnings of K. How long "sufficiently long" is: we know no bound for E₀ in Section 3, and so none for L₀.

## References

Links lead to other notes in this repository.

- [BFL] J. Paglino, *Regular biased fixed laws of the run-length derivative: a one-type criterion, and a three-edge lemma*, [measures/biased-fixed-laws](../../measures/biased-fixed-laws/NOTE.md), version 2. Theorem 1(a).
- [BS] M. Baake, B. Sing, *Kolakoski-(3,1) is a (deformed) model set*, Canad. Math. Bull. 47 (2004), 168–190; arXiv:math/0206098. Not opened for this note.
- [DB] J. Paglino, *The frequency of 2s in the Kolakoski sequence lies in [0.499975, 0.500025]*, [density/density-bound](../../density/density-bound/NOTE.md). Theorem B.
- [DC] A. Della Corte, *Kolakoski sequence: links between recurrence, symmetry and limit density*, Open J. Discrete Appl. Math. 4 (2021), 29–44; arXiv:2002.08306.
- [De] F. M. Dekking, *What is the long range order in the Kolakoski sequence?*, in: The Mathematics of Long-Range Aperiodic Order, Kluwer, 1997, 115–125.
- [DZ] J. Paglino, *A zero-one law for opposite-parity repeats, and Dekking's conjecture*, [structure/dekking-zero-one](../../structure/dekking-zero-one/NOTE.md), version 6.4. Theorems 28, 29(b).
- [EFP] P. Erdős, W. Feller, H. Pollard, *A property of power series with positive coefficients*, Bull. Amer. Math. Soc. 55 (1949), 201–204. Not opened for this note.
- [Fe] S. Ferenczi, *Substitution dynamical systems on infinite alphabets*, Ann. Inst. Fourier 56 (2006), 2315–2343. Not opened for this note.
- [LL] J. Paglino, *Limit laws of the Kolakoski sequence and its minimal subsystems*, [structure/limit-laws](../../structure/limit-laws/NOTE.md). Theorem 3.
- [PL] J. Paglino, *Parity lock is equivalent to morphicity for the Kolakoski word*, [structure/parity-lock-morphicity](../../structure/parity-lock-morphicity/NOTE.md). Theorem A.
- [PR] J. Paglino, *Exact prefix returns of the Kolakoski word*, [returns/prefix-returns](../prefix-returns/NOTE.md), version 2. Theorems 2 and 4′, Proposition 3.1, Lemma 4.2, the scan result in Section 4.3, Section 6.
- [TP] J. Paglino, *Reading the Kolakoski sequence from right to left: forced letters, and at most three predecessors*, [structure/three-predecessors](../../structure/three-predecessors/NOTE.md), version 4. Remark on cut 1 in Section 1.2.
- [VJ] D. Vere-Jones, *Geometric ergodicity in denumerable Markov chains*, Quart. J. Math. Oxford 13 (1962), 7–28; *Ergodic properties of nonnegative matrices I*, Pacific J. Math. 22 (1967), 361–386. Not opened for this note.
