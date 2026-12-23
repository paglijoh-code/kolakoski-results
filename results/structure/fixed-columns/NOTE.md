# Which columns does a word fix? Almost every word fixes none, and what one word with a positive share would imply

**Author:** Johnny Paglino

**Abstract.** For almost every long word of 1s and 2s, repeated run-length expansion sooner or later reaches an odd length, whatever choices are made. To expand a word, turn each letter into a run of that length; runs alternate, and the first letter is chosen freely. An infinite list of these choices is a *column*. A word *fixes* a column if it and all its expansions along the column have even length. (1) The share of the 2^N words of length N that fix some column tends to 0. (2) Whether some word fixes a positive share of columns is open. If so, the largest share fixed by words with 4j + 2 ones and as many twos stays below 1/2 but tends to 1/2; if not, it is 0. (3) No word of length at most 8 fixes a column (finite check). Nothing follows for the frequency of 2s in the Kolakoski sequence.

**Status.** Proved here by hand, except Theorem E, which is a finite computation; Theorem A(a) and Theorem B(c) use theorems of our earlier public notes ([RE, Theorem F] and [GS, Corollary 3.1]). Read in full by one independent blind AI referee, who found no gap; the repairs to credit and wording are applied and were not read again.

Lemmas 5, 6, 8 and 9, Theorem C, Theorem D and Proposition F(a) were supplied, with proofs, by an outside AI tool. These proofs and that of Theorem B(a), (b) had been read before by independent AI readers. The blind referee rebuilt every proof, compared the cited theorems of our earlier notes and of [KSS], [DG] and [AE] with their sources, and tested the statements with a separate program. The two-step rule (4) in Lemma 3 is Lemma 8 of [SR], and its iteration is a step in the proof of [SR, Theorem 3]; the strict inequality is added here.

**Disclosure.** This result was discovered with AI research tools, directed by the author.

---

## 1. Setting and results

**Words and columns.** Letters are 1 and 2, and c̄ = 3 − c. A *word* is a finite nonempty string of letters. For a word V let |V| be its length and χ(V) the sum of its letters. For a letter c let I_c(V) be the word whose run lengths are the letters of V, whose first letter is c, and whose letters alternate from run to run. For example, I₂(12) = 211. So |I_c(V)| = χ(V).

A *column* is an infinite sequence s = s₁s₂s₃… of letters, called its digits. For a word V and a column s put

W₀ = V, W_m = I_{s_m}(W_{m−1}), L_m = |W_m|.  (1)

L₀ = |V| and L₁ = χ(V) do not depend on s, and L_{m+1} = χ(W_m) is determined by s₁, …, s_m.

**Crossing.** The maps g₁, g₂ on columns are defined by

g_c(a u) = ā · g_a^c(u)  (first digit a, remaining digits u).  (2)

Here g_a^c is the map g_a applied c times.

The first n digits of g_c(s) depend only on the first n digits of s, so (2) also defines permutations of the 2ⁿ strings of n digits. *Crossing* V = v₁v₂…v_r means applying g_{v₁} first, then g_{v₂}, and so on: g_V = g_{v_r}⋯g_{v₁}. Products of maps act from right to left. So g_{VV′} = g_{V′}g_V. The meaning is this. Let a sequence contain V, and expand the whole sequence again and again; write each expansion as a row below the one before. A *cut* is a place between two letters. It has a corresponding cut in every row below. If the letters to the right of the cut before V are s₁, s₂, … in the rows below, then the letters to the right of the cut after V are the digits of g_V(s) [TA, §1]. So V fixes s if and only if the two cuts have the same column. For the Kolakoski sequence K, which is its own expansion, Della Corte conjectures that two different cuts never have the same column (Section 9). By (2), crossing V from a u changes the first digit |V| times, and the tail u crosses v₁ letters a, then v₂ letters ā, and so on. So

g_V(a u) = a′ · g_{I_a(V)}(u), with a′ = a if |V| is even and a′ = ā if |V| is odd.  (3)

By repetition, crossing V changes the digit s_{m+1} if and only if L_m is odd. In particular **V fixes s if and only if all lengths L₀, L₁, L₂, … are even**, and then g_V acts below the prefix s₁…s_m as g_{W_m}. Words of odd length fix no column.

**Shares.** Logarithms are natural. μ is the law under which the digits are independent and fair. Every map g_c permutes the strings of n digits, for each n, so it preserves μ. Fix(g) is the set of columns fixed by g. Let fix_n(V) be the share of the 2ⁿ strings of n digits that V fixes, and

f(V) = μ(Fix(g_V)) = lim_n fix_n(V).

fix_n(V) does not increase in n. *Law:* all columns here are fair, and words are either given or counted equally. Columns weighted by the lengths of the expansions, as in [SR], obey another law, and no statement below is about it.

> **(E)** f(V) = 0 for every word V.

Whether (E) holds is open. We do not know a word that fixes any infinite column.

**Results.**

> **Theorem A (almost every word).** Let V be uniform among the 2^N words of length N, N even.
> (a) For every n, the probability that V fixes some string of n digits tends, as N → ∞, to a number p_n = 1/(n + log n + O(1)). Hence the probability that V fixes some infinite column tends to 0.
> (b) For N ≥ 2 the mean of f(V) is at most 10·(log N/N)^{1/2}. So for δ > 0 the share of words with f(V) ≥ δ is at most 10·δ^{−1}(log N/N)^{1/2}.

For columns u the *orbit graph* of u has as vertices the images of u under the group G generated by g₁ and g₂, and arrows z → g₁z, z → g₂z. There is a directed path from z to z′ if and only if z′ = z or z′ = g_V(z) for a word V.

> **Theorem B (one word decides for all).**
> (a) If (E) holds, then for almost every u the orbit graph of u has no directed cycle.
> (b) If (E) fails, then for almost every u the orbit graph of u is strongly connected: every vertex can be reached from every other one.
> (c) If (E) fails, then for every measurable set A of columns and every ε > 0 there is a word V with μ(Fix(g_V) Δ A) < ε. In particular the numbers f(V) are dense in [0,1].

> **Theorem C (zero or one half).** Let a_j be the largest value of f(V) among the words V with exactly 4j + 2 letters 1 and 4j + 2 letters 2. Exactly one of the following holds.
> (i) (E) holds, and a_j = 0 for all j ≥ 0.
> (ii) (E) fails, a_j < 1/2 for every j, and a_j → 1/2.

So (E) follows if there are η > 0 and infinitely many j with a_j ≤ 1/2 − η. **By the theorem this uniform deficit is equivalent to (E).** It is (E) in other words, not a weaker target. What Theorem C does show is that the strict inequality a_j < 1/2, which has a short proof (Lemma 3), cannot be made uniform in j without proving (E).

> **Theorem D (a test on palindromes).** Write rev(R) for the reversal of R. If (E) holds, f((R 2 rev(R))²) = 0 for every word R. If (E) fails, then
> max{ f((R 2 rev(R))²) : |R| = 2j } → 1 as j → ∞.

A finite word is *smooth* if it is a factor of a two-sided sequence over {1,2} whose run lengths can be taken again and again without leaving the alphabet.

> **Theorem E (single words; computation).**
> (a) No word of length at most 8 fixes a string of 13 digits. So such words fix no column.
> (b) No smooth word of length at most 14 fixes a string of 18 digits. This is contained in [MR, §4.2].
> (c) Of the 1024 words of length 10, all but 30 fix no string of 21 digits. The other 30 are the rotations of 1111212122, 1111221212 and 1112111222. Each of them still fixes some string of 21 digits.

We do not know whether the 30 words in (c) fix an infinite column.

> **Proposition F (what a proof must use).** Let x = g₁^{−1}g₂, y = g₂g₁^{−1} and r = (xy^{−1}x)².
> (a) r fixes every column that begins with 1 and moves every column that begins with 2. So r, a product of crossings some of which go backwards, fixes exactly half of the columns. Its signed letter sum is 2, a positive number.
> (b) For every n there are words that fix all strings of n digits, and words that act on all strings of n digits as r.

So (E) is false for signed words, even for those with positive signed letter sum. By (b), for each fixed n some words have fix_n(V) = 1. So one fixed number n of digits is not enough to prove (E) for all words.

## 2. Tools

**Lemma 1 (survival tree).** Let |V| be even, and let Z_m be the number of strings s₁…s_m for which L₀, …, L_m are all even. Then Z₀ = 1, each string counted in Z_m has two or no extensions counted in Z_{m+1}, and fix_n(V) = Z_{n−1}/2^{n−1} for n ≥ 1. V fixes no column if and only if Z_m = 0 for some m.

*Proof.* L_{m+1} = χ(W_m) is the same for both values of s_{m+1}. A string of n digits is fixed if and only if L₀, …, L_{n−1} are even, and this depends only on its first n − 1 digits. If Z_m ≥ 1 for all m, then the fixed strings form an infinite tree with finite branching, so it has an infinite path (König), and this is a fixed column. ∎

**Lemma 2 (symmetries).** (a) V and its cyclic rotations have the same numbers fix_n and f. (b) The same holds for V and rev(V): if J exchanges the letters 1 and 2 in all digits, then g_{rev(V)} = J g_V^{−1} J, so Fix(g_{rev(V)}) = J(Fix(g_V)).

*Proof.* (a) g_{v₂…v_rv₁} = g_{v₁}g_Vg_{v₁}^{−1}, and g_{v₁} permutes the strings of n digits. (b) First J g_c J = g_c^{−1}. This holds on 0 digits. If it holds on n − 1 digits, then by (2)

J g_c J(a u) = J(a · g_{ā}^c(Ju)) = ā · g_{ā}^{−c}(u) = g_c^{−1}(a u),

where the last step is (2) solved for the argument. Now g_V^{−1} = g_{v₁}^{−1}⋯g_{v_r}^{−1}, so J g_V^{−1} J = g_{v₁}⋯g_{v_r} = g_{rev(V)}. ∎

Let v₂(m) be the exponent of 2 in m.

**Lemma 3 (halving; after [SR, Lemma 8 and Theorem 3]).** Let |V| be even and k = v₂(χ(V)). If k = 0, then V fixes no column. If k ≥ 1, then f(V) < 1 − 2^{−k}.

*Proof.* L₁ = χ(V), which gives the case k = 0. Let k ≥ 1.

*One step.* Let i ≥ 1, fix all digits except s_i, and let L_i be even. L_i does not depend on s_i. The two words W_i for s_i = 1, 2 are complementary: they differ in every place. So in the two words W_{i+1}, with the same first letter s_{i+1}, the runs number l have the same letter, and their lengths add up to 3. Hence the two values of L_{i+2} = χ(W_{i+1}) add up to 3 times the sum of an alternating string of L_i letters:

L_{i+2} + L′_{i+2} = 9L_i/2.  (4)

The right side has exponent v₂(L_i) − 1. So for at least one of the two values of s_i, v₂(L_{i+2}) ≤ v₂(L_i) − 1.

*Iteration.* Start with i = 1 and use the digit pairs (s₁,s₂), (s₃,s₄), …, as long as the length is even. With probability at least 1/2 for each pair, given the past, the exponent falls by at least 1. So with probability at least 2^{−k} one of L₁, L₃, …, L_{2k+1} is odd. This gives f(V) ≤ 1 − 2^{−k}.

*Strictness.* If no string s₁…s_{2k} has L₀, …, L_{2k+1} all even, then f(V) = 0. Otherwise take such a string. Below it g_V acts as g_{W_{2k}}, and W_{2k} has even length and even letter sum. By what was proved, a positive share of the columns that begin with this string is not fixed, although L₁, L₃, …, L_{2k+1} are even. ∎

*Consequences.* f(V) < 1 for every word V. Below every prefix that it fixes, V acts as a word W_m. So no word fixes all columns that begin with a given string, and Fix(g_V) is a closed set without interior points. For a map computed by a finite automaton such a fixed set always has measure 0 [KSS, Theorem 4.2]. This theorem does not apply here. Along a fixed column the lengths are even, so at least 2; L_{m+1} = χ(W_m) ≥ L_m with equality only for W_m = 1…1, and then W_{m+1} contains a 2. So χ(W_m) = L_{m+1} → ∞. As χ(W) depends only on the map g_W [GS, Lemma 0.1], infinitely many different maps occur below the prefixes of a fixed column.

**Distance.** For maps g, h in G let d(g,h) = μ{u : g(u) ≠ h(u)} and d(g) = d(g,1), where 1 is the identity. All maps in G preserve μ. So d(kg,kh) = d(gk,hk) = d(g,h), d(g^{−1},h^{−1}) = d(g,h), and the triangle inequality holds. For a word V, d(g_V) = 1 − f(V). A product of maps fixes every column that all its factors fix, however often each factor occurs.

**Signed words.** A signed word is a string of letters with signs ±; a letter c with sign − stands for g_c^{−1}. Its *counts* are the pair (number of 1s, number of 2s), where letters with sign − count negatively. Its signed letter sum is (first count) + 2·(second count). Its signed length is the sum of the two counts. Each g_c^{±1} changes the first digit, and by (2) it changes the second digit if and only if c = 1. So:

- (P) a signed word changes the first digit of every column if its signed length is odd, and of none if it is even; it changes the second digit of every column if its signed letter sum is odd, and of none if it is even.

**Four maps.** Write A = g₁ and B = g₂. If g ∈ G fixes the first digit of every column, write g = (g′,g″) when g(1u) = 1g′(u) and g(2u) = 2g″(u). By (2), A(1u) = 2A(u), A(2u) = 1B(u), B(1u) = 2A²(u), B(2u) = 1B²(u). Put

s = AB^{−1}A, x = A^{−1}B, y = BA^{−1}.

Direct substitution gives

- s changes the first digit and nothing else, so s² = 1; x = (A,B); y = (B,A);
- B = sx², because s = Ax^{−1} gives A = sx and B = Ax; y = sxs; JxJ = AB^{−1} = y^{−1} = sx^{−1}s by Lemma 2.

*Proof of Proposition F(a).* xy^{−1}x = (AB^{−1}A, BA^{−1}B) = (s,q) with q = BA^{−1}B. So r = (s²,q²) = (1,q²). By substitution q(1u) = 2A³(u) and q(2u) = 1B³(u), so q² = (B³A³, A³B³). Each of these two maps is given by a word with 6 letters and letter sum 9. By (P) it changes the second digit of every column. So q² moves every column, and r moves every column that begins with 2, in the fourth digit. The counts of x and y are both (−1,1), so those of r are (−2,2), and the signed letter sum is 2. ∎

*Proof of Proposition F(b).* On strings of n digits, G acts as a finite group G_n. In a finite group g^{−1} is a power g^m with m ≥ 1, so every element of G_n is given by a word. Explicitly, 1^{2^k} fixes all strings of 2k digits, since the order of every element of G_{2k} divides 2^k [MC, Lemma 2]. ∎

## 3. Almost every word: proof of Theorem A

Let n ≥ 1, let G_n be the group of permutations of the 2ⁿ strings generated by g₁ and g₂, and H_n the subgroup of the elements that fix the first digit. It has index 2, and by (P) a signed word gives an element of H_n if and only if its signed length is even. Every element of G_n has order a power of 2: g² fixes the first digit and acts on each half as an element of G_{n−1}, so induction applies.

**Lemma 4.** If V is uniform among the words of length N, then for even N → ∞ the law of g_V on n digits tends to the uniform law on H_n.

*Proof.* Let e ≥ 2 be a power of 2 with A^e = B^e = 1 on n digits. In a signed word replace each letter with sign − by e − 1 letters with sign +. This does not change the map on n digits and changes the signed length by a multiple of e. So every element of H_n is given by a word of even length, and the identity s² = (AB^{−1}A)² is given by a word of some length ℓ ≡ 2 mod e. The identity is also given by 1^e. As e is a power of 2, gcd(ℓ,e) = 2. So the identity is given by words of every sufficiently large even length, and hence so is each element of H_n. As H_n is finite, there is one even N₀ such that words of length N₀ give all elements of H_n. So blocks of N₀ fair letters define a random walk on H_n that reaches every element from every element in one step with positive probability. The uniform law is invariant. By the convergence theorem for finite Markov chains the law of g_V tends to it, for N a multiple of N₀. Between two multiples of N₀ an even number of further letters permutes H_n, which does not increase the distance from the uniform law. ∎

*Proof of Theorem A(a).* Let F_n(g) be the number of strings of n digits fixed by g ∈ G_n. By Lemma 4 the probability that V fixes a string of n digits tends to p_n = Pr(F_n > 0 | H_n), g uniform in H_n. The elements outside H_n fix nothing, so p_n = 2Pr(F_n > 0) for g uniform in G_n. By [RE, Theorem F], 1/Pr(F_n > 0) = 2n + 2 log n + O(1). So p_n = 1/(n + log n + O(1)). (In [RE] the digits 1, 2 are written 0, 1, and the two letter maps are our A and B.) A word that fixes a column fixes a string of n digits for every n. So the upper limit of the probability in question is at most p_n for every n, and p_n → 0. ∎

The limit N → ∞ is taken first, with n fixed. The proof gives no rate in N and says nothing about any given word.

*Proof of Theorem A(b).* Let N = 2k, and K = 2^{n−1}. The maps x and y fix the first digit.

*Step 1: transitivity.* G_n permutes the strings of n digits transitively, and ⟨x, x^{−1}yx⟩ = ⟨x,y⟩ is transitive on the K strings with a given first digit. For n = 1 this is clear. Let it hold for n − 1. The second components of x and y, and also their first components, are A and B in some order, and they generate G_{n−1} on n − 1 digits. So ⟨x,y⟩ is transitive on each half, and A exchanges the halves.

*Step 2: a mean as a trace.* Let G_n act on real functions on the strings by (gφ)(z) = φ(g^{−1}z), and put M = ½(A + B) as an operator. The mean over all V of the operators g_V is M^N, and the trace of g is F_n(g). So the mean of fix_n(V) is 2^{−n} tr M^N.

*Step 3: a spectral gap.* Let 𝓔 be the space spanned by the constant 1 and the sign ε of the first digit. M fixes 1 and sends ε to −ε. As A and B are orthogonal and map 𝓔 to itself, M maps the orthogonal complement 𝓔^⊥ into itself. Let P = (M²)*M². It is the mean of the 16 operators (ab)^{−1}cd with a, b, c, d ∈ {A,B}. Among these, b^{−1}d with a = c gives x and x^{−1}, two times each. With b = d = A the pairs a ≠ c give A^{−1}xA and its inverse, one time each; and A^{−1}xA = x^{−1}yx by A = sx. For a symmetric mean P of orthogonal operators g_i with weights w_i, ⟨(1 − P)φ,φ⟩ = ½Σ w_i‖g_iφ − φ‖². So with x′ = x^{−1}yx

⟨(1 − P)φ,φ⟩ ≥ (1/16)·D(φ), D(φ) = ‖xφ − φ‖² + ‖x′φ − φ‖².

Let φ ∈ 𝓔^⊥, so φ has mean 0 on each half. Consider one half, and join z with xz and with x′z for all z. By Step 1 this graph is connected, so any two points z, z′ are joined by a path of fewer than K different edges. By the Cauchy–Schwarz inequality (φ(z) − φ(z′))² ≤ K·D_half, where D_half is the part of D(φ) that belongs to this half. As the mean is 0,

Σ_z φ(z)² = (1/2K)Σ_{z,z′}(φ(z) − φ(z′))² ≤ ½K²·D_half.

Adding both halves, D(φ) ≥ 2K^{−2}‖φ‖². So ⟨Pφ,φ⟩ ≤ (1 − 1/(8K²))‖φ‖² = (1 − 4^{−n}/2)‖φ‖², which means ‖M²φ‖ ≤ (1 − 4^{−n}/2)^{1/2}‖φ‖ on 𝓔^⊥.

*Step 4.* The trace of M^N = (M²)^k on 𝓔 is 2. On 𝓔^⊥, of dimension at most 2ⁿ, it is at most 2ⁿ(1 − 4^{−n}/2)^{k/2} ≤ 2ⁿexp(−N4^{−n}/8). So for all even N and n ≥ 1

mean of fix_n(V) ≤ 2^{1−n} + exp(−N·4^{−n}/8).  (5)

*Step 5.* Let n be the largest integer with 4ⁿ ≤ N/(4 log N). If n ≤ 0, then N < 16 log N and 10(log N/N)^{1/2} > 1, so nothing is to be proved. If n ≥ 1, then 2^{−n} < 4(log N/N)^{1/2}, and the exponential in (5) is at most N^{−1/2} ≤ 1.3·(log N/N)^{1/2}. As f ≤ fix_n, the mean of f is at most 9.3·(log N/N)^{1/2}. The second statement is Markov's inequality. ∎

The exponent 1/2 is not meant to be sharp.

## 4. If one word fails: proof of Theorem B

**Lemma 5 (density).** Let f(V) > 0. For μ-almost every column s fixed by V, f(W_m) → 1 as m → ∞.

*Proof.* If L₀, …, L_m are even, then, given the digits s₁, …, s_m, the probability of Fix(g_V) is f(W_m), by (3). By Lévy's zero–one law these conditional probabilities tend to 1 at almost every point of Fix(g_V). ∎

**Lemma 6 (inverses).** Suppose (E) fails. For each letter c and ε > 0 there is a word R with d(g_R, g_c^{−1}) < ε. Hence for every signed word, with map g, and every ε > 0 there is a word W with d(g_W,g) < ε.

*Proof.* By Lemma 5 there is a word V′ of even length with d(g_{V′}) = 1 − f(V′) < ε/2. By (3), f(V′) is the mean of f(I₁(V′)) and f(I₂(V′)). So d(g_{I_c(V′)}) ≤ 2d(g_{V′}) < ε. Now I_c(V′) begins with c and has length χ(V′) ≥ 2. Write I_c(V′) = cR. Then g_{cR} = g_Rg_c and d(g_R,g_c^{−1}) = d(g_Rg_c) < ε.

In a signed word with q letters of sign −, replace each of them by such a word R with error ε/q. By the invariance of d and the triangle inequality the total error is less than ε. The empty signed word is approximated by V′. ∎

*Proof of Theorem B(a), (b).* (a) A directed cycle through z is a word that fixes z. There are countably many words, so under (E) the set 𝒩 of columns that lie on a directed cycle has measure 0. The columns whose orbit meets 𝒩 form the union of the sets g^{−1}(𝒩), g ∈ G. This is a countable union of sets of measure 0.

(b) For c = 1, 2 and k ≥ 1 choose words R_{c,k} with d(g_{R_{c,k}},g_c^{−1}) < 2^{−k}. By the Borel–Cantelli lemma almost every column z has g_{R_{c,k}}(z) = g_c^{−1}(z) for both c and all large k. As in (a), for almost every u this holds at all z in the orbit of u. So in the orbit graph of u every arrow can be walked backwards by a directed path. The graph is connected if directions are ignored, so it is strongly connected. ∎

In (b), "z′ can be reached from z" is the whole orbit relation. In (a) it is a partial order on the orbit.

**Lemma 7 (all sets given by finitely many digits).** For every set A of columns that depends on finitely many digits there is g ∈ G with Fix(g) = A.

*Proof.* Let h = xyx^{−1}y^{−1} = (ABA^{−1}B^{−1}, BAB^{−1}A^{−1}). Both components fix the first digit. By substitution

ABA^{−1}B^{−1} = (BAB^{−2}, ABA^{−2}).

These two maps have signed length 0 and signed letter sums −1 and 1, so by (P) they change the second digit of every column. The second component of h is the inverse of the first. So h moves every column, in the fourth digit.

Let K₀ be the commutator subgroup of ⟨x,y⟩. By [GS, Corollary 3.1], if k ∈ K₀ then (k,1) and (1,k) are in K₀. As h ∈ K₀, it follows by induction that for every string v of m digits there is h_v ∈ G that acts as h on what follows v and fixes all columns that do not begin with v. Let A depend on the first m digits. The product of the h_v over all v of length m that do not belong to A has the fixed set A. ∎

*Proof of Theorem B(c).* Choose a set A′ that depends on finitely many digits with μ(AΔA′) < ε/2, then g ∈ G with Fix(g) = A′ (Lemma 7), then a word W with d(g_W,g) < ε/2 (Lemma 6). A column in exactly one of the sets Fix(g_W), Fix(g) is moved differently by g_W and g. So μ(Fix(g_W)ΔA′) ≤ d(g_W,g) < ε/2. ∎

*Remark.* That the sets Fix(g), g ∈ G, come arbitrarily close to every measurable set holds for every weakly branch group [DG, Theorem 15], and G is one [GS, Corollary 3.1]. Lemma 7 is a direct proof for G with exact sets. The new point in (c) is the step from G to words, under the failure of (E).

## 5. The transfer lemma and the alternative: proof of Theorem C

Call a word *biased to 1* if it has more letters 1 than 2, and *biased to 2* in the opposite case.

**Lemma 8 (both biases).** Suppose (E) fails. For every ε > 0 there are a word U biased to 1 and a word T biased to 2 with d(g_U) < ε and d(g_T) < ε.

*Proof.* By Lemma 5 there are V and a column s fixed by V with f(W_m) → 1. If W_m has equally many letters 1 and 2, then L_{m+1} = χ(W_m) = (3/2)L_m. This cannot hold for all large m, since a positive integer is not divisible by all powers of 2. So there are infinitely many m for which W_m is biased. Take one with m ≥ 1 and d(g_{W_{m−1}}) < ε/2. The words I₁(W_{m−1}) and I₂(W_{m−1}) are complementary, and one of them is W_m. So they have opposite biases. As in Lemma 6, both have d < ε. ∎

**Lemma 9 (transfer).** Suppose (E) fails. Let S be a signed word with counts (c,c), c ≥ 1, and let ε > 0. There are a measurable set F ⊆ Fix(g_S) with μ(F) ≥ μ(Fix(g_S)) − ε, a number κ > 0 and an n₀ such that for every n ≥ n₀ at least e^{κn} words with exactly nc letters 1 and nc letters 2 fix every column in F.

*Proof.* *A finite list.* Let c₁, …, c_q be the letters of S with sign −, and δ > 0. By Lemma 6 choose words R_i with d(g_{R_i},g_{c_i}^{−1}) < δ, and let W be the word obtained from S by putting R_i in the place of the i-th letter with sign −. Put Q_i = R_ic_i. Then d(g_W,g_S) < qδ if q ≥ 1, and g_W = g_S if q = 0. Moreover d(g_{Q_i}) = d(g_{c_i}g_{R_i}) = d(g_{R_i},g_{c_i}^{−1}) < δ. Take U and T from Lemma 8 with ε = δ. Let F be the set of the columns u ∈ Fix(g_S) with g_W(u) = g_S(u) that are fixed by all Q_i, by U and by T. Then μ(F) ≥ μ(Fix(g_S)) − (2q + 2)δ, and this is at least μ(Fix(g_S)) − ε if δ is small. Each word of the list 𝓛 = (W, Q₁, …, Q_q, U, T) fixes every column in F. So does every concatenation of words of 𝓛, however long it is.

*Counts.* Let b₁, …, b_l be the counts of the words in 𝓛, and e = (c,c). Replacing a letter c_i of sign − by R_i adds the counts of R_ic_i. So e is the counts of W minus the sum of the counts of the Q_i, an integer combination of the b_i. Next, e is a combination with *positive* rational coefficients of all b_i. Indeed (1,1) lies strictly between the directions of the counts of U and T. For a small rational t > 0 the vector e − t(b₁ + … + b_l) still lies strictly between them, so it is a combination of the counts of U and T with positive coefficients. These are rational, as the solution of two linear equations with rational coefficients. Multiply by a common denominator: there are M ≥ 1 and integers m_i ≥ 1 with Me = Σm_ib_i. For each residue j mod M write je = Σa_{ij}b_i with integers a_{ij}. Choose K₁ with a_{ij} + K₁m_i ≥ 0 for all i, j. Then for n = j + M(K₁ + k), k ≥ 0,

ne = Σ(a_{ij} + K₁m_i)b_i + k·Σm_ib_i.

So for all n ≥ n₁ there is a concatenation of words of 𝓛 with counts ne: a fixed beginning that depends on j, then k blocks, each of which contains every word of 𝓛, the i-th one m_i times.

*Many words.* In each of the k blocks put one U and one T side by side, in the order UT or TU, and keep the order of everything else. All blocks have the same length. If UT = TU, then U^{|T|}T^{|U|} = T^{|U|}U^{|T|}, and comparing the first |U||T| letters gives U^{|T|} = T^{|U|}, so U and T have proportional counts. This is false. So UT ≠ TU, and the 2^k choices give 2^k different words. As k ≥ n/M − K₁ − 1, the claim follows with any κ < (log 2)/M. ∎

The exceptional set is paid for once, whatever n is. This is why the lengths can grow while F stays the same.

*Proof of Theorem C.* If (E) holds, all a_j are 0. Suppose that (E) fails. A word with 4j + 2 letters of each kind has even length and letter sum 6(2j + 1), so f < 1/2 by Lemma 3 with k = 1. The maximum over finitely many words is also less than 1/2. For the lower bound take the signed word S = r³(s²)². The counts of r are (−2,2) and those of s² are (4,−2). So S has the counts (2,2). As s² = 1, g_S = r³. By Proposition F(a), r = (1,q²). For each n the cycle lengths of q² on n digits are powers of 2, so a string fixed by q⁶ is fixed by q². As q² moves every column in the third digit, so does q⁶. Hence Fix(g_S) is the set of all columns that begin with 1, and its measure is 1/2. Lemma 9 with n = 2j + 1 gives a_j ≥ 1/2 − ε for all large j. ∎

**Finite form.** (E) holds if and only if there are η > 0 and infinitely many j for which some n = n(j) satisfies fix_n(V) ≤ 1/2 − η for all words V with 4j + 2 letters of each kind. Indeed there are finitely many such V for each j, and fix_n(V) decreases to f(V). Here n(j) may grow with j without any restriction. This too is only a restatement of (E).

## 6. Palindromes: proof of Theorem D

If (E) holds there is nothing to prove. Suppose that (E) fails, and let δ > 0.

*Padding.* By Lemma 6 there is a word X with d(g_X,B^{−1}) < δ. The word 1X1 has the map Ag_XA, at distance less than δ from AB^{−1}A = s. So (1X1)² has d < 2δ, and its length is 2(|X| + 2). The word 2X has the map g_XB, so (2X)² has d < δ, and its length is 2(|X| + 1). The numbers |X| + 1 and |X| + 2 have no common divisor, so every sufficiently large even number is the length of a concatenation P of copies of these two words. Every such P has d(g_P) < 3δ, since it fixes every column that both words fix.

*The palindrome.* By Lemma 6 there is a word R₀ with d(g_{R₀},x^{−1}) < δ. We may assume δ < 1. Then |R₀| is even, since otherwise g_{R₀} changes every first digit and x^{−1} changes none. For every large j let R = R₀P with |P| = 2j − |R₀|. Then |R| = 2j and d(g_R,x^{−1}) < 4δ. By Lemma 2(b), g_{rev(R)} = Jg_R^{−1}J. J preserves μ, so this map is within 4δ of JxJ = sx^{−1}s. So the map of R 2 rev(R), which is g_{rev(R)}·B·g_R, is within 8δ of

sx^{−1}s · sx² · x^{−1} = s.

The map of (R 2 rev(R))² is within 16δ of s² = 1. So f((R 2 rev(R))²) > 1 − 16δ for all large j. ∎

So (E) also follows if these maxima stay away from 1 for infinitely many j; again this is equivalent to (E). The words (R 2 rev(R))² are in general not smooth.

## 7. Single words

**Theorem E.** By Lemma 1, V fixes no string of n digits if and only if Z_{n−1} = 0. `code/check.py` computes the numbers Z_m for all words in question by expanding them explicitly. The table gives, for each even length, the least n such that no word of this length fixes a string of n digits.

| length | 2 | 4 | 6 | 8 | 10 | 12 | 14 |
|---|---|---|---|---|---|---|---|
| all words | 4 | 7 | 5 | 13 | – | – | – |
| smooth words | 4 | 6 | 5 | 8 | 18 | 7 | 17 |

For the words of length at most 8 the program also computes the permutation of all 2¹³ strings and finds no fixed string. The smooth words were treated in [MR, §4.2]: the table there gives the largest J for which L₀, …, L_J are all even for some column, and our number is J + 2. In [MR, §4.3] four smooth words of length 16 are found that still fix strings of 31 digits.

This method stops early. A word that still fixes some strings of 21 digits may lose them all later, or never. The search cannot show that a word fixes a column.

## 8. Controls over other alphabets

Over {1,b} the maps g₁, g_b are defined by (2) with c, a ∈ {1,b}, and ā the other letter.

**{1,3}: (E) is false.** χ(V) ≡ |V| mod 2 for every word. So every word of even length keeps all lengths L_m even and fixes every column. The proofs above use an odd letter sum: in (4) the right side becomes 8L_i, and no power of 2 is lost.

**{1,8}: almost every word fixes no column, but some words fix one.** In this case (4) reads 81L_i/2, and Lemma 3 holds with the same proof. Theorem A(a) holds too. Now g₁ = sx and g₈ = sx⁸ with x = (g₁,g₈) [MC, §4], and x⁷ = g₁^{−1}g₈. On n digits the order of x is a power of 2, and 7 is odd. So x is there a power (g₁^{−1}g₈)^m, and s = g₁x^{−1} is given by a signed word of signed length 1. So Lemma 4 holds with the same proof. By [MC, Theorem 2] a tree automorphism conjugates the closures of the two groups, so on n digits it conjugates the group for {1,8} onto G_n. This does not change the numbers of fixed strings, so the limits p_n are the same. Theorem A(b) holds too, with the same constant: in Step 3 the maps x and x′ are replaced by x⁷ and x^{−1}y⁷x, where y = sxs, which generate the same group on n digits. Yet over {1,8} the words 1⁸ and 8⁸ fix the column 1 8 1 8 … [TA, Theorem 1(c)]. **So Theorem A is no evidence that every word over {1,2} fixes no column.** Whether some word over {1,8} fixes a set of positive measure is open. Lemmas 5, 6, 8 and Theorem B(a), (b) hold over {1,8} with the same proofs. The proof of Theorem C does not carry over, since there g₁g₈^{−1}g₁ is not an involution.

## 9. What is open, and what does not follow

- **(E) is open.** So is the stronger statement that no word fixes any infinite column.
- Theorem A counts all words of length N equally. The smooth words are a vanishing share of them, so Theorem A says nothing about smooth words. Lemma 9 leaves the smooth words, since it concatenates blocks freely. So Theorem C has no counterpart for them here.
- **For the Kolakoski sequence K nothing follows.** If two cuts of K have equal columns, then the factor between them fixes this column. Della Corte conjectures that this never happens [DC, Conjecture 1]. The columns of K are countably many, a set of measure 0, and (E) is silent about sets of measure 0. In particular neither (E) nor its failure is known to imply anything about the frequency of 2s in K, about its existence, or about Dekking's conjecture that every smooth word occurs in K.

## 10. Prior work

The maps (2) were introduced, for all alphabets, by Shen [Sh], who believes that they go back to Chvátal. The group and its finite quotients are studied by MacAulay [Mac]; he looks at the longest cycles of single elements, not at fixed strings. The rule J g_c J = g_c^{−1} in Lemma 2(b) is in the proof of [GS, Theorem 3.2] and in [TA, §6]. That columns are histories of parities is due to Della Corte [DC]. Formula (4) is [SR, Lemma 8], and the bound f(V) ≤ 1 − 2^{−k} is a step in the proof of [SR, Theorem 3]; the rule behind both rests on [Mac], see [SR]. The strict inequality in Lemma 3, which gives a_j < 1/2, is new here. The map r and x = (A,B), y = (B,A) are from [GS, §§0, 1]. That no smooth word of length at most 15 fixes a column is [MR, Theorem 2(b)]. Theorem A(a) combines the exact law of the uniform element [RE, Theorem F] with the convergence of a random walk on a finite group. The share of the elements of a group acting on a rooted tree that fix some infinite path is called its fixed-point proportion. That it is 0 is known for transitive iterated wreath products [AV, Corollary 2.6] and for super strongly fractal groups [FR, Theorem 1]; we did not check whether the second theorem covers our group. These results concern random group elements. Theorem A concerns random words in the two generators without inverses. Orbits of semigroups generated by finite automata are studied in [DFRW]; the maps g₁, g₂ are not given by finite automata. The path argument in Theorem A(b) is standard. For finite automata a fixed set without interior has measure 0 [KSS, Theorem 4.2]; for groups on rooted trees in general this can fail: Abért and Elek [AE, Theorem 1], after Bergeron and Gaboriau (not opened), construct faithful actions of free groups in which nontrivial elements fix sets of positive measure. The approximation of measurable sets by the sets Fix(g) is due to Dudko and Grigorchuk [DG, Theorem 15] for all weakly branch groups.

We did not find Theorems A to D, the transfer lemma or question (E) in the literature or in our earlier notes. The search was short: the papers listed here, arXiv queries for "Kolakoski", for fixed-point proportion, for essentially free and weakly branch actions on rooted trees, and for automaton semigroups, and our own notes, in particular [MR], [GS], [RE], [TA] and the note on finite quotients in `results/structure/decoding-group-quotients`. Review databases were not searched.

## 11. Checks

`check.sh` (about 15 seconds, Python 3, standard library) reruns `code/check.py` and compares the output with `expected/check.expected`. It proves Theorem E. For the rest it only tests small cases: Lemmas 1 and 2 for all words of length at most 7; (4) and Lemma 3; the maps s, x, y, r, h; Lemma 7 for two digits; the shares in Theorem A(a) for n ≤ 6, exactly, by running through G_n; (5) for n ≤ 6 and N ≤ 40; the constant 10 in Theorem A(b); the value 1/2 at 4 and 5 digits in Theorem C; the palindromes on 8 digits; the powers 1^{2^k}; and the controls. For N = 40 the shares of words that fix a string of 4, 5, 6 digits are 0.1875, 0.1485, 0.1250, and the limits p_n are 3/16 = 0.1875, 19/128 = 0.1484…, 1023/8192 = 0.1249….

## References

- [AE] M. Abért, G. Elek, *Non-abelian free groups admit non-essentially free actions on rooted trees*, arXiv:0707.0970.
- [AV] M. Abért, B. Virág, *Dimension and randomness in groups acting on rooted trees*, arXiv:math/0212191. (Quoted from [FR].)
- [DC] A. Della Corte, *Kolakoski sequence: links between recurrence, symmetry and limit density*, Open J. Discrete Appl. Math. 4 (2021), 29–44; arXiv:2002.08306.
- [DFRW] D. D'Angeli, D. Francoeur, E. Rodaro, J. P. Wächter, *On the orbits of automaton semigroups and groups*, arXiv:2007.10273. (Abstract read.)
- [DG] A. Dudko, R. Grigorchuk, *On diagonal actions of branch groups and the corresponding characters*, arXiv:1412.5476v2. (Definition 11 and Theorem 15 read.)
- [FR] J. Fariña-Asategui, S. Radi, *On the fixed-point proportion of self-similar groups*, arXiv:2503.00185v2. (Introduction read.)
- [GS] J. Paglino, *The Kolakoski run-length decoding group*, in this repository, `results/structure/group-structure`.
- [KSS] M. Kambites, P. V. Silva, B. Steinberg, *The spectra of lamplighter groups and Cayley machines*, arXiv:math/0412412v2.
- [Mac] N. MacAulay, *Group theory of the Kolakoski sequence*, arXiv:2605.14234 (preprint, 2026).
- [MC] J. Paglino, *MacAulay's conjecture on the groups of iterated run-length decoding*, in this repository, `results/structure/macaulay-conjecture`.
- [MR] J. Paglino, *Marked repetitions in smooth two-letter words*, in this repository, `results/structure/marked-repetitions`.
- [RE] J. Paglino, *Random elements of the run-length decoding group*, in this repository, `results/structure/decoding-group-random-elements`.
- [Sh] B. Shen, *The Kolakoski sequence and related conjectures about orbits*, Exp. Math. 29 (2020), 54–65; arXiv:1702.08156v2. (Quoted from [TA].)
- [SR] J. Paglino, *Without balanced ergodic laws, short words keep returning*, in this repository, `results/structure/short-returns`.
- [TA] J. Paglino, *When does crossing a run return?*, in this repository, `results/relatives/two-adic`.
