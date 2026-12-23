# The size of windows under Dekking's law on smooth words

**Author:** Johnny Paglino

*Version 1.2. The thresholds for the case that μ is not ergodic are better: they now use 𝔟 ≤ 27/67 from [FL] in place of 𝔟 < ½. New in version 1.1: Corollary 7.5 (the exponent inside a component is 1 + 𝔟 log 2/γ) and Section 8 (return times, and different words in a block). The old Sections 8 and 9 are now 9 and 10. See `CHANGELOG.md`.*

**Abstract.** A two-sided sequence over {1,2} is smooth if its sequence of run lengths, the run lengths of that, and so on, are all sequences over {1,2}. Dekking's law μ is a shift-invariant probability on the smooth sequences, conjectured by Dekking to be the only one. We compute how the μ-probability of the window x_{−n}…x_n decays. For a typical x it is n^{−e+o(1)} with one constant e, 2.7095 < e < 2.7096. Inside an ergodic component of μ the exponent is again one constant, the same for almost all components; it equals e if μ is ergodic and is below 1.6890 if it is not. It is 1 + 𝔟 log 2/γ, where 𝔟 is the probability that the component is invariant under the exchange of 1 and 2, and γ is the growth rate of the pieces of x around a typical site. The same number bounds the exponent of the time after which a typical window returns. So if typical windows of length n return later than n^{1+ε} infinitely often, for some ε > 0, then an ergodic law invariant under the exchange exists. It is enough to count words: such a law also exists if, for some ε > 0 and infinitely many n, a block of about n^{1+ε} consecutive places in a sequence drawn from μ contains on average at least a fixed positive share of different words of length n, that is, the mean number of different n-letter words that start there is at least a fixed fraction of the number of places. With ε = 0.689 this would even make μ ergodic. It is not proved that this happens for any ε. The probability that independent samples from μ agree on n sites has an exact finite formula and decays like a power of n, whose exponent is given by the moments of tile lengths. Two further results accompany this: the number of minimal forbidden words is counted exactly by evenly split forks, and the probability of a word under μ is compared, with an exact formula, with its probability under the walk that chooses each free letter by a fair coin. Nothing here decides whether μ is ergodic or whether such a law exists, and nothing is proved about the Kolakoski sequence K.

**Status.** Proved, with the cited inputs. The parts of version 1 were checked by independent referees part by part and once as a whole. Corollary 7.5 and Section 8, new in version 1.1, were read line by line by a further independent blind AI reader. All repairs are applied. Corollary 8.6, the short proof of unique ergodicity in Proposition 8.5, the strict inequality 𝔟 < ½ that version 1.1 used in Corollary 7.5(b) and Theorem 8.1(d), the case of U(h,r) after Theorem 8.4 and the last lines on {1,3} were supplied by this reader and checked by another AI reader who was not blind. No database of mathematical reviews was searched, and Weakley (1989) was not read. The changes of version 1.2, which are the numbers that follow from [FL, Theorem A] and the strict inequality in Theorem 8.1(d) and Corollary 8.6(a), were checked by a separate AI reader. `check.sh` tests the finite statements; one numerical bound (2.7095) uses a floating-point sum, or alternatively a cited computer-assisted theorem.

**Disclosure.** This result was discovered with AI research tools, directed by the author. The proofs were checked by independent AI referees, as described under Status.

**Conventions.** Logarithms are natural and entropies are in nats. (Our note [IG] uses bits; its constant h_back must be multiplied by log 2.) x̄ is the complement of a word x (1 ↔ 2), C the complement map, S the shift.

---

## 1. Results

*Why this law.* Dekking conjectured that μ is the only shift-invariant probability on X, the set of two-sided smooth sequences. If so, every word w has frequency μ[w] in every smooth sequence, in particular in K. So the masses of μ are the expected frequencies, and Theorem A says how rare a typical long window is. It also puts the weaker question, whether μ is ergodic, in the form of a gap: if, with positive μ-probability, the window x_{−n}…x_n occurs in x with frequency at most n^{−1.6890} for infinitely many n, then μ is ergodic.

*Either, or.* Draw x from μ and ask how often its own window x_{−n}…x_n occurs in x. For μ-almost every x this frequency is n^{−κ+o(1)}, and there are two cases. If μ is ergodic, then κ > 2.7095. If μ is not ergodic, then κ < 1.6890. Nothing in between is possible. Which case holds is open. These are limits without a rate, so no finite sample decides between them, and they say nothing about a single given sequence such as K.

*Definitions.* Δx is the sequence of run lengths of x, the run through site 0 getting index 0. For a finite word w with all runs of length ≤ 2, w′ is the word of its run lengths with the first and the last letter deleted if they are 1. A word is *smooth* if it can be differentiated in this way down to the empty word ε. For a smooth w ≠ ε let D(w) be the largest D with w^{(D)} ≠ ε. Dekking's law [De] is given by

μ[w] = 1/((1+|w^{(D)}|)·3^D), D = D(w), for smooth w ≠ ε, and μ[w] = 0 otherwise.  (1.1)

Two constants occur. d(ν) ≤ log 2 is the dimension of the orientation law ν of §6, and γ = log 3 − d(ν) ≥ log(3/2). It is open whether d(ν) = log 2. h_back ≥ 0 is the information about the ergodic component of x that its address gives per level (§7). 𝔟 ∈ [0,1] is the probability, for x ∼ μ, that the ergodic component of x is invariant under C. Whether 𝔟 > 0 is open; if μ is ergodic, then 𝔟 = 1.

**Theorem A (typical windows).** Let x have law μ (site 0 is a typical site).
- (i) Almost surely D(x_{−n}…x_n)/log n → 1/γ and −log μ[x_{−n}…x_n]/log n → log 3/γ, and 2.7095 < log 3/γ ≤ log 3/log(3/2) = 2.70951….
- (ii) Let ξ be the ergodic component of μ that contains x. Almost surely −log ξ[x_{−n}…x_n]/log n → (log 3 − h_back)/γ = 1 + 𝔟 log 2/γ. This exponent is 1 if and only if 𝔟 = 0. If μ is ergodic, then ξ = μ, h_back = 0 and 𝔟 = 1. If μ is not ergodic, the exponent is less than 1.6890 (by [FL, Theorem A]). (ξ[x_{−n}…x_n] is the frequency of the window in x itself.)
- (iii) Let t_n(x) ≥ 1 be the least t with x_{t+i} = x_i for all |i| ≤ n. Almost surely limsup log t_n(x)/log n = χ₊, a constant with 1 ≤ χ₊ ≤ 1 + 𝔟 log 2/γ. So if χ₊ > 1, then 𝔟 > 0, and an ergodic law on X invariant under C exists. It is not proved that χ₊ > 1. It would follow if, for some ε > 0 and infinitely many n, a block of ⌈n^{1+ε}⌉ consecutive starting places contained on average a fixed positive share of different words of length n (Corollary 8.6). (Section 8.)

**Theorem B (matches).** For real r > 1 put S_r(n) = Σ_{|w|=n} μ[w]^r. For integer r this is the probability that r independent samples from μ agree at sites 1, …, n. Then S_r(n) has the exact finite formula (5.3); for r = 2 and n = 1, …, 6 its values are 1/2, 5/18, 1/6, 19/162, 13/162, 1/18. Let L_k be the length of the k-tile of site 0 (§2). The limit Λ(s) = lim (1/k) log E_μ[L_k^s] exists for s ≥ 0, and

S_r(n) = n^{−s+o(1)}, where s = s(r) > 0 is the only solution of Λ(s) = (r−1) log 3.

Moreover 2.4017 ≤ s(r)/(r−1) ≤ log 3/γ, and s(r) = (r−1) log 3/log(3/2) for all r > 1 if and only if λ₊ = 3/2, where λ₊ is the exponential growth rate of the longest k-fold expansion of the letter 2. Whether λ₊ = 3/2 is open.

§3 proves that the minimal forbidden words of length ≤ n+1 number exactly s(n) − 2 + E(n), where s is the first difference of the complexity and E(n) counts the forks of length n with even odds. §4 compares μ with the walk that chooses each letter by a fair coin.

**Sampling laws.** Each probabilistic statement names its law. *Site law*: x ∼ μ, seen from site 0. *Component law*: ξ is drawn from the ergodic decomposition of μ and then x from ξ; the pair (x,ξ) is the same as x ∼ μ with its component. *Cut law*: x conditioned on a run starting at site 0. *Fork walk*: the law λ of §4. *Counting*: each word or type once. *Tilted law*: an auxiliary law inside one proof (§5). Changes of law are pointed out where they occur.

## 2. Tiles, word masses, bispecial words

**Tiles and addresses.** Put x^{(i)} = Δ^i x. The 0-tiles of x are the sites. An (i+1)-tile is the union of the i-tiles whose letters form one run of x^{(i)}, and its *letter* is the length of that run. So the i-tiles partition ℤ. Q_i is the i-tile of site 0, L_i its length, c_i its letter, and k_i ∈ [0,c_{i+1}) the number of i-tiles of Q_{i+1} to the left of Q_i. Put Z_{i+1} = (c_{i+1},k_i) ∈ {(1,0),(2,0),(2,1)}. The *h-address* of x is (c₀; Z₁,…,Z_h), and A_h(x) is the set of points of X with the same h-address. The address of x^{(i)} is (c_i; Z_{i+1}, …).

Let l_i be the letter of the leftmost i-tile of Q_h. The *type* U_h = (c_h; l_{h−1},…,l₁) and l₀ determine the word on Q_h: row h is the letter c_h, and row i has the run lengths given by row i+1, alternating letters and first letter l_i. The length L_h depends on U_h only, and there are 2^h types.

**The law.** We construct μ from the labels: let c₀ be uniform on {1,2}, let the Z_i be uniform on the three labels, and let all be independent. By Lemma 2.1(c) almost every such address belongs to a point of X, and μ is the law of this point. By Lemma 2.2 it satisfies (1.1), and (1.1) determines it, so this is Dekking's law. In particular μ(A_h(x)) = 1/(2·3^h).

**Lemma 2.1.**
- (a) (c₀;Z₁,…,Z_h) ↔ (U_h, l₀, j_h), with j_h the number of sites of Q_h to the left of 0, is a bijection onto all triples with 0 ≤ j_h < L_h. So μ(U_h = u) = L_h(u)/3^h, and given (U_h,l₀) the offset j_h is uniform.
- (b) E_μ[1/L_h] = (2/3)^h, and μ(Q_h ⊉ [−n,n]) ≤ 2n(2/3)^h.
- (c) Almost every address belongs to a point of X, and μ is invariant under S and C.
- (d) *(change of law)* μ{x₀=a, k₀=k, Δx∈E} = ⅓μ(E∩{y₀>k}) for a ∈ {1,2}, k ∈ {0,1}, E Borel. So for i ≥ 1 the law of x^{(i)} is not μ but μ′ = (2x₀/3)·μ.

*Proof.* (a) Type, l₀ and position determine the rows and the ancestors of the position, hence the address. Conversely, read the address from the top. If row i+1 and its marked position p are known, the marked letter of row i is c_i, in run number p (from 0) at offset k_i, so l_i = c_i for even p and l_i = c̄_i for odd p. All 2·3^h addresses have equal mass. (b) Σ_u (1/L_h(u))·L_h(u)/3^h = 2^h/3^h. Given the type, Q_h ⊉ [−n,n] only if j_h < n or j_h > L_h−1−n. (c) The events in (b) decrease in h and their probability tends to 0, so the tiles exhaust ℤ almost surely, on both sides and at all levels. The rows then define a point of X with the given address. If f depends on the coordinates in [−m,m], then given (U_h,l₀) the averages of f and f∘S over the L_h offsets share all but at most 2m+1 terms each, so |E[f∘S]−E[f]| ≤ 2(2m+1)‖f‖_∞(2/3)^h → 0. C flips c₀ and keeps the Z_i. (d) Let E ⊆ {y₀=c}, c > k. The event has c₀ = a and Z₁ = (c,k), of probability 1/6, and given this Δx has law μ(·|y₀=c). The mass is (1/6)·2μ(E). Now sum over c. The second claim follows by summing over a and k, and for i ≥ 1 because c_i is a coordinate of Z_i. ∎

**Lemma 2.2 (word masses).** μ[ε] = 1, μ[1] = μ[2] = ½, μ[w] = 0 if w has a run longer than 2, and μ[w] = ⅓μ[w′] for all other w. So μ[w] > 0 exactly when w is smooth, (1.1) holds, and max_{|w|=n} μ[w] → 0.

*Proof.* If w = cc, the event is x₀ = c, k₀ = 0, y₀ = 2 (y = Δx), of mass ⅓μ[2] by Lemma 2.1(d). Let w have at least two runs, with first and last lengths ρ, ρ* ≤ 2 and lengths u = u₁…u_l between them. Put the last letter of the first run at site 0. The event is x₀ = w₁, k₀ = y₀−1, y₀ ≥ ρ, y₁…y_l = u, y_{l+1} ≥ ρ*. By (d), summed over y₀, its mass is ⅓μ{y₀ ≥ ρ, y₁…y_l = u, y_{l+1} ≥ ρ*}. The condition y ≥ 1 is void and y ≥ 2 means y = 2, so this is ⅓μ[w′]. Since |w′| < |w|, a smooth w reaches ε, and its last nonempty derivative is 1, 2, 12 or 21, of mass ½, ½, ⅓, ⅓. Finally |w′| ≥ (|w|−4)/2, so D(w) → ∞ uniformly as |w| → ∞. ∎

Let 𝓛 be the set of smooth words, p(n) the number of smooth n-words. 𝓛 is closed under factors, and since masses add, every smooth word extends to a smooth word on both sides. A word v is *right special* if v1, v2 ∈ 𝓛, *left special* if 1v, 2v ∈ 𝓛, *bispecial* if both. Its *table* is T_v(a,b) = μ[avb].

**Padded expansion.** P_q(u) is the letter q, then runs of lengths u₁,…,u_l in alternating letters starting with q̄, then one letter of the next colour. For example P₁(ε) = 12 and P₁(2) = 1221. Put 𝒯₀(a) = {a} and 𝒯_{k+1}(a) = {P_q(u) : u ∈ 𝒯_k(a), q = 1,2} for a ∈ {ε,1,2}.

**Lemma 2.3.**
- (a) The table of P_q(u) is ⅓ of the table of u, up to a permutation of rows and one of columns.
- (b) The bispecial words are the disjoint union of the sets 𝒯_k(a), k ≥ 0, a ∈ {ε,1,2}, and |𝒯_k(a)| = 2^k.
- (c) For v ∈ 𝒯_k(ε) each row and each column of T_v consists of 3^{−k}/6 and 2·3^{−k}/6 (v is *strong*). For v ∈ 𝒯_k(1)∪𝒯_k(2) the table has one entry 0 and three entries 3^{−k}/6 (v is *neutral*).

*Proof.* (a) In a·P_q(u)·b the first run is qq if a = q, kept as a 2 by the derivative; otherwise it is the single letter a, which is deleted, and the pad q becomes an interior run of length 1. The same holds on the right, so (aP_q(u)b)′ = αuβ with α = 2 if a = q and α = 1 if not, and β likewise. Use Lemma 2.2. (b) Let v ∉ {ε,1,2} be bispecial. If v began with cc, then cv ∉ 𝓛. So the first run of v is a single letter, and so is the last, and there are at least two runs. Hence v = P_q(u), where q and u are read off from v. By (a) u is bispecial, and |u| ≤ |v|−2. This undoing is unique, and it stops at a word with at most one run, that is at ε, 1 or 2. Conversely these three are bispecial by (c), and (a) passes this on. (c) By Lemma 2.2, μ[11] = μ[22] = 1/6, μ[12] = μ[21] = 1/3; μ[111] = 0, μ[112] = μ[211] = ⅓μ[2] = 1/6, μ[212] = ⅓μ[1] = 1/6. Root 2 is the complement. Use (a). ∎

## 3. Missing words count even forks

Let s(n) = p(n+1) − p(n), which is the number of right-special n-words. A right-special u is *fair* if μ[u1] = μ[u2]; E(n) is the number of fair right-special n-words, each counted once. A *minimal forbidden word* is a word outside 𝓛 whose proper factors are all in 𝓛; M(n) is the number of those of length ≤ n.

**Theorem 3.1** (counting). M(n+1) = s(n) − 2 + E(n) for every n ≥ 0. Hence s(n) − 2 ≤ M(n+1) ≤ 2s(n) − 2.

**Theorem 3.2** (site law, next letter given the preceding letters). Let u be right special. (1) Its next letter has odds ½, ½ or ⅓, ⅔. (2) The bispecial proper suffixes of u, ordered by length, are alternately strong and neutral, beginning with ε, which is strong. (3) u is fair if and only if their number is even.

*Proof.* Let v be right special. We look at the words av with a ∈ {1,2}; their masses μ[avb] are the rows of T_v, and the masses μ[vb] its column sums.
- If v is not left special, exactly one av is in 𝓛. It is right special with the same odds as v.
- If v is strong, both column sums are equal, so v is fair. Both 1v and 2v are right special, with odds ⅓, ⅔.
- If v is neutral, the column sums are in ratio 1:2, so v is unfair. The row containing 0 is not right special, and the other row is constant: exactly one av is right special, and it is fair.

*Theorem 3.2.* The suffixes of u are right special, and ε is fair. Going from one suffix to the next longer one changes the state fair/unfair exactly when the shorter one is bispecial. This gives (1) and (3). A strong suffix occurs only in the fair state, a neutral one only in the unfair state, so they alternate.

*Theorem 3.1.* Let S_n and N_n be the numbers of strong and neutral words of length < n. Deleting the first letter maps the right-special (j+1)-words onto the right-special j-words, two to one over strong words and one to one elsewhere. As s(0) = 1, s(n) = S_n+1. A strong word is fair and has no fair preimage; a neutral word is unfair and has one; all other words keep their state. As E(0) = 1, E(n) = 1 − S_n + N_n. Finally, a minimal forbidden word has the form avb with av, vb ∈ 𝓛. Since av and vb extend in 𝓛, v is bispecial and (a,b) is a zero of its table; conversely every zero gives such a word. A neutral word has one zero, a strong word none, so M(n+1) = N_n = E(n) + s(n) − 2. The bounds follow from 0 ≤ E(n) ≤ s(n). ∎

**Remarks.** (a) E(n)/s(n) counts words with equal weight. It is not the probability, under μ, that a fork met at a site is fair. (b) Part (1) of Theorem 3.2 also follows from (1.1): the ratios μ[ub]/μ[u] lie in {1,2,½}·3^ℤ and the larger one is in [½,1), so it is ½ or ⅔. (c) Over {2,3} no bispecial word has two zeros either [CH, Lemma 3.8(i), Corollary 3.7], but the identity of Theorem 3.1 fails. There the analogous law [S, Theorem 3.1] gives the word xx (x ∈ {2,3}, y the other letter) the continuations μ[xxx] = 1/10 and μ[xxy] = 1/5, so no row of the table of x is constant: E(2) = 0 and s(2) − 2 + E(2) = 0, but 232 and 323 are minimal forbidden, so M(3) = 2.

## 4. A fair coin at every fork

Let Π be the set of one-sided infinite words with all prefixes in 𝓛. The *fork walk* λ builds a word of Π letter by letter: if both next letters keep the word smooth, a fair coin decides, and otherwise the letter is forced. λ is not claimed to be stationary, and it is not the law of an expansion with fair colours. Regard μ as a law on Π (window starting at site 0).

Put m_h = 1/(2·3^h) and m*_h = 1/3^{h+1}. By (1.1) every smooth w ≠ ε has mass m_{D(w)} or m*_{D(w)}, and m₀ > m*₀ > m₁ > m*₁ > …. Let 𝒮_h be the set of words w ≠ ε with μ[w] ≤ m_h whose proper prefixes all have mass > m_h.

**Theorem 4.1.** Let ρ = 1/√6 + 1/√3 = 0.98559….
- (a) Every x ∈ Π has exactly one prefix in 𝒮_h, of mass exactly m_h, and |𝒮_h| = 2·3^h. Every word of 𝒮_h has exactly three extensions in 𝒮_{h+1}. Their conditional probabilities are ⅓, ⅓, ⅓ under μ and ½, ¼, ¼ under λ.
- (b) So x is coded by x₀ and labels ε₁, ε₂, … ∈ {0,1,2}, which are independent under both laws, uniform under μ and with law (½,¼,¼) under λ. In particular μ and λ are mutually singular, and Σ_{w∈𝒮_h} √(μ[w]λ[w]) = ρ^h.
- (c) A_n = Σ_{|w|=n} √(μ[w]λ[w]) satisfies ρ³n^{−b} ≤ A_n ≤ min(1, ρ^{−1}7^a n^{−a}) for n ≥ 1, with a = log(1/ρ)/log(5/3) = 0.02839… and b = log(1/ρ)/log(4/3) = 0.05042…. In rounded form, a may be replaced by 0.0283 and b by 0.0505.
- (d) Draw x from μ and score it by λ. Almost surely all limit points of −log λ[x₀…x_n]/log n lie between 2.261 and 4.016. By Theorem A it converges, to (5/3) log 2/γ.

*Proof.* *Lengths.* Let u be smooth with m runs. The interior runs form a word without 222, so at most (2m−2)/3 of them are 2s, and |u| ≤ (5m+4)/3. As |u′| ≥ m−2, |u′|+7 ≥ (3/5)(|u|+7). After D(u)+1 derivatives nothing is left, so

D(u) ≥ log_{5/3}((|u|+7)/7) − 1.  (4.1)

In the other direction let v = u′ ≠ ε. Then |u| = |v| + #₂(v) + δ, where δ counts the deleted letters and is at least the number of ends of v at which v has a 1. Since v has no 111, #₂(v) ≥ ⌊|v|/3⌋, and if v has no 2, then v ∈ {1,11} and δ = 2. So |u| ≥ ℓ(|v|) with ℓ(t) = t + max(1,⌊t/3⌋), which is increasing. Now ℓ(ℓ(1)) = 3 and ℓ(t)−2 ≥ (4/3)(t−2). A word of mass m_H has D = H and a single letter as last derivative. So |u| ≥ 2+(4/3)^{H−2} if μ[u] = m_H, H ≥ 2.  (4.2)

(a) Masses add at a fork, and both children have smaller mass than their parent. The masses below m_h are m_h·{⅔,⅓,2/9,…}, and only ⅔+⅓ gives 1; those below m*_h are m*_h·{½,⅓,1/6,…}, and only ½+½ gives 1. So a fork of mass m_h has children of mass m*_h and m_{h+1}, a fork of mass m*_h has two children of mass m_{h+1}, and ε has two of mass m₀. Along x ∈ Π the masses tend to 0 by (4.1). Hence the first mass ≤ m_h is m_h itself, and |𝒮_h| = 1/m_h. From a word of 𝒮_h the letters are forced up to the next fork. One child there is in 𝒮_{h+1} (label 0). The other has mass m*_h, and its letters are forced up to a second fork, both children of which are in 𝒮_{h+1} (labels 1, 2). Each fork costs λ a factor ½.

(b) The ratios in (a) do not depend on the word, which gives the product laws. Under μ label 0 has frequency ⅓, under λ ½, by the strong law. And √(⅓·½) + 2√(⅓·¼) = ρ.

(c) If a partition of Π into cylinders is refined, the sum Σ√(μλ) does not increase, by Cauchy–Schwarz. Let t = log_{5/3}((n+7)/7) − 1 and h = max(0,⌈t⌉). By (4.1) every n-word has mass ≤ m_h, so the partition into n-words refines 𝒮_h, and A_n ≤ ρ^h ≤ ρ^t ≤ ρ^{−1}7^a n^{−a} (if t < 0, then ρ^t > 1 ≥ A_n). By (4.2) 𝒮_H with H = 2+⌈log_{4/3} n⌉ refines the partition into n-words, so A_n ≥ ρ^H ≥ ρ³n^{−b}.

(d) Along the prefixes in 𝒮_h, −log λ grows per step by log 2 (label 0) or log 4, on average by (5/3) log 2 under μ. By the proof of (c), x₀…x_n lies between prefixes with h/log n → 1/log(5/3) and H/log n → 1/log(4/3). A word of degree D has mass m_D or m*_D, so it has a prefix in 𝒮_D and is a proper prefix of words of 𝒮_{D+1}. And D(x₀…x_n)/log n → 1/γ by Theorem 6.1. ∎

If all words of 𝒮_h had length (3/2)^{h+o(h)}, then A_n would be n^{−0.0358+o(1)}; this is not proved.

The set 𝒮_h is the set of depth-h cells of [SH, Theorem 2.2], so |𝒮_h|, the masses and (4.2) are already there.

**The alphabet {1,3}.** Let μ₁₃ be the shift-invariant law of [S, Theorem 3.1] over {1,3}: the words c, cc, ccc have mass ½, ¼, ⅛; a word with a run longer than 3 or an interior run of length 2 has mass 0; any other word w has mass ¼μ₁₃[w*], where w* is the word of run lengths with end letters 1 deleted and end letters 2 replaced by 3. Let λ₁₃ be its fork walk.

**Proposition 4.2.** μ₁₃ = λ₁₃. Among the alphabets {r,s}, r < s, with the analogous law, {1,3} is the only one for which the two laws agree.

*Proof.* By the recursion every mass is 0 or a power of ½. At a fork 2^{−i}+2^{−j} = 2^{−k} forces i = j, so every fork is fair. Over {r,s} the letter after the first one changes with probability 2/(r+s), and this is ½ only if r+s = 4. ∎

## 5. Power sums of word masses

**Proposition 5.1 (any stationary law).** Let κ be a shift-invariant probability on A^ℤ, A finite, and r > 1. For a word v write p_ij = κ[ivj], with row sums p_{i•}, column sums p_{•j} and total p, and put

B_r(v) = Σ_ij p_ij^r − Σ_i p_{i•}^r − Σ_j p_{•j}^r + p^r.

Then B_r(v) ≥ 0, and S(n) = Σ_{|w|=n} κ[w]^r decreases to a limit S(∞), with S(n) = S(∞) + Σ_v (|v|+1−n)₊B_r(v) for n ≥ 0. B_r(v) = 0 if only one row or only one column of the table is nonzero, and B_r(v) > 0 if at least two columns are nonzero and one of them has two positive entries.

*Proof.* *Sign.* Let p = 1. Then g(z) = 1 − Σz_i^r is concave and ≥ 0 on probability vectors, and with the normalised columns z^{(j)}, Σ_j p_{•j}^r − Σ_ij p_ij^r = Σ_j p_{•j}^r g(z^{(j)}) ≤ Σ_j p_{•j}g(z^{(j)}) ≤ g(Σ_j p_{•j}z^{(j)}) = 1 − Σ_i p_{i•}^r. In the last case stated, the first inequality is strict. If one row or column carries everything, the four terms cancel in pairs. *Sum.* By invariance S(n+2) − 2S(n+1) + S(n) = Σ_{|v|=n} B_r(v) =: b_n ≥ 0. So G_n = S(n+1) − S(n) ≤ 0 is nondecreasing, and (M/2)|G_M| ≤ S(⌈M/2⌉) − S(M+1) → 0. Summation by parts gives Σ_{m=n}^{M}(m+1−n)b_m = (M+1−n)G_{M+1} − S(M+1) + S(n). Let M → ∞. ∎

**Theorem 5.2.** For every real r > 1 and n ≥ 0,

S_r(n) = Σ_{a∈{ε,1,2}} c_a Σ_{k≥0} 3^{−kr} Σ_{u∈𝒯_k(a)} (|u|+1−n)₊,  (5.1)

with c_ε = 1 − 4·2^{−r} + 2·3^{−r} + 2·6^{−r} and c₁ = c₂ = 2^{−r} − 2·3^{−r} + 6^{−r}, all positive.

*Proof.* S_r(n) ≤ (max_{|w|=n} μ[w])^{r−1} → 0 by Lemma 2.2, so S(∞) = 0 in Proposition 5.1. Only bispecial words contribute. By Lemma 2.3 they are listed once each by the sets 𝒯_k(a), and B_r(u) = 3^{−kr}B_r(a) on 𝒯_k(a), since B_r is homogeneous of degree r. The values c_a = B_r(a) are read off from the root tables: entries 1/6, 1/3, 1/3, 1/6 for ε; entries 0, 1/6, 1/6, 1/6 with row and column sums 1/6, 1/3 for the letters. They are positive by Proposition 5.1. ∎

**Corollary 5.3** (counting). For k ≥ 0,

Σ_{u∈𝒯_k(ε)} (|u|+4) = 4·3^k, Σ_{u∈𝒯_k(1)∪𝒯_k(2)} (|u|+4) = 10·3^k.  (5.2)

With t = 3^{−r} and K = ⌊n/2⌋, S_r(n) is the part k < K of (5.1), a finite sum, plus

c_ε[4(3t)^K/(1−3t) − (n+3)(2t)^K/(1−2t)] + c₁[10(3t)^K/(1−3t) − 2(n+3)(2t)^K/(1−2t)].  (5.3)

*Proof.* |P_q(u)| = |u| + #₂(u) + 2. Let 𝒰 be {ε} or {1,2}, or a set derived from it. Its letters are 1 and 2 equally often, because P₁(u) and P₂(u) are complements. So Σ_{u∈𝒰}Σ_q(|P_q(u)|+4) = Σ_𝒰 2(|u|+|u|/2+6) = 3Σ_𝒰(|u|+4). The sums start with 4 and 5+5. Words of generation k have length ≥ 2k ≥ n−1 if k ≥ K, so there the positive part can be dropped. Sum the geometric series. ∎

The first sum in (5.2) is [CH, equation (6)] for {1,2}, and the second follows from the same recursion started at 1 and 2.

**Proof of Theorem B.** V_n(v) is the n-fold expansion of the letter 2 in which the j-th expansion starts with the letter v_j, 1 ≤ j ≤ n; its length does not depend on the last letter v_n. Let M_k(t) = Σ|V_k(v)|^t over the 2^{k−1} relevant strings, and Z_k(t) = Σ_u L_k(u)^t over the 2^k types. By Lemma 2.1(a) the change from counting types to the site law is

Z_k(t) = 3^k·E_μ[L_k^{t−1}].  (5.4)

By [DZ, Theorem 24(a)] (P is the pressure defined there), for t ≥ 1 the limit F(t) = lim (1/k) log Z_k(t) = log 2 + t log(3/2) + P(t) exists and is finite and convex, and F(1) = log 3. So Λ(s) = F(1+s) − log 3 exists.

*Step 1 (trees and types).* Let Y_k^a(t) = Σ_{u∈𝒯_k(a)} (|u|+4)^t. We show 2^{−t}Z_k(t) ≤ Y_k^a(t) ≤ 2^{4t+5}Z_k(t) for t ≥ 0, k ≥ 1. Two facts are used. (A) If u and a position i in it are given, the letter of the run of an expansion of u, or of P_q(u), that expands u_i is a bijective function of the first letter. (B) Rows of expansions of a 2 have no 111, so a factor of length ≥ 3 of such a row has an image that is longer by at least 1.

From row k to k+1 the length at most doubles, and one more letter becomes relevant, so 2M_k ≤ M_{k+1} ≤ 2^{t+1}M_k. A type with top letter 1 is constantly 1, or its row is a single 2 for the first time at some level. So Z_k = M_k + 1 + Σ_{1≤j<k}M_{k−j} ≤ M_k(1 + 2^{−(k−1)} + Σ_{1≤j<k}2^{−j}) = 2M_k.

*Lower bound.* Let k ≥ 2. Both words of 𝒯₁(a) contain a 2. Mark one and follow its descendants under the further padded expansions. By (A), applied level by level, the first letters of its rows run bijectively through {1,2}^{k−1}. So Y_k^a ≥ 2·2M_{k−1} ≥ 2^{1−t}M_k ≥ 2^{−t}Z_k. For k = 1, Y₁^a ≥ 2·6^t ≥ 2^{−t}(1+2^t).

*Upper bound.* We have V₄(2211) = 121122122 = A·a·B with A = 121 and a = ε or 1, and its complement V₄(2212) serves a = 2. Suppose a row is A·u·B with u ∈ 𝒯_j(a) and |A|, |B| ≥ 3. In the next row let x be the last letter of the image of A and z the first letter of the image of B. Runs alternate, so x·(image of u)·z = P_x(u), also for u = ε, and by (B) the remaining buffers still have length ≥ 3. By (A) x is a bijective function of the first letter of the new row. So each u ∈ 𝒯_k(a) lies in V_{k+4}(v) for exactly one v that extends the seed, and |u|+4 ≤ |V_{k+4}(v)|. Hence Y_k^a ≤ 2M_{k+4} ≤ 2·2^{4(t+1)}M_k.

*Step 2 (slopes).* As u has no 111, |P_q(u)|+4 = |u|+#₂(u)+6 lies between (4/3)(|u|+4) and 2(|u|+4). With Step 1, the difference quotients of F lie in [log(4/3), log 2]. So Λ is continuous and strictly increasing from 0 to ∞, and s(r) exists and is unique. Put t* = 1+s(r), so F(t*) = r log 3. Write y = |u|+4 and Y_k = Σ_aY_k^a.

*Step 3 (upper bound for S_r).* For 1 < t < t* and n ≥ 1, (y−3−n)₊ ≤ y^t n^{1−t}. So S_r(n) ≤ max(c_a)·n^{1−t}Σ_k 3^{−kr}Y_k(t), which converges as F(t) < r log 3. Let t ↑ t*.

*Step 4 (lower bound).* Let t > 1 be a point where F is differentiable, α = F′(t) ≥ log(4/3) and 0 < ε < α/2. Let R_k be the *tilted law* on generation k (pairs (a,u)), with mass y^t/Y_k(t). For small δ > 0, R_k(y ≥ e^{k(α+ε)}) ≤ e^{−kδ(α+ε)}Y_k(t+δ)/Y_k(t) → 0, and likewise R_k(y ≤ e^{k(α−ε)}) → 0. So the band G_k where |k^{−1} log y − α| < ε has R_k(G_k) → 1. Given n, take k = ⌈log n/(α−2ε)⌉. On G_k, y/n → ∞ uniformly, so y−3−n ≥ y/2 for large n. Keep only this generation and band in (5.1) and return to counting, y = y^t·y^{1−t}:

S_r(n) ≥ ½min(c_a)·3^{−kr}Y_k(t)·e^{−k(t−1)(α+ε)}·R_k(G_k).

So liminf log S_r(n)/log n ≥ [F(t) − r log 3 − (t−1)(α+ε)]/(α−2ε). Let ε → 0 and then t → t* through differentiability points, which are dense by convexity; α stays in [log(4/3), log 2]. The bound tends to 1−t* = −s(r).

*Step 5 (bounds for s).* By Jensen's inequality and Theorem 6.1(a), Λ(s) ≥ sγ. Let ℓ₊(k) be the largest length of a k-fold expansion of a 2, and λ₊ = lim ℓ₊(k)^{1/k} [DZ, Theorem 11]. Then L_k ≤ ℓ₊(k) gives Λ(s) ≤ s log λ₊, and the type of length ℓ₊(k), of mass ℓ₊(k)/3^k, gives Λ(s) ≥ (1+s) log λ₊ − log 3. So (r−1) log 3/log λ₊ ≤ s(r) ≤ (r−1) log 3/γ ≤ (r−1) log 3/log(3/2), and s(r)/(r−1) → log 3/log λ₊ as r → ∞. This proves the equivalence with λ₊ = 3/2, and λ₊ ≤ 79/50 [DZ, Theorem 11(b)] gives 2.4017. (With the bound λ₊ ≤ 1.50008 of the same theorem, which rests on a preprint and on published machine computations, 2.4017 becomes 2.7091.) ∎

## 6. Typical windows

**The orientation law.** ν is the law on sequences over {1,2} with ν[p] = |V_{m+1}(p·)|/(2·3^m) for |p| = m (the last letter is irrelevant), that is, by Lemma 2.1(a), the law of the type below a tile with letter 2, read downward. (In [DZ, Theorem 16] it is called ν̃, and ν is its image modulo a reflection, which has the same dimension.) Types are weighted here by their length, not uniformly. Let G_m be the entropy of ν on m-words. By [DZ, Theorem 22(b)] G_m/m converges to the dimension d(ν) of ν. As G_m ≤ m log 2, γ = log 3 − d(ν) ≥ log(3/2).

Let W_n(x) be the set of y ∈ X with y_i = x_i for |i| ≤ n.

**Theorem 6.1** (site law). For μ-almost every x:
- (a) (1/h) log L_h(x) → γ, and also (1/h)E_μ log L_h → γ;
- (b) for every ε ∈ (0,1) there is n₀(x,ε) such that for n ≥ n₀, with h₊ = ⌈(1+ε) log n/γ⌉ and h₋ = ⌊(1−ε) log n/γ⌋, A_{h₊}(x) ⊆ W_n(x) ⊆ A_{h₋}(x);
- (c) −log μ[x_{−n}…x_n]/log n → log 3/γ. The same holds for x₀…x_n and x_{−n}…x₀, and in L^p(μ) for every p < ∞. So the entropy of x_{−n}…x_n under μ is (log 3/γ + o(1)) log n.

*Proof of (a).* *Step 1.* By the proof of Lemma 2.1(a), the first m entries of U_h are a function u_m(Z_h,…,Z_{h−m+1}). Site 0 lies in the child number k_{h−1} of Q_h, whose length is L_{h−1}. So by the uniform offset

L_{h−1}/L_h = μ(k_{h−1}=κ | U_h) at the observed value κ = k_{h−1}.  (6.1)

*Step 2.* Extend (Z_i) to a two-sided sequence of independent uniform labels (those with i ≤ 0 are auxiliary and not functions of x), and let θ be its shift. This Bernoulli shift is ergodic, and it is the only system to which an ergodic theorem is applied in this section; the spatial shift S is not used. Let J be the second component of Z₀, F_m = σ(u_m(Z₀,…,Z_{−m+1})), and Φ_m = −log P(J=κ | F_m) at κ = J. The F_m increase, and by (6.1) log(L_i/L_{i−1}) = Φ_i∘θ^i. By Lévy's theorem Φ_m → Φ_∞ almost surely, with Φ_∞ < ∞. Let Φ* = sup_mΦ_m. For fixed κ let τ be the first m with P(J=κ|F_m) < e^{−t}. Then P(J=κ, Φ*>t) ≤ Σ_m E[1_{τ=m}P(J=κ|F_m)] ≤ e^{−t}. So P(Φ*>t) ≤ 2e^{−t} and Φ* is integrable. Put R_N = sup_{m≥N}|Φ_m−Φ_∞| ≤ Φ*. Then E R_N → 0, and for h > N the averages (1/h)Σ_{i≤h}Φ_i∘θ^i and (1/h)Σ_{i≤h}Φ_∞∘θ^i differ by at most (1/h)Σ_{i≤N}Φ*∘θ^i + (1/h)Σ_{i≤h}R_N∘θ^i. By Birkhoff's theorem the limsup of this is at most E R_N. Let N → ∞: (1/h) log L_h → γ₁ := EΦ_∞ almost surely, and in mean since EΦ_i → EΦ_∞.

*Step 3 (γ₁ = γ).* As μ(U_h=u) = L_h(u)/3^h, the entropy of U_h is H(U_h) = h log 3 − E log L_h, so H(U_h)/h → log 3 − γ₁. With probability ⅔, c_h = 2, and then the rest of U_h has the law ν on (h−1)-words. With probability ⅓, c_h = 1, and then the rest of U_h is U_{h−1}, which is independent of Z_h. So H(U_h) = log 3 − ⅔ log 2 + ⅔G_{h−1} + ⅓H(U_{h−1}). Divide by h and let h → ∞: log 3 − γ₁ = d(ν).

*Proof of (b), left inclusion.* Let 0 < ε′ < ε, n = 2^k, h = ⌈(1+ε′) log 2^k/γ⌉. By (a) almost surely L_h ≥ 2^{k(1+ε′/2)} for large k. This is a condition on the type, given which the offset is uniform. So the probability that it holds and Q_h ⊉ [−2^k,2^k] is at most 2^{1−kε′/2}, which is summable. By Borel–Cantelli Q_h ⊇ [−2^k,2^k] for large k. Tiles increase with h, so this gives Q_{h₊} ⊇ [−n,n] for all large n. A point with the same h₊-address has the same word on this tile (Lemma 2.1(a)), hence lies in W_n(x).

**Lemma 6.2 (decoding).** Let x, y ∈ X agree on [p,q], and let s ∈ [p,q] be such that at least three h-tiles of x lie strictly between the h-tiles of p and s, and at least three between those of s and q. Then S^sx and S^sy have the same h-address.

*Proof.* Claim, for 0 ≤ j ≤ h: a j-tile I of x with at least three j-tiles strictly between it and the j-tiles of p and of q is a j-tile of y with the same letter. For j = 0 this is the assumption. Assume it for j < h, and let I be as in the claim for j+1, with j-tiles I₁,…,I_c, and let I₀, I_{c+1} be the neighbouring j-tiles. The three (j+1)-tiles after I are three consecutive letters of x^{(j+1)}, which has no 111, so they contain at least 4 j-tiles, the first of which is I_{c+1}. So at least three j-tiles lie strictly between I_{c+1} and the j-tile of q, and similarly on the left. Hence I₀,…,I_{c+1} are j-tiles of y with the same letters. I₁,…,I_c have one letter and I₀, I_{c+1} the other, so I is a (j+1)-tile of y with letter c. The hypothesis on s passes from h to all j ≤ h, and the h-address at s is read from the tiles found. ∎

**Lemma 6.3 (neighbours).** Let Q_h^{[i]} be the i-th h-tile to the right of Q_h (to the left if i < 0). For i ≠ 0 and a, t > 0, μ(L_h ≤ a, |Q_h^{[i]}| > t) ≤ a/t.

*Proof.* Let every x in the event send mass 1/|Q_h^{[i]}| from site 0 to each site of Q_h^{[i]}; the total sent is 1. By invariance of μ, the probability of the event is the expected mass received at site 0. This comes from the sites of the single tile Q_h^{[−i]}, which has at most a sites, and each sends less than 1/t. ∎

*Proof of (b), right inclusion.* Choose δ > 0 with (γ+2δ)(1−ε) < γ. By Lemma 6.3 the probability that L_h ≤ e^{(γ+δ)h} while some Q_h^{[i]}, 0 < |i| ≤ 8, has more than e^{(γ+2δ)h} sites is at most 16e^{−δh}. By Borel–Cantelli and (a), almost surely for large h

all tiles Q_h^{[i]}, |i| ≤ 8, have at most e^{(γ+2δ)h} sites.  (6.2)

For h = h₋ this is at most n^{1−η} with some η > 0, so eight of them fit into [0,n] and into [−n,0]. By Lemma 6.2 with p = −n, s = 0, q = n, every y ∈ W_n(x) has the h₋-address of x.

*Proof of (c).* By (b), log 2 + h₋ log 3 ≤ −log μ(W_n(x)) ≤ log 2 + h₊ log 3. Divide by log n and let n → ∞, then ε → 0. *One side.* W_n(x) ⊆ [x₀…x_n] gives the upper bound. For the lower bound let h = h₋ and let s be the first site of Q_h^{[4]}. By (6.2) Lemma 6.2 applies with p = 0, q = n. So S^s maps the cylinder [x₀…x_n] into one h-address set, and by invariance its mass is at most 1/(2·3^h). *L^p.* If Q_h ⊇ [−n,n], then −log μ(W_n) ≤ log 2 + h log 3. With h = ⌈t log n⌉, Lemma 2.1(b) bounds the exceptional probability by 2n^{1−t log(3/2)}. So −log μ(W_n)/log n has exponential tails, uniformly in n ≥ 3, and all its powers are uniformly integrable. ∎

**Proof of Theorem A(i).** The second limit is Theorem 6.1(c). By (1.1), −log μ[w] = D(w) log 3 + θ with θ ∈ {log 2, log 3}, so the first is the same statement. The upper bound for log 3/γ is γ ≥ log(3/2). For the lower bound, E log L_h − E log L_{h−1} = EΦ_h is a conditional entropy given F_h, so it decreases to γ. At h = 18 its value is 0.4054661… (`check.sh`, floating point), and log 3/0.4054662 > 2.7095. Alternatively, [DZ, Theorem 23] (computer-assisted) gives log 2 − d(ν) < 3.48·10⁻¹⁰, and then log 3/γ is within 2.4·10⁻⁹ of log 3/log(3/2).

## 7. Windows seen from one ergodic component

Let 𝓔 be the set of ergodic S-invariant probabilities on X. By the ergodic decomposition theorem the word frequencies along almost every x exist and define e(x) ∈ 𝓔, and μ = ∫ξ dπ(ξ), with π the law of e(x), where e(x) is also the conditional law of x given e(x). No constant is taken from this theorem, and ergodicity of μ is used nowhere. For i ≥ 1 the law of x^{(i)} is at most (4/3)μ by Lemma 2.1(d), so e(x^{(i)}) is defined almost surely. Put Ξ_i = e(x^{(i)}), Ξ = Ξ₀. For ξ ∈ 𝓔 let ξ[2] be the density of 2s, and

Φ(ξ) = log(3/(1+ξ[2])) if Cξ ≠ ξ, Φ(ξ) = 0 if Cξ = ξ; h_back = E_μΦ(Ξ₁). (*Change of law:* Ξ₁ does not have law π, see Lemma 7.3(c).)

This is log 2 times the constant of [IG, Theorem B]. As x has no 111 and no 222, ξ[2] ∈ [⅓,⅔] and Φ ≤ log(9/4).

**Theorem 7.1** (site law). −(1/h) log Ξ[A_h(x)] → log 3 − h_back almost surely and in L^p(μ), p < ∞.

**Theorem 7.2** (component law). For π-almost every ξ and ξ-almost every x, −log ξ[x_{−n}…x_n]/log n → (log 3 − h_back)/γ. The same holds for x₀…x_n and x_{−n}…x₀, and in L^p(μ) with ξ = Ξ.

**Lemma 7.3.** (a) Almost surely Ξ_{i+1} = D_*Ξ_i, where D_*ξ is the law of Δx under the cut law ξ(·|x_{−1}≠x₀). (b) If ξ, ξ₁ ∈ 𝓔 and D_*ξ = D_*ξ₁, then ξ₁ ∈ {ξ, Cξ}. (c) Let i ≥ 1. Given Ξ_{i+1}, the two possible values ξ ≠ Cξ of Ξ_i have probabilities (1+ξ[2])/3 and (2−ξ[2])/3. For i = 0 they are ½, ½.

*Proof.* (a) If the runs of x numbered 0, 1, … start at r₀ ≤ 0 < r₁ < …, then S^jΔx = Δ(S^{r_j}x). So the number of j < N at which Δx shows a word w is, up to 1, the number of run starts in [0,r_N) followed by run lengths w. Divide by N. D_*ξ is ergodic, since it is a factor of the map induced on run starts. (b) [IG, Lemma 2.1]: an ergodic law has one ergodic lift, or two that are exchanged by C. (c) π is C-invariant and D_*C = D_*, so under π the two lifts have equal weight. This is the case i = 0. For i ≥ 1, x^{(i)} has law (2x₀/3)μ by Lemma 2.1(d), so the law of Ξ_i has density ⅔(1+ξ[2]) with respect to π. The densities at ξ and Cξ add to 2. ∎

Let B(ξ) = 0 if Cξ = ξ, and otherwise the sign of ξ[w] − Cξ[w] at the first word w, in a fixed enumeration, where it is not 0. Put B_i = B(Ξ_i). By (b), ξ ↦ (D_*ξ, B(ξ)) is Borel and injective on 𝓔, so by the Lusin–Souslin theorem Ξ_i and (Ξ_{i+1},B_i) generate the same σ-field up to null sets [IG, Lemma 5.1]. By (c), −log P(B_i=β|Ξ_{i+1}) at β = B_i equals Φ(Ξ_i) for i ≥ 1, and it lies in [0, log 2] for i = 0.

*Proof of Theorem 7.1.* *Bayes along the levels.* x^{(i)} is a function of its address (c_i;Z_{i+1},…), and for i ≥ 1 c_i is a coordinate of Z_i. So for i ≥ 1 Ξ_i is one fixed function of (Z_i,Z_{i+1},…), with no dependence on i except through the shift. In particular Ξ_{h+1} is independent of the h-address A_h, and P(A_h=a|Ξ_{h+1}) = 1/(2·3^h). For i ≤ h, Bayes' formula given Ξ_{i+1} reads

P(A_h=a|Ξ_i) = P(A_h=a|Ξ_{i+1})·P(B_i=β|Ξ_{i+1},A_h=a)/P(B_i=β|Ξ_{i+1}) on {B_i=β}.

Multiply over i = h, …, 0 at the observed values. Almost surely, for all h,

−log Ξ[A_h(x)] = log 2 + h log 3 − Σ_{i=0}^{h}J_i + Σ_{i=0}^{h}R_{i,h},  (7.1)

J_i = −log P(B_i=β|Ξ_{i+1}), R_{i,h} = −log P(B_i=β|Ξ_{i+1},A_h) ≥ 0, both at β = B_i.

*The J_i.* J_i = Φ(Ξ_i) for i ≥ 1 is a bounded function on the one-sided shift θ of independent labels, evaluated along an orbit. By Birkhoff's theorem for θ, which is ergodic, (1/h)ΣJ_i → h_back almost surely and in L^p. This is why the constant is the same for almost all components.

*The R_{i,h}.* Let i ≥ 1. The variables c₀, Z₁,…,Z_{i−1} are independent of (Z_i,Z_{i+1},…), which determines Ξ_{i+1}, B_i, Z_i,…,Z_h. So R_{i,h} = −log P(B_i=β|Ξ_{i+1},Z_i,…,Z_h) = Ψ_{h−i+1}∘θ^{i−1} with one sequence Ψ₁, Ψ₂, … of functions. B₁ is a function of all labels, so Ψ_m → 0 almost surely by Lévy's theorem. As in §6, Step 2, Ψ* = sup_mΨ_m satisfies P(Ψ*>t) ≤ 3e^{−t}. Put V_N = sup_{m≥N}Ψ_m, so ‖V_N‖_p → 0. For h > N

0 ≤ (1/h)Σ_{i=1}^{h}R_{i,h} ≤ (1/h)Σ_{i=1}^{h}V_N∘θ^{i−1} + (1/h)Σ_{i=h−N+2}^{h}Ψ*∘θ^{i−1}.

The first average tends to E V_N by Birkhoff's theorem for θ, and the second to 0 for fixed N, since Ψ* is integrable. Let N → ∞. The L^p norm is at most ‖V_N‖_p + (N/h)‖Ψ*‖_p. For i = 0, sup_hR_{0,h} has the same tail bound, so R_{0,h}/h → 0. Divide (7.1) by h. ∎

*Proof of Theorem 7.2.* *Centred windows.* Theorem 6.1(b) is an inclusion of sets at μ-almost every x, so it can be measured with Ξ. Hence −log Ξ[W_n(x)] lies between −log Ξ[A_{h₋}(x)] and −log Ξ[A_{h₊}(x)] for n ≥ n₀(x,ε). Use Theorem 7.1, then ε → 0. A set of full μ-measure has full ξ-measure for π-almost every ξ.

*One-sided windows.* Put κ = (log 3 − h_back)/γ and let C_n(x) = {y ∈ X : y_i = x_i, 0 ≤ i ≤ n}. As C_n(x) ⊇ W_n(x), the limsup is at most κ. Fix a component ξ for which the centred statement holds, and ε > 0. Let G_M be the set of y with ξ[W_m(y)] ≤ m^{−(κ−ε)} for all m ≥ M, and fix M with ξ(G_M) > 0. By Birkhoff's theorem for (X,S,ξ), which is ergodic because ξ is a component, for ξ-almost every x and all large n some site s ∈ [n/3,2n/3] has S^sx ∈ G_M. With m = ⌊n/3⌋, S^sC_n(x) ⊆ W_m(S^sx), so ξ[C_n(x)] ≤ m^{−(κ−ε)} by invariance of ξ. The other side is symmetric.

*L^p.* E[μ(W_n)/Ξ(W_n)] ≤ 1, so −log Ξ(W_n) exceeds −log μ(W_n) by more than t with probability at most e^{−t}. With the tails from §6 all powers of −log Ξ(W_n)/log n are uniformly integrable, and the one-sided quantities are smaller. ∎

**Corollary 7.4.** (a) (site law) The mutual information of x_{−n}…x_n and Ξ, divided by log n, tends to h_back/γ. (b) (component law) If B_h(x) is the set of points with the same pair (U_h,l₀) as x, then −(1/h) log Ξ[B_h(x)] → d(ν) − h_back almost surely. So h_back ≤ d(ν), and the exponent in Theorem 7.2 is at least 1. (c) Suppose μ is not ergodic (this is open). Then h_back ≥ (40/67)h₂(13/27) log 2 = 0.41340… nats, h₂ the binary entropy in bits.

*Proof.* (a) It is E[log Ξ(W_n) − log μ(W_n)], and both logarithms converge in L¹ after division by log n. (b) By Lemma 2.1(a), B_h(x) consists of L_h(x) address sets, one for each offset, and they are shifts of each other. So Ξ[B_h(x)] = L_h(x)·Ξ[A_h(x)]. By Theorems 6.1(a) and 7.1 the limit is log 3 − h_back − γ = d(ν) − h_back. It is ≥ 0, since probabilities are at most 1; hence log 3 − h_back ≥ γ. (c) This is [FL, Corollary 1(b)]. It uses no computation. ∎

**Corollary 7.5 (what the exponent measures).** Let 𝔟 = π{ξ : Cξ = ξ}. Then

d(ν) = h_back + 𝔟 log 2,  (7.2)

so the exponent in Theorem 7.2 is 1 + 𝔟 log 2/γ.
- (a) It is 1 if and only if 𝔟 = 0, that is, if and only if h_back = d(ν).
- (b) If μ is not ergodic, then 𝔟 ≤ 27/67, and the exponent is at most 1 + (27/67) log 2/log(3/2) < 1.6890. So 𝔟 > 27/67 forces μ to be ergodic.
- (c) (component law) Put δ = log 2 − d(ν) ≥ 0. Then δ = (1 − 𝔟) log 2 − h_back, and the mean of (2ξ[2] − 1)² over the law π of ξ is at most 18δ.

By [DZ, Theorem 23], which is computer-assisted, δ < 3.48·10⁻¹⁰, so the mean in (c) is less than 6.3·10⁻⁹. If μ is ergodic, then 𝔟 = 1 and h_back = 0, so d(ν) = log 2 and the exponent is log 3/log(3/2); this case is known from [OR, Theorem 6(b)] with [DZ, Theorem 25].

*Proof.* Put q = 3/2, and let m̄(ξ) = 1 + ξ[2] be the mean letter of ξ. So m̄(ξ) + m̄(Cξ) = 2q, and m̄(ξ) = q if Cξ = ξ. *Change of law:* for i ≥ 1 the law of Ξ_i is not π but σ = (m̄(ξ)/q)·π (proof of Lemma 7.3(c)). As π is C-invariant, σ{Cξ = ξ} = 𝔟 too. E_σ and E_π are means over a component ξ with law σ or π.

*Step 1: γ = E_σ log m̄(ξ).* Let ϱ_j(x) ∈ [1,2] be the mean letter of the j-tile Q_j of x (ϱ₀(x) = x₀). The h-tile of x consists of the runs of x that belong to the (h−1)-tile of x^{(1)}, and the letters of this tile are their lengths. So L_h(x) = L_{h−1}(x^{(1)})·ϱ_{h−1}(x^{(1)}), and with L₀ = 1

log L_h(x) = Σ_{i=1}^{h} log ϱ_{h−i}(x^{(i)}).  (7.3)

Both ends of Q_j recede from site 0 μ-almost surely (Lemma 2.1(c)). So by Birkhoff's theorem inside the component, to the left and to the right, ϱ_j(x) → m̄(e(x)) for μ-almost every x, hence also for μ′-almost every x. Let v_N(x) = sup_{j≥N}|log ϱ_j(x) − log m̄(e(x))| ≤ log 2, so v_N → 0 almost surely. For i ≥ 1, x^{(i)} is one fixed function of (Z_i,Z_{i+1},…), so x^{(1)}, x^{(2)}, … is an orbit of a factor of the shift θ of independent labels, with marginal law μ′. By Birkhoff's theorem for θ, (1/h)Σ_{i≤h} log m̄(Ξ_i) → E_σ log m̄(ξ) almost surely. By (7.3), (1/h) log L_h differs from this average by at most (1/h)Σ_{i≤h}v_N(x^{(i)}) + N log 2/h, which tends to E v_N(x^{(1)}). Let N → ∞, and compare with Theorem 6.1(a).

*Step 2.* If Cξ ≠ ξ, then Φ(ξ) = log(3/m̄(ξ)) = log 2 − log(m̄(ξ)/q). If Cξ = ξ, then Φ(ξ) = 0 = log(m̄(ξ)/q). As Ξ₁ has law σ,

h_back = E_σΦ(ξ) = (1 − 𝔟) log 2 − E_σ log(m̄(ξ)/q) = (1 − 𝔟) log 2 − γ + log q,

by Step 1. Since γ = log 3 − d(ν) and log q = log 3 − log 2, this is (7.2). So (log 3 − h_back)/γ = (γ + 𝔟 log 2)/γ, and (a) follows. (b) By [FL, Theorem A(b)], if μ is not ergodic, then 𝔟 ≤ 27/67. Use γ ≥ log(3/2) and 1 + (27/67) log 2/log(3/2) = 1.68890…. (c) The first claim is (7.2). Put u = (2ξ[2] − 1)/3, so m̄(ξ)/q = 1 + u and u changes its sign under C. By Steps 1 and 2 and the C-invariance of π,

δ = γ − log q = E_π[(1 + u) log(1 + u)] = E_πφ(|u|), φ(z) = ½[(1+z) log(1+z) + (1−z) log(1−z)] ≥ z²/2.  (7.4)

So E_π(2ξ[2] − 1)² = 9E_πu² ≤ 18δ. ∎

*A second proof of Step 1.* Let β_h(x) be the number of 2s minus the number of 1s in Q_h, divided by L_h. By [DZ, Lemma 11.2], δ is the limit of the averages over j ≤ n of the means of φ(|β|/3), where β is this number for the j-fold expansion of a 2, chosen with probability proportional to its length. Under μ let a_h be the mean of φ(|β_h|/3), and a′_h its mean given c_h = 2. With probability ⅓, c_h = 1; then Q_h = Q_{h−1}, and the type of Q_{h−1} is independent of c_h. So a_h = ⅔a′_h + ⅓a_{h−1}, and δ is the limit of the averages of the a′_h. By the proof of [OR, Theorem 6(b)], β_h(x) → 2Ξ[2] − 1 almost surely. So a_h → E_πφ(|u|) by bounded convergence, and a′_h = (3a_h − a_{h−1})/2 has the same limit. This limit is δ. With δ = γ − log q and (1 + u) log(1 + u) as in (7.4), read backwards, this is Step 1.

*Where this was before.* Step 2 is contained in the proof of [SR, Corollary R], version 1.1. Step 1 and (7.2) are not stated there.

Theorem A(ii) is Theorem 7.2 with Corollary 7.5. If μ is ergodic, then π is a point mass at μ = Cμ, so Φ(Ξ₁) = 0, h_back = 0 and 𝔟 = 1.

## 8. Return times

How long does it take until the window around a typical site comes back? Everything in this section is under the site law μ, except Proposition 8.5 and the remark on {1,3}, which are about other systems. For x ∈ X let

t_n(x) = min{t ≥ 1 : S^tx ∈ W_n(x)}, T_h(x) = min{t ≥ 1 : S^tx ∈ A_h(x)}.

So t_n is the first return time of the window x_{−n}…x_n, counted in sites, and T_h that of the h-address. Both are finite almost surely, by Poincaré's recurrence theorem. (T_h is not the table T_v of §2.) Let χ₊(x) and χ₋(x) be the limsup and the liminf of log t_n(x)/log n.

**Theorem 8.1** (site law).
- (a) χ₊ and χ₋ are μ-almost surely constant, and limsup (1/h) log T_h = γχ₊, liminf (1/h) log T_h = γχ₋ almost surely.
- (b) 1 ≤ χ₋ ≤ χ₊ ≤ (log 3 − h_back)/γ = 1 + 𝔟 log 2/γ. So 𝔟 log 2 ≥ γ(χ₊ − 1).
- (c) Suppose that for some ε > 0 the set of x with t_n(x) > n^{1+ε} for infinitely many n has positive μ-probability. Then χ₊ ≥ 1 + ε, and 𝔟 ≥ εγ/log 2 > 0. So there is an ergodic law on X that is invariant under C, and in almost every sequence drawn from such a law both letters have frequency ½.
- (d) If χ₊ − 1 > (27/67) log 2/γ, then μ is ergodic. For this χ₊ ≥ 1.6890 is enough.

It is not proved that χ₊ > 1. Ergodicity of μ is not assumed in (a) and (b), and we do not know whether it implies χ₊ > 1.

**Lemma 8.2** (every x for which the times are finite). (a) T_h(x) ≥ L_h(x). (b) T_{h+r}(x) ≥ T_h(x^{(r)}) for h, r ≥ 0.

*Proof.* (a) If S^tx ∈ A_h(x), t ≥ 1, then the h-tiles of the sites 0 and t have the same length L_h(x), and the two sites have the same offset in them (Lemma 2.1(a)). In one tile this would give t = 0. So the tiles are different and their left ends are t apart. (b) Let S^tx ∈ A_{h+r}(x), t ≥ 1. As in (a), the site t lies in a later r-tile than site 0, say m ≥ 1 tiles further on, and m ≤ t. Then (S^tx)^{(r)} = S^m x^{(r)}, and this point has the h-address of x^{(r)}, because the (h+r)-address of x contains that h-address. So T_h(x^{(r)}) ≤ m ≤ t. ∎

*Proof of Theorem 8.1.* (a) *Windows and addresses.* By Theorem 6.1(b) and since smaller sets have later returns, T_{h₋}(x) ≤ t_n(x) ≤ T_{h₊}(x) for n ≥ n₀(x,ε). As n grows, h₋ and h₊ take every large integer value. Let ε → 0. *Constancy.* Write x^{(i)} = G(θ^{i−1}Z) for i ≥ 1, Z = (Z₁,Z₂,…), and f(z) = limsup (1/h) log T_h(G(z)). By Lemma 8.2(b) with r = 1, f(θz) ≤ f(z). So θ^{−1}{f ≥ c} ⊆ {f ≥ c}, and both sets have the same probability. Hence {f ≥ c} is θ-invariant up to a null set, and has probability 0 or 1, for every rational c. So f is constant almost surely. G(Z) has law μ′, which has the same null sets as μ. The proof for the liminf is the same. The shift S need not be ergodic for this.

(b) The lower bound is Lemma 8.2(a) with Theorem 6.1(a). For the upper bound, x has law ξ given Ξ = ξ, and ξ is ergodic. So by Kac's lemma [Kac] the mean of T_h, given Ξ and the address A_h(x), is 1/Ξ[A_h(x)]. By Markov's inequality T_h > h²/Ξ[A_h(x)] has probability at most h^{−2}. By Borel–Cantelli and Theorem 7.1, limsup (1/h) log T_h ≤ log 3 − h_back almost surely. Use Corollary 7.5.

(c) On this set χ₊(x) ≥ 1 + ε, so χ₊ ≥ 1 + ε by (a), and (b) gives the bound for 𝔟. If 𝔟 > 0, then some component of μ is invariant under C. (d) By (b), 𝔟 > 27/67, so μ is ergodic by Corollary 7.5(b). As γ ≥ log(3/2), (27/67) log 2/γ < 0.6890. ∎

**Theorem 8.3 (a test shell by shell; site law).** For c > 0 and l ≥ 1 let E_l(c) be the event that T_h > e^{ch} for some h with 2^l ≤ h < 2^{l+1}. Then

γχ₊ = sup{c ∈ (0, log 3] : Σ_l μ(E_l(c)) = ∞}.

So if for some c with γ < c ≤ log 3 and some a > 0 each shell [2^l, 2^{l+1}) with l large contains one h with μ(T_h > e^{ch}) ≥ a/l, then χ₊ ≥ c/γ > 1 and 𝔟 log 2 ≥ c − γ.

*Proof.* *≤.* Let 0 < c < γχ₊; then c < log 3 by Theorem 8.1(b). Almost surely infinitely many E_l(c) occur, so the sum diverges by the first Borel–Cantelli lemma.

*≥.* Let 0 < c ≤ log 3 with a divergent sum. Put N = 2^l, M = ⌊e^{2cN}⌋ and Ẽ_l = E_l(c) ∩ {Q_{6N} ⊇ [−M,M]}. By Lemma 2.1(b), μ(E_l(c) ∖ Ẽ_l) ≤ 2M(2/3)^{6N} ≤ 2e^{−0.23N}, since 2 log 3 − 6 log(3/2) < −0.23. This is summable, so Σμ(Ẽ_l) = ∞. For h < 2N the event T_h > e^{ch} depends on the h-addresses of the sites 0, …, ⌊e^{ch}⌋ ≤ M only. If Q_{6N} contains these sites, the addresses are read inside it. So Ẽ_l is determined by (c₀; Z₁,…,Z_{6N}).

Fix 0 < η < 1 and put r_l = ⌈ηN⌉, F_l = {x^{(r_l)} ∈ Ẽ_l}. The address of x^{(r)} is (c_r; Z_{r+1},…), and c_r is a coordinate of Z_r. So F_l depends on Z_{r_l}, …, Z_{r_l+6N} only. *Change of law:* x^{(r_l)} has law μ′ ≥ ⅔μ, so μ(F_l) ≥ ⅔μ(Ẽ_l). Choose an integer k with (2^k − 1)η ≥ 8. Then r_{l+k} ≥ ηN + 8N > r_l + 6N. So for l in one residue class mod k the F_l depend on disjoint sets of labels and are independent. In some class the sum of their probabilities diverges, so by the second Borel–Cantelli lemma infinitely many F_l occur almost surely. On F_l there is h ∈ [N,2N) with T_{h+r_l}(x) ≥ T_h(x^{(r_l)}) > e^{ch} by Lemma 8.2(b), and h + r_l ≤ (1+η)h + 1. So γχ₊ ≥ c/(1+η). Let η → 0. The last claim follows with Theorem 8.1(b). ∎

**Theorem 8.4 (late returns of types; site law).** Number the h-tiles of x from left to right, Q_h having the number 0, and let τ_h(x) ≥ 1 be the least number of an h-tile to the right of Q_h with the same type and the same first letter, that is, the same pair (U_h,l₀). Suppose that for some α > 0 and a > 0, μ(τ_h > e^{αh}) ≥ a for infinitely many h. Then χ₊ ≥ 1 + α/γ, and so 𝔟 ≥ α/log 2.

The hypothesis is not proved. The bound for 𝔟 alone is [SR, Corollary R(c)]; the bound for χ₊ is new.

*Proof.* Let D_h be the set of points at whose site 0 an h-tile starts. An (i+1)-tile starts at one in m̄(Ξ_{i+1}) of the i-tiles of x, in the mean along x (compare the proof of Lemma 7.3(a)). So Ξ[D_h] = Π_{i=1}^{h} 1/m̄(Ξ_i), and by Birkhoff's theorem for θ and Step 1 of Corollary 7.5, −(1/h) log Ξ[D_h] → γ almost surely. *This rate belongs to the component; the mean μ[D_h] = (2/3)^h has the rate log(3/2) ≤ γ.*

Let 0 < ε < α/2 and T = e^{(γ+α−2ε)h}. The first return to the h-address takes place in the tile number τ_h, so τ_h tiles start in (0,T_h]. Given Ξ, the mean number of h-tiles that start in (0,T] is at most T·Ξ[D_h]. If Ξ[D_h] ≤ e^{−(γ−ε)h}, then by Markov's inequality the conditional probability of {T_h ≤ T, τ_h > e^{αh}} is at most T·Ξ[D_h]·e^{−αh} ≤ e^{−εh}. So μ(T_h > T) ≥ a − o(1) along the given h. Hence with probability at least a, T_h > e^{(γ+α−2ε)h} for infinitely many h. By Theorem 8.1(a), γχ₊ ≥ γ + α − 2ε. Let ε → 0 and use Theorem 8.1(b). ∎

*Order of the conditions.* The hypothesis of Theorem 8.4 is the condition in [SR, Theorem R(b)], and by [SR, Section 7] the conditions in Corollary U(a), in (2.1) and in Corollary 9(c) of that note imply it. So each of them gives χ₊ > 1, and χ₊ > 1 gives 𝔟 > 0. One case has a number. Let U(h,r) be the probability that the pair (U_h,l₀) occurs only once in Q_{h+r}. If for some θ > 0 the numbers U(h,⌈θh⌉) do not tend to 0, then χ₊ ≥ 1 + θ, by [SR, Theorem R(c)] and Theorem 8.4 for every α < θγ. For θ ≥ 0.689 this exceeds the bound in Theorem 8.1(d), so μ is ergodic, as in [SR, Corollary R(d)]. We do not know whether either implication can be reversed.

**What cannot prove χ₊ > 1.** In the upper bound of Theorem 8.1(b) we used only Kac's lemma. Could equal masses, equal scaling at all levels and Kac's lemma also give a lower bound above 1? The next example says no.

**Proposition 8.5 (a control; its own invariant law m).** There are a uniquely ergodic system (Ω,S,m), finite partitions 𝒫₁, 𝒫₂, … of Ω, each finer than the one before, and tilings of every orbit by h-tiles of length exactly 4^h, such that every atom of 𝒫_h has mass 1/(2·12^h), the first return map to the starts of 1-tiles is isomorphic to (Ω,S,m), and for m-almost every ω the first return time T_h(ω) to the atom of 𝒫_h that contains ω satisfies (1/h) log T_h → log 4.

So the return exponent, in the scale of the tile lengths, is 1, while the exponent of the masses is log 12/log 4 = 1.7925 (rounded). The system does not come from words, and we do not claim a version with windows in place of the atoms.

*Proof.* *The system.* Let Y be the two-sided shift space of the substitution + ↦ +++−, − ↦ −−−+, which is primitive, with its only invariant law m_Y. Let ℤ₃ be the 3-adic integers with Haar measure, Ω = Y × ℤ₃, m the product, and S(y,s) = (Sy, s + y₀), y₀ = ±1.

*Unique tiling.* Every y is cut into blocks eeeē, e = ±. In such a block the letters in places 2 and 3 differ and those in places 0, 1, 2 agree. A second cutting, shifted by 1 or 2 places, would force the letters in places 2 and 3 to agree. One shifted by 3 places would force those in places 1 and 2 of the next block to differ. So the cutting is unique, and the four sets of y given by the place of site 0 in its block have mass ¼ each, because S permutes them. The row y^{(1)} of the letters e has an invariant law on Y, that is m_Y, and is independent of the place d₀ of site 0. Iterate. So y is tiled by h-tiles of length 4^h with letters y^{(h)}. The digits d_i ∈ {0,1,2,3}, the place of the i-tile of site 0 in its (i+1)-tile, are independent and uniform. By the symmetry e ↦ −e, y^{(h)}₀ is ± with probability ½, independently of d₀, …, d_{h−1}. Let 𝒫_h be given by (d₀,…,d_{h−1}; y^{(h)}₀; s mod 3^h). As eeeē has sum 2e, an h-tile with letter e has sum 2^he.

*The first level.* If s₀ is the value of s at the start of the 1-tile of site 0, put s₁ = s₀/2. From one start to the next s₀ grows by 2y^{(1)}₀. So on the starts of 1-tiles (y,s) ↦ (y^{(1)},s₁) carries the first return map to S and the conditioned law to m.

*Unique ergodicity.* It is enough that S is ergodic for m (Furstenberg's theorem on group extensions [Fu]). The reason is short. Let S be ergodic for m, and let G be the set of points generic for m, so m(G) = 1. The maps (y,s) ↦ (y,s+a), a ∈ ℤ₃, are continuous, commute with S and preserve m, so they preserve G. Hence G = Y₀ × ℤ₃ with m_Y(Y₀) = 1. An ergodic S-invariant law on Ω projects to m_Y, the only invariant law of Y, so it gives G the mass 1 and is equal to m.

Now suppose that S is not ergodic for m. Expand a nonconstant invariant function in characters of ℤ₃. The coefficient of some nontrivial character is not 0, since Y is ergodic; its absolute value is invariant, hence constant, and we may take it to be 1. So for some k ≥ 1 and some integer c not divisible by 3 there is a measurable f: Y → ℂ, |f| = 1, with f(Sy)/f(y) = exp(2πi·c·y₀/3^k) almost everywhere. Let B_h = {d_h ≤ 1}, of mass ½. On B_h the next h-tile has the same letter as that of site 0. So S^{4^h}y has the same h-tile and offset as y, and the letters y_i, 0 ≤ i < 4^h, have the sum ±2^h. Let f_h be the conditional mean of f given (d₀,…,d_{h−1}; y^{(h)}₀). Both ends of the h-tile of site 0 recede almost surely, so f_h → f in L¹. And f_h(S^{4^h}y) = f_h(y) on B_h, so ∫_{B_h}|f(S^{4^h}y) − f(y)| ≤ 2‖f − f_h‖₁ → 0. But on B_h the integrand is |exp(±2πi·c·2^h/3^k) − 1| ≥ 2 sin(π/3^k), a contradiction.

*Returns.* Let j(y) be the least j ≥ 1 with y_j = y₀ and y₀ + … + y_{j−1} = 0. If j has these properties for y^{(h)}, then S^{4^hj}(y,s) lies in the atom of (y,s): the tile letter and the offset are the same, and s has changed by 2^h·0. So 4^h ≤ T_h(y,s) ≤ 4^h·j(y^{(h)}), the lower bound as in Lemma 8.2(a). For the same reason j(y) ≤ 4^i·j(y^{(i)}). If d_i = 2 and d_{i+1} = 0, then y^{(i)} continues from site 0 with e, ē, e, so j(y^{(i)}) = 2. These events have probability 1/16 and are independent for i = 0, 2, 4, …. So m_Y(j > 2·4^k) ≤ (15/16)^{⌊k/2⌋+1}. As y^{(h)} has law m_Y, the same bound holds for j(y^{(h)}). With k = ⌊εh⌋ it is summable in h, so by Borel–Cantelli (1/h) log j(y^{(h)}) → 0 almost surely. ∎

*Remark (the alphabet {1,3}; law μ₁₃ of §4).* There the returns are as early as possible. All letters are odd, so row i of an h-tile, i < h, has an odd number of runs, and all first letters change from each h-tile to the next. So the type and the first letter of Q_h return at the h-tile with number j, the least even j ≥ 2 with x^{(h)}_j = x^{(h)}₀. For h ≥ 1 the law of j does not depend on h, and by Kac's lemma for X × {0,1} it has a finite mean. So, counted in h-tiles, returns stay bounded in probability. Counted in sites, (1/h) log T_h has the same almost sure limit as (1/h) log L_h. Indeed the latter has an almost sure limit γ₁₃ by Steps 1 and 2 of the proof of Theorem 6.1(a), which use only independent labels, and γ₁₃ > 0, since of four consecutive letters of a row at least one is a 3. Almost surely j ≤ h² for large h, by Borel–Cantelli. Lemma 6.3 holds for every shift-invariant law, and with the factor 2h² for the number of neighbours it bounds the lengths of these tiles by e^{(γ₁₃+ε)h}. And T_h ≥ L_h as in Lemma 8.2(a). The left inclusion in Theorem 6.1(b) holds with the same proof, so almost surely t_n(x) ≤ n^{1+ε} for every ε > 0 and all large n. (We do not claim a lower bound for t_n over {1,3}.) So a proof of χ₊ > 1 over {1,2} has to use something that fails over {1,3}, for instance that 2 is even.

**Different words in a block (site law).** For ε > 0 and n ≥ 1 put M = ⌈n^{1+ε}⌉, and let V_n(ε) be the mean, for x ∼ μ, of the number of different words among x_i…x_{i+n−1}, 0 ≤ i < M, divided by M.

**Corollary 8.6.**
- (a) Suppose that for some ε > 0 and η > 0, V_n(ε) ≥ η for infinitely many n. Then χ₊ ≥ 1 + ε and 𝔟 ≥ εγ/log 2, so an ergodic law on X invariant under C exists. If moreover ε > (27/67) log 2/γ, for which ε = 0.689 suffices, then μ is ergodic, and in almost every sequence drawn from μ both letters have frequency ½.
- (b) V_n(ε) → 0 for every ε > χ₊ − 1. So if 𝔟 = 0, then V_n(ε) → 0 for every ε > 0. In any case V_n(ε) → 0 for ε ≥ 1.7096.
- (c) Let ε₁, ε₂ and ε₃ be the suprema of the ε > 0 for which, respectively, limsup_n V_n(ε) > 0, limsup_n μ(t_n > n^{1+ε}) > 0, and limsup_h μ(τ_h > e^{εγh}) > 0 (0 if there is no such ε). Then ε₁ = ε₂ = ε₃ ≤ χ₊ − 1.

It is not proved that the hypothesis of (a) holds for any ε. By (c) it holds for some ε, η > 0 if and only if the hypothesis of Theorem 8.4 holds for some α, a > 0. We do not know whether ε₁ = χ₊ − 1: if 0 < ε < χ₊ − 1, then almost surely t_n > n^{1+ε} for infinitely many n, but the probability for a single n may still tend to 0. V_n(ε) is a mean over x ∼ μ; nothing follows for K.

*Proof.* Let r_n(x) ≥ 1 be the least t with x_{t+i} = x_i for 0 ≤ i < n. *These windows are one-sided, those of t_n are centred.* Two facts connect them: r_n(x) ≤ t_n(x), since x_{−n}…x_n contains x₀…x_{n−1}; and by invariance t_n has the same law under μ as r_{2n+1}. Count each word of the block at its last starting place. The place i is the last one of its word if and only if r_n(S^ix) > M − 1 − i. So by invariance

V_n(ε) = (1/M)·Σ_{0≤k<M} μ(r_n > k).  (8.1)

(a) The terms in (8.1) do not increase with k, and at most ηM/2 + 1 of the k are ≤ ηM/2. So V_n(ε) ≥ η gives η ≤ η/2 + 1/M + μ(r_n > ηM/2), and for large n

μ(t_n > (η/2)n^{1+ε}) ≥ μ(r_n > (η/2)n^{1+ε}) ≥ η/3.  (8.2)

As this holds for infinitely many n, with probability at least η/3 the event t_n > (η/2)n^{1+ε} occurs for infinitely many n. By Theorem 8.1(a), χ₊ ≥ 1 + ε. The rest is Theorem 8.1(b), (d), the invariance of μ under C, and (27/67) log 2/γ < 0.6890.

(b) The first claim is (a) read backwards. If 𝔟 = 0, then χ₊ = 1. Always χ₊ − 1 ≤ log 2/log(3/2) < 1.7096.

(c) *ε₁ ≤ χ₊ − 1* is (a). *ε₁ = ε₂.* If k < M, then k < n^{1+ε}, so V_n(ε) ≥ μ(r_n > n^{1+ε}) by (8.1). With (8.2), ε₁ does not change if V_n(ε) is replaced by μ(r_n > n^{1+ε}). Now r_n does not decrease in n. So μ(t_n > n^{1+ε}) = μ(r_{2n+1} > n^{1+ε}) gives ε₂ ≤ ε₁, and with m = ⌊n/2⌋, μ(t_m > m^{1+ε}) ≥ μ(r_n > n^{1+ε}) gives ε₁ ≤ ε₂.

*ε₃ ≤ ε₂.* Let μ(τ_h > e^{αh}) ≥ a > 0 for infinitely many h, 0 < ε < α/γ, and let ε′ > 0 be small. By the proof of Theorem 8.4, μ(T_h > e^{(γ+α−2ε′)h}) ≥ a − o(1) along these h. Let n be the least number with h₋ = h in Theorem 6.1(b), taken with ε′. So (1 − ε′) log n < γ(h+1), and t_n ≥ T_h except with probability o(1). If ε′ is small enough, then n^{1+ε} ≤ e^{(γ+α−2ε′)h} for large h, so μ(t_n > n^{1+ε}) ≥ a − o(1).

*ε₂ ≤ ε₃.* We first show that for i ≥ 1 and A > 0 the mean of |Q_h^{[i]}|, taken over the event L_h ≤ A only, is at most A. Let every x with L_h ≤ A send mass 1 from site 0 to each site of Q_h^{[i]}. The mean mass sent is this mean. By invariance it is the mean mass received at site 0, which comes from the sites of the single tile Q_h^{[−i]}, and only if there are at most A of them. Now let μ(t_n > n^{1+ε}) ≥ a > 0 for infinitely many n, let 0 < α < εγ, and let ε′ > 0 be small. Take h = h₊ in Theorem 6.1(b) with ε′. So T_h ≥ t_n except with probability o(1), and (1 + ε′) log n > γ(h − 1). If ε′ is small enough, then n^{1+ε} ≥ e^{(γ+α+3ε′)h} for large h. Put A = e^{(γ+ε′)h} and k = ⌊e^{αh}⌋; so L_h ≤ A except with probability o(1). If τ_h ≤ k and L_h ≤ A, then the sites 0, …, T_h lie in the tiles with the numbers 0, …, k, and T_h ≤ L_h + Σ_{1≤i≤k}|Q_h^{[i]}|, which over the event L_h ≤ A has mean at most (k+1)A ≤ 2e^{(γ+α+ε′)h}. So by Markov's inequality the probability of {L_h ≤ A, τ_h ≤ k, T_h > e^{(γ+α+3ε′)h}} is at most 2e^{−2ε′h}. Hence μ(τ_h > e^{αh}) ≥ a − o(1) for infinitely many h. ∎

**Dictionary to [SR].** That note uses other letters.

| here | in [SR] |
|---|---|
| μ, Dekking's law on sites | ν |
| ν, the law of orientations of §6, dimension d(ν) | ω, dimension d |
| type and first letter, (U_h,l₀) | type T_h |
| h-tile Q_h | h-cell |
| Cξ = ξ; Cξ ≠ ξ | ξ is balanced (D_*ξ is free); D_*ξ is locked |
| 𝔟, δ | the same numbers 𝔟, δ |
| τ_h, counted in tiles | τ_h |
| T_h(x), t_n(x), counted in sites; χ₊, χ₋ | not used |
| γ | α ln 2; the letter γ is a free parameter there |
| entropies in nats, log = natural logarithm | entropies in bits, log = log₂ |

The constant λ₊ of Theorem B is a growth rate of lengths and has nothing to do with χ₊.

## 9. What is not proved

- Whether 𝔟 > 0, whether χ₊ > 1, and whether the hypothesis of Theorem 8.3, of Theorem 8.4 or of Corollary 8.6(a) holds for {1,2}. Section 8 gives sufficient conditions only.
- Whether μ is ergodic. The two cases of Theorem A(ii) are both consistent with everything proved here, and the theorem is not a numerical test.
- Whether d(ν) = log 2, λ₊ = 3/2, or either exponent equals log 3/log(3/2). The exponents s(r) are not known in closed form. No rate of convergence is given.
- Nothing about exceptional points or exceptional components. In particular nothing about K: neither the density of 1s in K, nor Dekking's conjecture that every smooth word occurs in K. If that conjecture holds, Theorem 3.1 applies to the factors of K; otherwise we claim nothing there.
- The sharp exponent of A_n in §4, and the limit of E(n)/s(n) in §3.

## 10. Credits

We searched our own public notes, a bibliography of the Kolakoski literature and, briefly, the web. "We did not find" refers to this.

- **The law.** μ, its word masses (1.1) and its invariance are Dekking's [De]; Sing [S, Theorem 3.1] has the law for every two-letter alphabet, including {1,3}. For addresses see also [MWW, Proposition 3.1] and [SH]. The uniform law of type and position is in [IG, Lemma 1.6].
- **Bispecial words and §3.** The descent of Lemma 2.3 without masses, the shapes strong and neutral, and the absence of weak words are due to Weakley [W] and Cassaigne and Henry [CH, Lemma 3.5, Corollary 3.7, Lemma 3.8]. The formula s(n) = 1 + (number of strong words of length < n) is, for smooth words, already the method of Weakley [W], and in general Cassaigne's [CH, Theorem 1.5]. That minimal forbidden words are the words avb with v bispecial is in Fédou and Fici [FF, Remark 6], who count them by height. New here, as far as we found, are the masses in the tables, the alternation along suffixes and the count of fair words. Given the items above, Theorem 3.1 is a short consequence. We have not read [W]; we know it from [CH] and from a summary of its review. It counts smooth words by the lengths of the strong words of each height, so the first sum in (5.2) may already be there.
- **§4.** The fork walk is the random walk on the prefix tree of a factorial language studied by Petrova and Shur [PS] (abstract and introduction read), applied to 𝓛; their examples are regular and power-free languages. The singularity of two product laws is classical (Kakutani). We did not find the exact stopped sum, the coding of the fork walk, or the identity μ₁₃ = λ₁₃.
- **§5.** Proposition 5.1 is the power-sum form of known second-difference identities, for complexity (Cassaigne) and for block entropy (Crutchfield and Feldman [CF]); B_r ≥ 0 is the subadditivity of Tsallis entropy. The method for the exponent (pressure and tilting) is standard. Both embeddings of Step 1, for the tree of ε, are in [DZ, Remark 10.2]. The complexity bound of [CH] and the inequality of power means already give an upper bound for −log S_r(n)/log n close to (r−1) log 3/log(3/2). We did not find (5.1), (5.3), or an exponent for power sums of μ. The novelty is small.
- **§6.** The convergence in probability in Theorem 6.1 follows from [DZ, Theorem 22(b)] and Lemmas 2.1, 6.2 and 6.3. The formula for E log L_h is (9) of [OR], and Step 2 uses the method of [DZ, Theorem 21(a)], which is Breiman's argument with a maximal inequality. New, as far as we found, are the almost sure statement along the ancestors of one site, the passage to a fixed spatial radius, and the enclosure (b).
- **§7.** [IG, Theorem B] has the mean rate; Theorem 7.1 sharpens it to an almost sure limit. The inequality h_back ≤ d(ν) also follows in mean from [IG, Theorem B]. The zero–one law that makes the constant the same for almost all components is contained in [KC, Theorem 6]. The limit is not the Shannon–McMillan–Breiman theorem: S has zero entropy on X. We did not find Theorem 7.2. For Corollary 7.5 see the remarks after its proof.
- **§8.** That a return time is at most the inverse of the mass, on the exponential scale, is the standard consequence of Kac's lemma. That it can be much smaller is also known: Galatolo, Rousseau and Saussol [GRS, Theorem 23 and the remark after its proof] have skew products (toral extensions of expanding maps) whose lower recurrence exponent is smaller than the dimension of the measure. We did not find return exponents for Dekking's law, Corollary 8.6 (counting words at their last occurrence is standard), or an example like Proposition 8.5 with equal masses and exact self-similarity. This rests on two short web searches.

## References

- [CF] J. P. Crutchfield, D. P. Feldman, *Regularities unseen, randomness observed: levels of entropy convergence*, Chaos 13 (2003); arXiv:cond-mat/0102181.
- [CH] J. Cassaigne, R. Henry, *The complexity of smooth words over binary alphabets*, preprint, arXiv:2603.10733v6.
- [De] F. M. Dekking, *What is the long range order in the Kolakoski sequence?*, in *The Mathematics of Long-Range Aperiodic Order*, NATO ASI Ser. C 489, Kluwer, 1997, 115–125 (read in the preprint version, Report 95-100, Delft University of Technology, 1995).
- [FF] J.-M. Fédou, G. Fici, *Automata and differentiable words*, Theoret. Comput. Sci. 443 (2012), 46–62; arXiv:1102.0913.
- [Fu] H. Furstenberg, *Strict ergodicity and transformation of the torus*, Amer. J. Math. 83 (1961), 573–601.
- [GRS] S. Galatolo, J. Rousseau, B. Saussol, *Skew products, quantitative recurrence, shrinking targets and decay of correlations*, arXiv:1109.1912.
- [Kac] M. Kac, *On the notion of recurrence in discrete stochastic processes*, Bull. Amer. Math. Soc. 53 (1947), 1002–1010.
- [MWW] A. C. Mitchell, J. J. Walton, M. F. Whittaker, *Self-similarity and chain mixing of the full Kolakoski shift*, preprint, arXiv:2611.06878.
- [PS] E. A. Petrova, A. M. Shur, *Branching frequency and Markov entropy of repetition-free languages*, arXiv:2105.02750.
- [S] B. Sing, *More Kolakoski sequences*, Integers 11B (2011), A14; arXiv:1009.4061.
- [W] W. D. Weakley, *On the number of C^∞-words of each length*, J. Combin. Theory Ser. A 51 (1989), 55–62. Not read; cited through [CH].
- Our public notes: [FL] `structure/free-levels`, [DZ] `structure/dekking-zero-one`, [IG] `entropy/information-gap`, [KC] `measures/keane-criteria`, [OR] `measures/one-ray`, [SH] `structure/smooth-hull`, [SR] `structure/short-returns` (version 1.2).
