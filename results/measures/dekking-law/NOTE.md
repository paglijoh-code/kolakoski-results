# The size of windows under Dekking's law on smooth words

**Author:** Johnny Paglino

**Abstract.** A two-sided sequence over {1,2} is smooth if its sequence of run lengths, the run lengths of that, and so on, are all sequences over {1,2}. Dekking's law μ is a shift-invariant probability on the smooth sequences, conjectured by Dekking to be the only one. We compute how the μ-probability of the window x_{−n}…x_n decays. For a typical x it is n^{−e+o(1)} with one constant e, 2.7095 < e < 2.7096. Inside an ergodic component of μ the exponent is again one constant, the same for almost all components; it equals e if μ is ergodic and is below 1.8624 if it is not. The probability that independent samples from μ agree on n sites has an exact finite formula and decays like a power of n, whose exponent is given by the moments of tile lengths. Two further results accompany this: the number of minimal forbidden words is counted exactly by evenly split forks, and the probability of a word under μ is compared, with an exact formula, with its probability under the walk that chooses each free letter by a fair coin. Nothing here decides whether μ is ergodic, and nothing is proved about the Kolakoski sequence K.

**Status.** Proved, with the cited inputs; checked by independent referees part by part and once as a whole, and all their repairs are applied; no database of mathematical reviews was searched, and Weakley (1989) was not read. Some passages were supplied by a referee or written for this note; a further referee has checked them. `check.sh` tests the finite statements; one numerical bound (2.7095) uses a floating-point sum, or alternatively a cited computer-assisted theorem.

**Disclosure.** This result was discovered with AI research tools, directed by the author. The proofs were checked by independent AI referees.

**Conventions.** Logarithms are natural and entropies are in nats. (Our note [IG] uses bits; its constant h_back must be multiplied by log 2.) x̄ is the complement of a word x (1 ↔ 2), C the complement map, S the shift.

---

## 1. Results

*Why this law.* Dekking conjectured that μ is the only shift-invariant probability on X, the set of two-sided smooth sequences. If so, every word w has frequency μ[w] in every smooth sequence, in particular in K. So the masses of μ are the expected frequencies, and Theorem A says how rare a typical long window is. It also puts the weaker question, whether μ is ergodic, in the form of a gap: if, with positive μ-probability, the window x_{−n}…x_n occurs in x with frequency at most n^{−1.8624} for infinitely many n, then μ is ergodic.

*Either, or.* Draw x from μ and ask how often its own window x_{−n}…x_n occurs in x. For μ-almost every x this frequency is n^{−κ+o(1)}, and there are two cases. If μ is ergodic, then κ > 2.7095. If μ is not ergodic, then κ < 1.8624. Nothing in between is possible. Which case holds is open. These are limits without a rate, so no finite sample decides between them, and they say nothing about a single given sequence such as K.

*Definitions.* Δx is the sequence of run lengths of x, the run through site 0 getting index 0. For a finite word w with all runs of length ≤ 2, w′ is the word of its run lengths with the first and the last letter deleted if they are 1. A word is *smooth* if it can be differentiated in this way down to the empty word ε. For a smooth w ≠ ε let D(w) be the largest D with w^{(D)} ≠ ε. Dekking's law [De] is given by

μ[w] = 1/((1+|w^{(D)}|)·3^D), D = D(w), for smooth w ≠ ε, and μ[w] = 0 otherwise.  (1.1)

Two constants occur. d(ν) ≤ log 2 is the dimension of the orientation law ν of §6, and γ = log 3 − d(ν) ≥ log(3/2). It is open whether d(ν) = log 2. h_back ≥ 0 is the information about the ergodic component of x that its address gives per level (§7).

**Theorem A (typical windows).** Let x have law μ (site 0 is a typical site).
- (i) Almost surely D(x_{−n}…x_n)/log n → 1/γ and −log μ[x_{−n}…x_n]/log n → log 3/γ, and 2.7095 < log 3/γ ≤ log 3/log(3/2) = 2.70951….
- (ii) Let ξ be the ergodic component of μ that contains x. Almost surely −log ξ[x_{−n}…x_n]/log n → (log 3 − h_back)/γ. If μ is ergodic, then ξ = μ and h_back = 0. If μ is not ergodic, this exponent is less than 1.8624. (ξ[x_{−n}…x_n] is the frequency of the window in x itself.)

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

**Corollary 7.4.** (a) (site law) The mutual information of x_{−n}…x_n and Ξ, divided by log n, tends to h_back/γ. (b) (component law) If B_h(x) is the set of points with the same pair (U_h,l₀) as x, then −(1/h) log Ξ[B_h(x)] → d(ν) − h_back almost surely. So h_back ≤ d(ν), and the exponent in Theorem 7.2 is at least 1. (c) Suppose μ is not ergodic (this is open). Then h_back ≥ ½h₂(4/9) log 2 = 0.34348… nats, h₂ the binary entropy in bits, and the exponent in Theorem 7.2 is less than 1.8624.

*Proof.* (a) It is E[log Ξ(W_n) − log μ(W_n)], and both logarithms converge in L¹ after division by log n. (b) By Lemma 2.1(a), B_h(x) consists of L_h(x) address sets, one for each offset, and they are shifts of each other. So Ξ[B_h(x)] = L_h(x)·Ξ[A_h(x)]. By Theorems 6.1(a) and 7.1 the limit is log 3 − h_back − γ = d(ν) − h_back. It is ≥ 0, since probabilities are at most 1; hence log 3 − h_back ≥ γ. (c) By [IG, Lemma 3.3 and Theorem B], at least half of the components (for π) are not C-invariant, and h_back ≥ ½h₂(4/9) log 2. This uses no computation. As γ ≥ log(3/2), the exponent is at most (log 3 − 0.34348)/log(3/2) < 1.8624. ∎

Theorem A(ii) is Theorem 7.2 with Corollary 7.4(c). If μ is ergodic, then π is a point mass at μ = Cμ, so Φ(Ξ₁) = 0 and h_back = 0.

## 8. What is not proved

- Whether μ is ergodic. The two cases of Theorem A(ii) are both consistent with everything proved here, and the theorem is not a numerical test.
- Whether d(ν) = log 2, λ₊ = 3/2, or either exponent equals log 3/log(3/2). The exponents s(r) are not known in closed form. No rate of convergence is given.
- Nothing about exceptional points or exceptional components. In particular nothing about K: neither the density of 1s in K, nor Dekking's conjecture that every smooth word occurs in K. If that conjecture holds, Theorem 3.1 applies to the factors of K; otherwise we claim nothing there.
- The sharp exponent of A_n in §4, and the limit of E(n)/s(n) in §3.

## 9. Credits

We searched our own public notes, a bibliography of the Kolakoski literature and, briefly, the web. "We did not find" refers to this.

- **The law.** μ, its word masses (1.1) and its invariance are Dekking's [De]; Sing [S, Theorem 3.1] has the law for every two-letter alphabet, including {1,3}. For addresses see also [MWW, Proposition 3.1] and [SH]. The uniform law of type and position is in [IG, Lemma 1.6].
- **Bispecial words and §3.** The descent of Lemma 2.3 without masses, the shapes strong and neutral, and the absence of weak words are due to Weakley [W] and Cassaigne and Henry [CH, Lemma 3.5, Corollary 3.7, Lemma 3.8]. The formula s(n) = 1 + (number of strong words of length < n) is, for smooth words, already the method of Weakley [W], and in general Cassaigne's [CH, Theorem 1.5]. That minimal forbidden words are the words avb with v bispecial is in Fédou and Fici [FF, Remark 6], who count them by height. New here, as far as we found, are the masses in the tables, the alternation along suffixes and the count of fair words. Given the items above, Theorem 3.1 is a short consequence. We have not read [W]; we know it from [CH] and from a summary of its review. It counts smooth words by the lengths of the strong words of each height, so the first sum in (5.2) may already be there.
- **§4.** The fork walk is the random walk on the prefix tree of a factorial language studied by Petrova and Shur [PS] (abstract and introduction read), applied to 𝓛; their examples are regular and power-free languages. The singularity of two product laws is classical (Kakutani). We did not find the exact stopped sum, the coding of the fork walk, or the identity μ₁₃ = λ₁₃.
- **§5.** Proposition 5.1 is the power-sum form of known second-difference identities, for complexity (Cassaigne) and for block entropy (Crutchfield and Feldman [CF]); B_r ≥ 0 is the subadditivity of Tsallis entropy. The method for the exponent (pressure and tilting) is standard. Both embeddings of Step 1, for the tree of ε, are in [DZ, Remark 10.2]. The complexity bound of [CH] and the inequality of power means already give an upper bound for −log S_r(n)/log n close to (r−1) log 3/log(3/2). We did not find (5.1), (5.3), or an exponent for power sums of μ. The novelty is small.
- **§6.** The convergence in probability in Theorem 6.1 follows from [DZ, Theorem 22(b)] and Lemmas 2.1, 6.2 and 6.3. The formula for E log L_h is (9) of [OR], and Step 2 uses the method of [DZ, Theorem 21(a)], which is Breiman's argument with a maximal inequality. New, as far as we found, are the almost sure statement along the ancestors of one site, the passage to a fixed spatial radius, and the enclosure (b).
- **§7.** [IG, Theorem B] has the mean rate; Theorem 7.1 sharpens it to an almost sure limit. The inequality h_back ≤ d(ν) also follows in mean from [IG, Theorem B]. The zero–one law that makes the constant the same for almost all components is contained in [KC, Theorem 6]. The limit is not the Shannon–McMillan–Breiman theorem: S has zero entropy on X. We did not find Theorem 7.2.

## References

- [CF] J. P. Crutchfield, D. P. Feldman, *Regularities unseen, randomness observed: levels of entropy convergence*, Chaos 13 (2003); arXiv:cond-mat/0102181.
- [CH] J. Cassaigne, R. Henry, *The complexity of smooth words over binary alphabets*, preprint, arXiv:2603.10733v6.
- [De] F. M. Dekking, *What is the long range order in the Kolakoski sequence?*, in *The Mathematics of Long-Range Aperiodic Order*, NATO ASI Ser. C 489, Kluwer, 1997, 115–125 (read in the preprint version, Report 95-100, Delft University of Technology, 1995).
- [FF] J.-M. Fédou, G. Fici, *Automata and differentiable words*, Theoret. Comput. Sci. 443 (2012), 46–62; arXiv:1102.0913.
- [MWW] A. C. Mitchell, J. J. Walton, M. F. Whittaker, *Self-similarity and chain mixing of the full Kolakoski shift*, preprint, arXiv:2611.06878.
- [PS] E. A. Petrova, A. M. Shur, *Branching frequency and Markov entropy of repetition-free languages*, arXiv:2105.02750.
- [S] B. Sing, *More Kolakoski sequences*, Integers 11B (2011), A14; arXiv:1009.4061.
- [W] W. D. Weakley, *On the number of C^∞-words of each length*, J. Combin. Theory Ser. A 51 (1989), 55–62. Not read; cited through [CH].
- Our public notes: [DZ] `structure/dekking-zero-one`, [IG] `entropy/information-gap`, [KC] `measures/keane-criteria`, [OR] `measures/one-ray`, [SH] `structure/smooth-hull`.
