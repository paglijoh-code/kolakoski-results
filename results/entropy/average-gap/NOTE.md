# Smooth words over {1,2}: a lower bound for an average spectral gap would give the conjectured order of their number

**Author:** Johnny Paglino

*Version 3 (23 December 2026). New: Section 9, on small eigenvalues and the ergodicity of Dekking's law. The old Sections 9 and 10 are now 10 and 11. Theorem 1, Section 8 and their proofs are unchanged. See `CHANGELOG.md`.*

**Abstract.** Let p(n) be the number of smooth words of length n over {1,2}, and ρ = log 3/log(3/2) = 2.7095…. Dekking conjectured that p(n) has exact order n^ρ. Repeated run-length expansion of a letter gives two permutations A and B of the 2ⁿ strings of n starting letters. Let κ_n be the spectral gap of the simple random walk by A, A⁻¹, B, B⁻¹ on the functions that change sign with the last starting letter. We prove: if the average of κ₁, …, κ_N is at least 1/14000 for N → ∞ (lower limit), then two things follow. First, for fair starting letters the imbalance between 2s and 1s after n expansions is exponentially small compared with the mean length. Second, an inverse moment of the lengths is bounded, and p(n) = Θ(n^ρ). **The hypothesis is not proved,** and no positive lower bound for the average of the κ_n is known to us. The theorem concerns fair choices of the starting letters and the set of all smooth words. For the Kolakoski sequence K itself we get only the trivial consequence that K has at most p(n) factors of length n. Nothing follows for Dekking's conjecture that every smooth word occurs in K, or for the density of 2s in K. The proof is computer-assisted: it uses a finite table over 2²⁴ strings, checked in exact integers by two programs, and two entropy constants that one of them encloses with directed rounding; and for the second conclusion also a published computer-assisted balance bound. Two further results are independent of this. The first concerns Dekking's law, a natural shift-invariant probability on the smooth sequences, whose ergodicity is open. **If it is not ergodic, then at every large level exponentially many eigenvalues of 1 − M lie below a small fixed number,** where M is the operator of the walk on these functions, so that κ_n is the smallest eigenvalue of 1 − M. In particular, if κ_n ≥ 1/262000 for infinitely many n, then Dekking's law is ergodic. This is computer-assisted, by the same table and one of the two entropy constants. The computed κ_n are near 0.095 for n up to 23, but that they stay above a positive number along a subsequence is open as well. And by hand: if only Σκ_n = ∞, then some right-infinite smooth sequence has equally many 1s and 2s in infinitely many of its beginnings. That the sum diverges is open too, and this sequence need not be K.

**Status.** Proved, with the inputs named in §1.4; computer-assisted. One blind referee checked the proof and rebuilt the computation with a separate program, on an earlier write-up. A second blind referee then read the text of version 1 line by line, including the new passages, rebuilt every proof, ran both check scripts and recomputed the table with a third program. This reading found no gap and asked for small repairs, which are applied. The passages that were not in the earlier write-up are listed at the end of §1.4. `check.sh` reruns both programs at the full depth 23. Section 9 is new in version 3. Theorems 19 and 20 are proved and computer-assisted; what they give for the ergodicity of Dekking's law is conditional. Theorem 19 was found by one AI reader and checked by one more. Theorem 20 was found by a second AI tool that worked in parallel, and an AI reader checked it and simplified its proof. A further blind AI referee, who had not found the results, then read Section 9 line by line, rebuilt the proofs, compared the cited statements of our own notes with their sources, tested the inequalities at small depths with a separate program, recomputed μ in floating point and ran `check.sh`. No gap was found, and the repairs are entered. This referee did not repeat the proofs of the cited notes and did not open [De]. Section 8 was new in version 2 and is proved by hand. It was read by the author and by two AI readers, who worked independently of each other but were not blind. A further blind AI referee then read the whole section line by line, rebuilt every proof, compared the cited statements of our own notes with their sources, tested the counting steps with a separate program and ran `check.sh`. No gap was found, and the repairs are entered. This referee did not open [At] or [De] and did not repeat the computation of [FL].

**Disclosure.** This result was discovered with AI research tools, directed by the author. The proofs were checked by AI referees, as described under Status.

---

## 1. Results

### 1.1 Setting

Throughout, q = 3/2, D = log 2/log q = 1.70951… and ρ = 1 + D = log 3/log q. So q^D = 2. Logarithms are natural.

**Expansions and keys.** For a word w = w₁⋯w_l over {1,2} and a letter c, let R_c(w) be the word with run lengths w₁, …, w_l whose first run has the letter c. A *key* of depth n is a word y = y₀y₁⋯y_n over {1,2}. The letter y₀ is its *seed*, and y₁, …, y_n are its *colours*. The rows of the key are

W₀ = y₀, W_j = R_{y_j}(W_{j−1}) for 1 ≤ j ≤ n.

Let L_n(y) = |W_n| be the length of the last row, and d_n(y) the number of its 2s minus the number of its 1s. For example, y = 211 has the rows 2, 11, 12. We use L_j, d_j and all similar functions also for longer words; they read only the prefix that they need. A letter x has the other letter x̄ = 3 − x.

**The permutations A and B.** Lay the expansions of two neighbouring letters side by side. After the expansion of a letter c with the colours v = v₁⋯v_n, the next letter starts with the colours g_c(v), where the j-th colour is

g_c(v)_j = v_j if |W_{j−1}(cv)| is even, and v̄_j if it is odd.  (1.1)

This holds because runs alternate. We write A = g₁ and B = g₂. By Lemma 1 below they are the permutations of {1,2}ⁿ given by

A(1v) = 2(Av), A(2v) = 1(Bv), B(1v) = 2(AAv), B(2v) = 1(BBv).  (1.2)

They generate the action of the run-length decoding group on strings of length n [GS]. (In [GS] and in our programs the letters 1, 2 of a colour are written 0, 1.)

**The odd gap.** For a function u on {1,2}ⁿ put P(u) = Σ_v [(u(v) − u(Av))² + (u(v) − u(Bv))²]. Call u *odd* if it changes sign when the last colour is changed. Then

κ_n = min P(u)/(4Σ_v u(v)²) over all odd u ≠ 0.

So κ_n is the spectral gap, on odd functions, of the walk that applies A, A⁻¹, B or B⁻¹ with probability ¼ each. It is the number κ_n of [GS, Remark 4.2 and §5]. Here all strings have the same weight (counting measure). Every κ_n is positive, and κ_n ≤ 1 for n ≥ 2 (§3.3).

**The fair law and the imbalance.** U_n is the uniform law on the 2^{n+1} keys of depth n: the seed and the colours are independent and fair. Under U_n the mean of L_n is qⁿ (§2.1). Put

s_n = E|d_n|/qⁿ (law: U_n).

**Smooth words.** The finite derivative of a word with runs of length at most 2 is the list of its run lengths, where a 1 at either end is deleted. A word over {1,2} is *smooth* if it can be derived again and again, always over {1,2}, down to the empty word ε. Let p(n) be the number of smooth words of length n. Factors of K are smooth.

**Records.** For a word w and a letter c let J_c(w) be the word that consists of one letter (the left pad), different from the letter after it; of runs with the lengths w₁, …, w_{|w|}, the last of them with the letter 3 − c; and of the letter c (the right pad). Put J_c(ε) = (3−c)c. A *record* is a word p = p₁⋯p_k over {1,2}, and

M(p) = J_{p₁}(J_{p₂}(⋯J_{p_k}(ε)⋯)), M(ε) = ε, Y(p) = |M(p)| + 4.

New letters are added on the left: the children of p are 1p and 2p. The words M(p) are the bispecial smooth words of Weakley and of Cassaigne and Henry that come from ε. If p is uniform among the 2^k records of depth k (law: fair pads), put X_k = Y(p)/(4q^k). Since q^D = 2,

E X_k^{−D} = 4^D·Σ_{|p|=k} Y(p)^{−D}.  (1.3)

### 1.2 The theorem

**Theorem 1.** Suppose that

liminf_{N→∞} N⁻¹·Σ_{n≤N} κ_n ≥ 1/14000.  (Gap)

Then:

1. s_n = O(e^{−cn}) for every c < 8.79·10⁻⁸ (law: U_n).
2. sup_k E X_k^{−D} < ∞ (law: fair pads), and there are constants 0 < c₁ < c₂ with c₁·n^ρ ≤ p(n) ≤ c₂·n^ρ for all n ≥ 1.

For part 2 it is enough that the lower limit in (Gap) is larger than 6.467·10⁻⁵, which is about 1/15460.

*The hypothesis is open.* We do not know whether (Gap) holds. A uniform bound κ_n ≥ c > 0 would be a uniform spectral gap for the level graphs of the run-length decoding group, which is not known [GS]. Even the averaged form (Gap) would show that this group is not amenable (§3.3), and that is open too [GS]. The theorem has one direction only. We do not claim that p(n) = Θ(n^ρ) implies (Gap).

*Dekking's law.* Under a weaker hypothesis, κ_n ≥ 1/262000 for infinitely many n, Dekking's law is ergodic. If it is not ergodic, there are exponentially many small eigenvalues at every large level. These are Theorems 19 and 20 in Section 9, which can be read after §4.

*What is known without the hypothesis.* The order n^ρ in part 2 is a conjecture of Dekking, which Sing extended to all alphabets of two letters [CH, §1.2.4, Conjecture 1.19]. The lower bound is a theorem of Cassaigne and Henry [CH, Theorem 1.31]; we give a short proof in §5.5 with c₁ = 1/400. The upper bound needs the hypothesis. The best bounds known are p(n) = O(n^{ρ+0.00023}) [CH, Corollary 1.38] and, in a preprint that is not peer reviewed, an exponent within 0.00000002 of ρ [Co].

*The constants.* c₁ is explicit. c₂ is not effective, because the hypothesis is a lower limit and gives no starting level.

### 1.3 What is random, and what is counted

- *Counting measure on the strings of n colours:* κ_n (each string once). No level n is drawn at random; (Gap) is a plain average over n.
- *The fair law U_n on keys:* s_n, part 1.
- *Path laws:* §4 uses a law P on paths of keys, and P conditioned on survival, called Q. **[Change of law]**, paid by the relative entropy −log s_N.
- *The weight w₂₃:* the comparison of §3 is between counting measure and weights that are proportional to a length after 23 expansions. **[Change of law]**, paid by the constant 30.15.
- *Seed 2 with fair colours:* §5. **[Change of law]** from U_n, at a cost of a factor 2.
- *Fair pads:* the moment E X_k^{−D}. We pass to it by a coupling (Lemma 8), **[change of law]**, and from it to the count p(n) by the exact identity (1.3).
- *Worst case:* the balance bound (5.2) holds for every key, and its consequence for η_n for every key with seed 2.
- *Section 8:* counting measure on the strings of colours, for κ_n, ψ_n and h_n. The theorem itself contains no probability. Only the comparison in §8.3 uses laws of sites, and they are named there.
- *Section 9:* the law of a typical site under Dekking's law. **[Changes of law]** to the weights w₂₃, which costs the relative entropy μ; from there to counting measure, paid by δ(t) of (9.4); and in §9.4 to the prefix of the key of a site, with a density of at most 4/3.

Nothing is said about a site, a cut or an ancestor in K.

### 1.4 Inputs, and what has been read

- **(In1)** [K]: the simple random walk on the free group with two generators has spectral radius √3/2. Used in Lemma 4.
- **(In2)** [CE, (In1)], from [CH, §3]: p(n+1) − p(n) = 1 + #{records p : |M(p)| < n}. Used in part 2.
- **(In3)** [CE, (2.1)]: for a record p and c ∈ {1,2}, (4/3)Y(p) ≤ Y(cp) ≤ (5/3)Y(p). The number N(p) := Y(1p) = Y(2p) satisfies N(1p) + N(2p) = 3N(p). Used in part 2.
- **(In4)** [DB, Lemmas 1 and 2, Theorem A], **computer-assisted:** the balance bound for 15 consecutive rows, stated and derived in Lemma 7. Used only for the bounded moment, and so for the upper bound, in part 2.
- **(In5)** The finite table of §6, **computer-assisted**: the lower bounds in certificate.txt at depth 23, and two entropy constants. Used in both parts. Theorems 19 and 20 use the bounds at depth 23 and the constant μ.
- **(In6)** [FL, Theorem A(b)], by hand: if Dekking's law is not ergodic, its ergodic components that are invariant under the exchange of 1 and 2 have a total mass of at most 81/202. Used only in Section 9.
- **(In7)** [SR, §5, (5.1), Theorem 1(a), Corollary R(a)] and [DL, §2, Lemma 2.1, Theorem 6.1(a)], by hand: entropies and frequencies of keys around a typical site under Dekking's law. Lemma 2.1 is used in all of Section 9, the rest only in Theorem 20. The larger exponents in §9.4 also use [DZ, Theorem 23], **computer-assisted**.

**Which balance bound is used where.** Part 1 and the lower bound for p(n) use no balance bound. The bounded moment and the upper bound for p(n) use the bound with 80 parts per million (ppm). Theorem A of [DB] has the stronger level 50 ppm, which implies the level 80 ppm that we need. [DB] also reports a separate full run at 80 ppm, and that run was refereed line by line. So the input holds if either run is right (with the 80 ppm run, the constant 3589 in (5.2) is replaced by the constant of that run; its value plays no role). Section 7 says what the 50 ppm level would give.

**Not in the earlier write-up.** The first referee read the proof of Theorem 1 and of Proposition 11. The following text is new: the proofs of Lemma 1 and Lemma 8, which the earlier version quoted; the derivation of (5.2) from the published Theorem A of [DB]; the parameter s in Lemma 9, which replaces an equivalent one; the value c₁ = 1/400; Proposition 10 with its proof, which was only a heuristic computation before; the remark on amenability in §3.3; and the closing arithmetic in exact fractions (`code/closing.py`).

## 2. Keys, and the two-step loss

### 2.1 Recursions

For a key y = y₀v put Ty = y₀g_{y₀}(v). So T(1v) = 1(Av) and T(2v) = 2(Bv).

**Lemma 1.** (i) A and B satisfy (1.2). They are permutations of {1,2}ⁿ, and they and their inverses preserve common prefixes. They change the first colour, so for n ≥ 1 they have no fixed string.
(ii) For every key y of depth n,

W_{n+1}(1y) = W_n(y), W_{n+1}(2y) = W_n(y)·W_n(Ty).  (2.1)

(iii) L_n(y) does not depend on the last colour y_n (n ≥ 1). d_n changes sign when y_n is changed. L_{n+1} = (3L_n + d_n)/2.

*Proof.* If w and w′ are words, then R_c(ww′) = R_c(w)·R_{c′}(w′) with c′ = c if |w| is even and c′ = c̄ if |w| is odd. Hence, for two letters x, x′ and colours v, the rows of xx′ with the colours v are the rows of xv followed by the rows of x′g_x(v). So crossing xx′ acts as g_{x′}g_x.

Let v = v₁v′. For the seed 1 we have W₀ = 1, so the first colour changes, and W₁ = v₁ is one letter, which then has the colours v′. So g₁(v₁v′) = v̄₁·g_{v₁}(v′). For the seed 2, W₁ = v₁v₁, so g₂(v₁v′) = v̄₁·g_{v₁}g_{v₁}(v′). This is (1.2). By induction on n both maps are bijective and preserve prefixes. The same decomposition gives (ii): under 1y the row W₁ is the letter y₀, and under 2y it is y₀y₀. In (iii), |R_c(w)| is the sum of the letters of w, which is (3|w| + #₂(w) − #₁(w))/2, and R_{c̄}(w) is the complement of R_c(w). ∎

So L and d satisfy the same recursion: for F = L or d,

F_{n+1}(1y) = F_n(y), F_{n+1}(2y) = F_n(y) + F_n(Ty).  (2.2)

Put w_n(y) = L_n(y)/qⁿ. It reads only the first n symbols of y. By (iii) the mean of w_{n+1} over the colour y_n is w_n. So **under the fair law w_n is a positive martingale with mean 1**.

*The map O.* Put O(1v) = 2(Av) and O(2v) = 1(Bv): cross the seed and change it. By (1.2), read for keys,

T(1y) = 1(Oy), T(2y) = 2(OTy).  (2.3)

### 2.2 Parents, and the loss

By (2.2) a key y of depth n has three *parents* of depth n+1: the keys 1y, 2y and 2(T⁻¹y). We call the choice of one of them a *role*. The *grandparents* of y are the parents of its parents.

**Fix J = 23, and let w = w₂₃.** For n ≥ 23 let r = w·U_n be the law on keys of depth n with density w. Draw a key Y from r, then two roles, uniformly and independently, and let Z be the grandparent that is reached. For a function f on the keys of depth n put

𝓓(f) = min_h E(f(Y) − h(Z))², δ_n = min 𝓓(f)/E f(Y)² over all f ≠ 0 that are odd in the last colour.

With h = 0 we see that δ_n ≤ 1. The number δ_n measures how much an odd function must lose when masses are carried up two levels.

**The loss is the energy of a network.** By (2.1) and (2.3) the grandparents are reached from the following keys, in each case by one pair of roles, which has probability 1/9:

| grandparent | reached from |
|---|---|
| 1(1y) | y |
| 1(2y) | y, Ty |
| 2(1y) | y, Oy |
| 2(2y) | y, Ty, OTy, TOTy |

For weights w_i on a list with sum S, min_h Σw_i(f_i − h)² = Σ_{i<j} w_iw_j(f_i − f_j)²/S. So

𝓔(f) := 18·(Σ_y w(y))·𝓓(f)  (2.4)

is the energy Σ c_e·(difference of f along e)² of a network on the keys. Each pair of keys in a list with sum S is an edge with conductance 2w_iw_j/S.

Add parallel edges. Write 1v and 2v for the keys with seed 1 and 2 and colours v. The edges form ten families, each with one edge for every v:

| b | a | o1 | o2 | d1 | d2 | d3 | d4 | d5 | d6 |
|---|---|---|---|---|---|---|---|---|---|
| 2v–2Bv | 1v–1Av | 1v–2Av | 2v–1Bv | 1v–2AAv | 1v–2BAAv | 1v–2BAv | 2v–1BBv | 2v–1ABBv | 2v–1ABv |

The first key is the *base* of the edge. Put ℋ(x,y) = 2xy/(x+y) and

S₁(v) = w(1v) + w(1Av) + w(2AAv) + w(2BAAv), S₂(v) = w(2v) + w(2Bv) + w(1BBv) + w(1ABBv).

These are the sums of the lists of 2(2y) for y = 1v and y = 2v. The conductances at v are

- b: ℋ(w(2v), w(2Bv)) + 2w(2v)w(2Bv)·[1/S₂(v) + 1/S₁(A⁻²v)];
- a: ℋ(w(1v), w(1Av)) + 2w(1v)w(1Av)·[1/S₁(v) + 1/S₂(B⁻²v)];
- o1: ℋ(w(1v), w(2Av)) + 2w(1v)w(2Av)/S₁(A⁻¹v);
- o2: ℋ(w(2v), w(1Bv)) + 2w(2v)w(1Bv)/S₂(B⁻¹v);
- d1 and d2: 2w(1v)w(2AAv)/S₁(v) and 2w(1v)w(2BAAv)/S₁(v); d3: 2w(1v)w(2BAv)/S₁(A⁻¹v);
- d4 and d5: 2w(2v)w(1BBv)/S₂(v) and 2w(2v)w(1ABBv)/S₂(v); d6: 2w(2v)w(1ABv)/S₂(B⁻¹v).

*Check of the bookkeeping.* The lists with two keys give the terms ℋ. In the list 1v, 1Av, 2AAv, 2BAAv the six pairs are: a at v; d1 at v; d2 at v; o1 at Av; d3 at Av; b at AAv. In the list 2v, 2Bv, 1BBv, 1ABBv they are: b at v; d4 at v; d5 at v; o2 at Bv; d6 at Bv; a at BBv. (`code/small_cases.py` confirms (2.4) in exact fractions for n = 6 with random weights.)

## 3. Comparison with the gap κ_n

The weight w reads 23 symbols, the seed and 22 colours, and A and B preserve prefixes. So all inequalities between conductances and weights at depth n ≥ 23 are inequalities at depth 23. They were checked for all strings of 23 colours. The *class* of v is the string of its first four colours. There are 16 classes. The file `code/certificate.txt` contains, for each class, the numbers used in Lemmas 2 and 3. §6 describes the check.

### 3.1 The walk on seed 2

**Lemma 2 (computer-assisted).** *Let n ≥ 23, let f be a function on the keys of depth n, and u(v) = f(2v). Then P(u) ≤ 2.12·𝓔(f).*

*Proof.* For each family t and class k the file gives a number cap_t(k) such that every edge of family t whose base has class k has conductance at least cap_t(k).

Replace the step from 2v to 2Av, and the step from 2v to 2Bv, by the following paths in the network. Here a = A⁻¹ and b = B⁻¹.

| step | paths |
|---|---|
| A | 2v–2bv–1v–2Av; 2v–2Bv–1av–2Av; 2v–1av–2BAv–2Av; 2v–1av–2Av; 2v–1av–1v–2Av; 2v–1aav–1av–2Av |
| B | 2v–2Bv; 2v–1ABBv–2Bv; 2v–1BBv–2Bv; 2v–1aav–2Bv |

For example, 2v–1av is the edge o1 with base av, because A(av) = v. The file gives each path a weight that depends on the class of v. The weights for each step and class have the sum 1. Let ϑ_e be the resulting net flow through the edge e. The file also gives shares σ_e, with σ_e > 0 whenever ϑ_e ≠ 0. For each v, by Cauchy–Schwarz, with Δ_ef the difference of f along e,

(u(v) − u(Av))² = (Σ_e ϑ_eΔ_ef)² ≤ (Σ_e ϑ_e²/σ_e)·Σ_e σ_e(Δ_ef)² ≤ 2.12·Σ_e σ_e(Δ_ef)²,

and similarly for B. The bound Σϑ_e²/σ_e ≤ 2.12 holds for both steps and all 16 classes (the largest value is 2.119297). Now sum over all v and both steps. An edge of family t whose base x has class k receives shares from finitely many strings v, one for each occurrence of an edge of family t in the paths, namely v = g⁻¹x if that occurrence has the base gv. The class of such a v is determined by k. The file satisfies: the sum of these shares is at most cap_t(k). So the total is at most 2.12·𝓔(f). ∎

### 3.2 The mass on seed 1

**Lemma 3 (computer-assisted).** *Let n ≥ 23, and let f and u be as in Lemma 2. For every t > 0*

Σ_y w(y)f(y)² ≤ (1 + 1/t)·2.32·Σ_v u(v)² + (1 + t)·0.256·𝓔(f).

*Proof.* The key 1v is joined to eight keys 2g_jv, with g_jv = Av, bv, AAv, BAAv, BAv, bbv, bbav, bav, by edges of the families o1, o2, d1, d2, d3, d4, d5, d6. Let c_j(v) be their conductances. The file gives numbers r_j(k) ≤ c_j(v)/w(1v) for all v of class k, and weights p_j(k) ≥ 0 with Σ_j p_j(k) = 1. Write f(1v) = m(v) + e(v) with m(v) = Σ_j p_j·u(g_jv) and e(v) = Σ_j p_j·(f(1v) − u(g_jv)). By Cauchy–Schwarz,

w(1v)e(v)² ≤ (Σ_j p_j²/r_j)·Σ_j c_j(v)(f(1v) − u(g_jv))²,

and Σ_j p_j²/r_j ≤ 0.256 in every class (the largest value is 0.255586). These edges are different for different pairs (v,j). So Σ_v w(1v)e(v)² ≤ 0.256·𝓔(f).

Next, m(v)² ≤ Σ_j p_j·u(g_jv)². So Σ_v w(2v)u(v)² + Σ_v w(1v)m(v)² ≤ M·Σ_v u(v)² with

M = max_x [w(2x) + Σ_j p_j(class of g_j⁻¹x)·w(1g_j⁻¹x)] ≤ 2.32

(the value is 2.315796). Finish with (m+e)² ≤ (1+1/t)m² + (1+t)e². ∎

### 3.3 The size of κ_n

**Lemma 4.** limsup κ_n ≤ 1 − √3/2 < 0.134.

*Proof.* Let 𝖬 = ¼(A + A⁻¹ + B + B⁻¹) act on the space 𝒱_n of odd functions on {1,2}ⁿ. Its dimension is 2^{n−1}, and it is invariant, since A and B preserve prefixes. By definition κ_n = 1 − λ_n, where λ_n is the largest eigenvalue of 𝖬 on 𝒱_n.

For a group word g let Fix_n(g) be the proportion of strings of length n that it fixes. It does not increase with n. The trace of g on all functions on {1,2}ⁿ is 2ⁿFix_n(g), and on the functions that do not read the last colour it is 2^{n−1}Fix_{n−1}(g). So the trace on 𝒱_n divided by the dimension is 2Fix_n(g) − Fix_{n−1}(g). It tends to lim Fix_n(g) ≥ 0, and it is 1 if g cancels freely to the empty word. (1+𝖬)^m is a combination of words with nonnegative coefficients. Hence, for each fixed m,

liminf_n (1+λ_n)^m ≥ Σ_i C(m,i)·ϱ_i = ∫(1+t)^m dν(t),

where ϱ_i is the probability that the simple random walk on the free group returns after i steps, and ν is its spectral measure. By (In1) the largest point of the support of ν is √3/2. Take m-th roots and let m → ∞. ∎

*Two remarks.* (1) For n ≥ 2 no string is fixed by A or B, so 𝖬 has trace 0 on 𝒱_n. Hence λ_n ≥ 0 and κ_n ≤ 1. (2) Let G be the group that A and B generate on infinite strings, let 𝖬_G be the same average on ℓ²(G), and ν_G its spectral measure at the unit element. If a word acts trivially on all strings, then Fix_n = 1 for all n. So the same proof gives liminf λ_n ≥ t, where t is the largest point of the support of ν_G. The moments of ν_G are return probabilities, so they are not negative, and hence t is the spectral radius of the walk. If G is amenable, this radius is 1 by Kesten's criterion [K2]. Then κ_n = 1 − λ_n → 0, because κ_n ≥ 0, and so N⁻¹Σ_{n≤N} κ_n → 0, which contradicts (Gap). **So (Gap) would imply that G is not amenable.**

### 3.4 The comparison

**Lemma 5 (computer-assisted).** *For all large n, δ_n ≥ κ_n/30.15.*

*Proof.* Let f ≠ 0 be odd in the last colour. Then u(v) = f(2v) is odd too, and by Lemma 2 Σu² ≤ P(u)/(4κ_n) ≤ (2.12/4)·𝓔(f)/κ_n. Insert this into Lemma 3 and choose the best t. With α = 2.12·2.32/4 = 1.2296 and β′ = 0.256,

Σwf² ≤ (√(α/κ_n) + √β′)²·𝓔(f).

By (2.4), 𝓓(f)/E f(Y)² = 𝓔(f)/(18Σwf²) ≥ κ_n/(18(√α + √(β′κ_n))²). By Lemma 4, κ_n ≤ 0.134 for all large n, and then the denominator is at most 30.144. ∎

With only κ_n ≤ 1 the same formula gives δ_n ≥ κ_n/46.95 for all n ≥ 23.

## 4. Part 1: surviving paths

Let φ(y) = log(w₂₅(y)/w₂₃(y)), a function of the first 25 symbols. Let π be the law of 25 symbols with density w₂₅ against fair symbols. Put

μ = E_πφ, V_θ = E_π[(φ−μ)²e^{θ|φ−μ|}], Ψ_θ(x) = (√x + √(x + μ + 13x/θ + θV_θ/2))² for θ > 0.

By the computation (§6), μ ≤ 1.0295·10⁻⁷ and V_{4.4} ≤ 2.071·10⁻⁷. Note that μ ≥ 0, since it is a relative entropy.

**Lemma 6.** *Let c > 0 and θ > 0. If liminf N⁻¹Σ_{23≤n≤N} δ_n > Ψ_θ(2c), then s_N < e^{−cN} for all large N.*

*Proof.* **(a) Paths and survival.** Let P be the following law on paths Y₁, Y₂, …, Y_N of keys, Y_m of depth m: Y₁ has the law w₁U₁, and Y_{m+1} is a parent of Y_m, chosen by a uniform role. All roles are independent of each other and of Y₁. Then Y_m has the law w_mU_m. For m+1 this follows from (2.2): the key 1y receives a third of the mass of y, and 2y receives a third of the masses of y and of Ty; U_{m+1} is half of U_m on each of them, and 1/3 = 1/(2q).

Now let masses of opposite sign cancel. A path starts with the sign of d₁(Y₁). At depth 1 the last row is one run, so |d₁| = L₁. Suppose that at depth m the mass that has survived at each key y is U_m(y)|d_m(y)|/q^m, all of it with the sign of d_m(y). A key 1y gets a third of this. At a key 2y the masses from y and from Ty meet. If they have opposite signs, the smaller one dies, and each path of the larger one survives with the probability that leaves the difference, by a coin that is independent of everything else. By (2.2) for d the same description holds at depth m+1. So the probability of surviving up to depth N is E|d_N|/q^N = s_N (law: U_N).

**[Change of law.]** Let s_N > 0, and let Q be the law of the path under P conditioned on survival up to N; the coins are forgotten. Then dQ/dP ≤ 1/s_N, so the relative entropy satisfies

D(Q‖P) ≤ a := −log s_N.

Let q_n be the law of Y_n under Q. On a surviving path the sign that is carried is σ_n(Y_n) = sign d_n(Y_n) at every depth n. Change the last colour of Y₁ and keep all roles. By Lemma 1 this changes the last colour of every Y_m and all signs, and it leaves P and the survival probabilities unchanged. So q_n is invariant under the change of the last colour. Let 23 ≤ n ≤ N−2. The law r = w₂₃U_n does not read the last colour. Hence f_n = σ_n√(q_n/r) is odd in the last colour, E_r f_n² = 1, and δ_n ≤ 𝓓(f_n).

**(b) Two relative entropies.** Let Q⁽ⁿ⁾ be the law under Q of Y_n and the next two roles. Let R be the law with Y_n ~ r and two independent uniform roles. As in (a), Y_{n+2} has under R the law r′ = w₂₅U_{n+2}. Let R₊ and R₋ be the conditional laws of R given Y_n and given Y_{n+2}. Put

F_n = D(Q⁽ⁿ⁾‖q_nR₊), B_n = D(Q⁽ⁿ⁾‖q_{n+2}R₋).

D(Q⁽ⁿ⁾‖R) is equal to F_n + D(q_n‖w₂₃U_n) and to B_n + D(q_{n+2}‖w₂₅U_{n+2}). Since log w₂₅ = log w₂₃ + φ,

B_n = F_n + D(q_n‖w₂₃U_n) − D(q_{n+2}‖w₂₃U_{n+2}) + E_{q_{n+2}}φ.  (4.1)

Put g = σ_{n+2}√(q_{n+2}/r′). On the support of Q⁽ⁿ⁾ both σ_n(Y_n) and σ_{n+2}(Y_{n+2}) are the sign τ of the path. Consider the three unit vectors σ_n√(q_nR₊), τ√(Q⁽ⁿ⁾) and σ_{n+2}√(q_{n+2}R₋) in ℓ² of the triples (key, role, role). The first is f_n(Y_n)√R and the last is g(Y_{n+2})√R. For two probability laws, Σ(√p − √p′)² = 2 − 2Σ√(pp′) ≤ −2 log Σ√(pp′) ≤ D(p‖p′) by Jensen. So

𝓓(f_n) ≤ (√F_n + √B_n)².  (4.2)

**(c) Sums.** Let S be the set of all even n, or of all odd n, in {23, …, N−2}. The pairs of roles after Y_n, n ∈ S, are disjoint. By the chain rule for relative entropy, and since conditioning on Y_n instead of the whole past does not increase it, Σ_S F_n ≤ a. The entropies in (4.1) telescope along S. The first one is at most a constant C, because its n is 23 or 24. The last one has a minus sign. So

Σ_S B_n ≤ a + C + Σ_S E_{q_{n+2}}φ.

**(d) The term with φ.** The first i+1 symbols of a parent are determined by the role and the first i symbols of the key, since T⁻¹ preserves prefixes. So for n ≥ 24 the first 25 symbols of Y_{n+2} are determined by the last 25 roles before it. Under P these 25 symbols have the law π, because w_m is a martingale. Divide S∖{23} by the residue of n modulo 26. As S has one parity, there are at most 13 classes. Two members of a class differ by at least 26, so their 25 roles are disjoint, and under P the numbers φ(Y_{n+2}), n in one class 𝒞, are independent.

For every function H on paths, E_QH ≤ D(Q‖P) + log E_Pe^H (Jensen). Take H = θΣ_{n∈𝒞}(φ(Y_{n+2}) − μ). With eˣ ≤ 1 + x + ½x²e^{|x|} and log(1+x) ≤ x this gives

Σ_{n∈𝒞} E_Q(φ(Y_{n+2}) − μ) ≤ (a + |𝒞|·log E_πe^{θ(φ−μ)})/θ ≤ a/θ + |𝒞|·θV_θ/2.

Independence is used only under P. Sum over the classes: Σ_S E_{q_{n+2}}φ ≤ |S|μ + 13a/θ + |S|θV_θ/2 + max|φ|.

**(e) Conclusion.** Let x = a/|S|. By (4.2) and the triangle inequality in ℓ²(S),

|S|⁻¹Σ_S δ_n ≤ (√x + √(x + μ + 13x/θ + θV_θ/2 + C′/|S|))²

with a constant C′. Suppose that s_N ≥ e^{−cN} for infinitely many N. For these N we have a ≤ cN and |S| ≥ (N−26)/2, so limsup x ≤ 2c for both parities. As δ_n ≤ 1, the average N⁻¹Σ_{23≤n≤N}δ_n is at most Ψ_θ(2c) + o(1) along these N. This contradicts the hypothesis. ∎

**Proof of part 1.** By (Gap) and Lemma 5, liminf N⁻¹Σδ_n ≥ 1/(14000·30.15) = 2.3691…·10⁻⁶. With θ = 4.4, Ψ_θ(2c) is smaller than this for c = 8.79·10⁻⁸ (14000·30.15·Ψ_θ(2c) < 0.99977), and Ψ_θ is increasing. Apply Lemma 6. ∎

## 5. Part 2: from the imbalance to the count

From now on the seed is 2 and the colours are fair. Put

Z_n = L_n/qⁿ, η_n = |d_n|/(3L_n) (seed 2).

Both read only the colours y₁, …, y_{n−1}. By Lemma 1(iii),

Z_{n+1} = Z_n(1 ± η_n) with a fair sign that is independent of y₁, …, y_{n−1}.  (5.1)

For n ≥ 1, Z_n is a positive martingale.

### 5.1 The balance bound

**Lemma 7 (computer-assisted).** *Let β = 8·10⁻⁵ or β = 5·10⁻⁵. For n ≥ 28 and every key of depth n,*

|d_n| ≤ β·Σ_{i=0}^{14} L_{n−i} + 3589.  (5.2)

*Hence there is n₁ such that η_n ≤ β for all n ≥ n₁ and all keys with seed 2.*

*Proof of (5.2).* It is enough to take β = 5·10⁻⁵. We use the expansion machine of [DB, §1] with 28 levels. Feed the row W_{n−28} into it, in the state in which level ℓ holds the letter y_{n−ℓ+1}. Then level ℓ emits the row W_{n−ℓ+1}. The counted levels 1, …, 15 emit the rows W_n, …, W_{n−14}.

The input word is finite smooth in the sense of [DB]: every row W_j has runs of length at most 2, and its derivative is W_{j−1} without the letters 1 at its ends, if there are any. So the derivative is a factor of W_{j−1}, and by induction and [DB, Lemma 1] every W_j is finite smooth. By [DB, Lemma 2 and Theorem A], for both signs,

±Σ_{i=0}^{14} d_{n−i} ≤ 5·10⁻⁵·Σ_{i=0}^{14} L_{n−i} + 3589.

Changing the last colour changes the sign of d_n and nothing else. So the left side can be replaced by |d_n| + |Σ_{i=1}^{14} d_{n−i}|.

*Proof of the second claim.* Let the seed be 2. Among three consecutive letters of a row there is a 2, so L_j ≥ L_{j−1} + ⌊L_{j−1}/3⌋ ≥ (4L_{j−1} − 2)/3. Hence L_{j−1} ≤ ¾L_j + ½. Also L₃ ≥ 3, so L_n − 2 ≥ (4/3)^{n−3}, and L_n → ∞ uniformly. All terms O(1) below are uniform in the colours. By (5.2), |d_j| ≤ 4βL_j + O(1). So L_{j+1} = (3L_j + d_j)/2 ≥ (3/2 − 2β)L_j − O(1), and L_{n−i} ≤ (3/2 − 2β)^{−i}L_n + O(1) for i ≤ 14. Put this into (5.2):

η_n ≤ (β/3)·Σ_{i=0}^{14}(3/2 − 2β)^{−i} + O(1/L_n).

The main term is 7.9835·10⁻⁵ for β = 8·10⁻⁵ and 4.9893·10⁻⁵ for β = 5·10⁻⁵, rounded up. ∎

### 5.2 From keys to records

**Lemma 8 (coupling).** *Let k ≥ 1. There is a coupling of a uniform record of depth k with fair colours below the seed 2 such that X_k ≥ Z_{k−1}/(4q). Hence E X_k^{−D} ≤ 6^D·E Z_{k−1}^{−D}.* **[Change of law: seed 2 with fair colours → fair pads.]**

*Proof.* Let p = p₁⋯p_k. The letter p_k is added first, and M(p_k) is 12 or 21. It contains exactly one 2. Follow the expansion of this 2 through the steps with p_{k−1}, …, p₁. In one step w ↦ J_c(w), a block (a,b] of letters of w becomes the block of the runs that these letters describe. It is R_e of the block, where e is the letter of the first of these runs. For given w and block, e is a bijective function of c, because J₁(w) and J₂(w) are complementary. So after all steps the 2 has become the last row W_{k−1} of a key with seed 2, whose colours are, for given p_k, a bijective function of p_{k−1}, …, p₁. If p is uniform, these colours are fair. The row is a block of M(p), so Y(p) ≥ L_{k−1}, and X_k ≥ L_{k−1}/(4q^k) = Z_{k−1}/(4q). ∎

### 5.3 The inverse moment

For 0 < η < 1 and s > 0 put

Λ_η(s) = log(((1+η)^{−s} + (1−η)^{−s})/2), c*(η) = (1+D)·inf_{s>D} Λ_η(s)/(s−D).

**Lemma 9.** *Let 0 < η̄ < 1. Suppose that η_n ≤ η̄ for all n ≥ n₁ and all keys with seed 2, and that s_n = O(e^{−cn}) with some c > c\*(η̄). Then sup_n E Z_n^{−D} < ∞* (law: seed 2, fair colours).

*Proof.* The function ((1+η)^{−s} + (1−η)^{−s})/2 − 1 is a power series in η² with positive coefficients and without constant term. So it increases with η, and so does its quotient by η². By (5.1), E Z_{n+1}^{−s} ≤ e^{Λ(s)}·E Z_n^{−s} for n ≥ n₁, where Λ = Λ_{η̄}. Hence E Z_n^{−s} ≤ C_se^{Λ(s)n}.

Choose s > D with c > (1+D)Λ(s)/(s−D), and put α = (s−D)/(s+1) ∈ (0,1). Then (D+α)/(1−α) = s, and the choice of s says αc > (1−α)Λ(s). By Hölder's inequality with the exponents 1/α and 1/(1−α), for n ≥ n₁,

E Z_n^{−D}η_n² = E[(Z_nη_n)^α·Z_n^{−D−α}·η_n^{2−α}] ≤ η̄^{2−α}·(E Z_nη_n)^α·(E Z_n^{−s})^{1−α}.

Here Z_nη_n = |d_n|/(3qⁿ). **[Change of law: U_n → seed 2.]** Fixing the seed costs at most a factor 2, so E Z_nη_n ≤ (2/3)s_n. So the right side is at most C·exp(−[αc − (1−α)Λ(s)]n), and its sum over n is finite. Finally, by the monotonicity of the quotient, there is a constant C with E Z_{n+1}^{−D} ≤ E Z_n^{−D} + C·E Z_n^{−D}η_n² for n ≥ n₁. ∎

With s = 3.862 one finds c*(8·10⁻⁵) ≤ 7.5637·10⁻⁸ and c*(5·10⁻⁵) ≤ 2.9547·10⁻⁸ (`code/closing.py`).

### 5.4 The bounded moment

**Under (Gap).** By part 1, s_n = O(e^{−cn}) for every c < 8.79·10⁻⁸. This rate is larger than c*(8·10⁻⁵). So Lemmas 7, 9 and 8 give sup_k E X_k^{−D} < ∞. Part 2 follows from part 1 in this way.

**If the lower limit in (Gap) is only known to exceed 6.467·10⁻⁵.** We have 30.15·Ψ_{4.4}(2c*) < 6.467·10⁻⁵ for c* = c*(8·10⁻⁵). By Lemma 5 and continuity there is c > c* with liminf N⁻¹Σδ_n > Ψ_{4.4}(2c). Lemma 6 gives s_n = O(e^{−cn}), and we conclude as before.

### 5.5 The count

Let n ≥ 1. The records p with Y(p) < n+4 form a finite tree that contains ε and with each record all its ancestors. Let 𝓕 be the set of records with Y(p) ≥ n+4 whose parent (the record without its first letter) has Y < n+4. A finite binary tree has one more exit than it has vertices, so by (In2)

|𝓕| = 1 + #{p : Y(p) < n+4} = p(n+1) − p(n).

**Upper bound (needs the bounded moment).** For p ∈ 𝓕 we have N(p) ≤ (5/3)²(n+4) by (In3). By convexity, (In3) and q^D = 2,

N(1p)^{−D} + N(2p)^{−D} ≥ 2·(3N(p)/2)^{−D} = N(p)^{−D}.

Let k be larger than all depths in 𝓕, and go from each p ∈ 𝓕 to its descendants of depth k. These are all records of depth k. With N ≥ Y and (1.3),

|𝓕|·((25/9)(n+4))^{−D} ≤ Σ_{p∈𝓕} N(p)^{−D} ≤ Σ_{|p|=k} N(p)^{−D} ≤ Σ_{|p|=k} Y(p)^{−D} = 4^{−D}·E X_k^{−D}.

**[Change of law: fair pads → counting**, an exact identity.**]** So p(n+1) − p(n) = O(n^D) and p(n) = O(n^{1+D}).

**Lower bound (no hypothesis).** By (In3), N(p)q^{−|p|} is a martingale under fair pads, and it starts at N(ε) = 6. Every sequence of pads leaves the tree in exactly one p ∈ 𝓕. Put t_p = q^{−|p|}. Then 2^{−|p|} = t_p^D, so Σ_𝓕 t_p^D = 1 and Σ_𝓕 t_p^{1+D}N(p) = 6. As N(p) ≥ Y(p) > n, Σ_𝓕 t_p^{1+D} ≤ 6/n. By Hölder's inequality

1 = Σ_𝓕 t_p^D ≤ (Σ_𝓕 t_p^{1+D})^{D/(1+D)}·|𝓕|^{1/(1+D)} ≤ (6/n)^{D/(1+D)}·|𝓕|^{1/(1+D)},

so p(n+1) − p(n) ≥ (n/6)^D. For n ≥ 2 the sum is p(n) ≥ 6^{−D}(n−1)^{1+D}/(1+D) ≥ n^{1+D}/400, and p(1) = 2. ∎

This proves Theorem 1.

## 6. The computation, and two limits of the method

### 6.1 The computation

| program | what it does |
|---|---|
| `code/certificate.txt` | caps, path weights, shares, ratios and mass weights for the 16 classes |
| `code/table.cpp` | all 2²⁴ keys of depth 23, built with the recursions (1.2) and (2.2): the 160 caps, the 128 ratios and M. Every fraction is rounded down in integers before it is compared |
| `code/words.cpp` | the same table by another method: the rows are written out as words, and the inequalities are cross-multiplied in 128-bit integers, without division. Also μ and V_θ over all 2²⁵ strings, with logarithms and exponentials enclosed by directed rounding |
| `code/certificate.py` | the finite conditions on the certificate in exact fractions: end points and weights of the paths, resistances, shares against caps, mass |
| `code/closing.py` | Lemmas 4, 5, 7, 9, the final inequalities and the constants of Theorems 19 and 20, in exact fractions with rational bounds for roots and logarithms |
| `code/small_cases.py` | tests of the identities on small cases; no proof depends on it |
| `code/prefix_law.py` | Lemma 22(a), (b) of Section 9 for depths up to 6, in exact fractions; no proof depends on it |
| `code/divergent_sum.py` | tests of the counting steps of Section 8 for n ≤ 10, in exact integers; no proof depends on it |

`words.cpp` was written by the referee, independently of `table.cpp`. The two programs share only the certificate. All 160 caps, all 128 ratios and M ≤ 2.32 hold in both. The smallest slack is 5·10⁻⁷. This is only the rounding slack of the certificate. The enclosures are

1.029477524·10⁻⁷ < μ < 1.029477525·10⁻⁷, V_{4.4} < 2.06798·10⁻⁷, V_{2.73} < 2.06436·10⁻⁷,

and the proof uses 1.0295·10⁻⁷, 2.071·10⁻⁷ and 2.068·10⁻⁷. The program that found the certificate is not part of the proof.

| constant | value | needs the table | needs a balance bound |
|---|---|---|---|
| 2.12, 2.32, 0.256 (Lemmas 2, 3) | | yes | no |
| 0.134 (Lemma 4) | | no | no |
| 30.15 (Lemma 5) | found 30.144 | yes | no |
| rate 8.79·10⁻⁸ in part 1 | | yes | no |
| c*(8·10⁻⁵) | 7.5637·10⁻⁸ | no | 80 ppm |
| 6.467·10⁻⁵ for part 2 | | yes | 80 ppm |

At 80 ppm the proof of the bounded moment under (Gap) could afford a constant up to 33.3 in Lemma 5.

### 6.2 Some decay of the imbalance is needed, and c* is the exact rate for the step in §5.3

**Without decay.** The bound η_n ≤ η̄ alone does not give a bounded moment. If in (5.1) all η_n were equal to η̄, then E Z_n would be constant, and E Z_n^{−D} would grow like e^{Λ_{η̄}(D)n}. So part 2 needs some decay of s_n, or other information.

**With decay.** Lemma 9 uses only three facts: the sign in (5.1) is fair given the past, η_n ≤ η̄, and E Z_nη_n decays at the rate c. The next proposition shows that with these facts alone the condition c > c* cannot be weakened to a smaller rate.

**Proposition 10.** *Let 0 < η < 1/3 and c < c\*(η). There are independent fair signs ε₁, ε₂, … and numbers η_n ∈ {0, η}, where η_n depends only on ε₁, …, ε_{n−1}, such that for Z₁ = 1, Z_{n+1} = Z_n(1 + ε_nη_n)*

E Z_nη_n = O(e^{−cn}) and E Z_n^{−D} → ∞.

*Proof.* Write Λ = Λ_η. Let ξ_i = log(1 + ε_iη) and S_n = ξ₁ + … + ξ_{n−1}. So E e^{−sξ_i} = e^{Λ(s)}, and Λ is strictly convex with Λ(0) = 0 and Λ(D) > 0.

*The minimum.* Put h(s) = Λ(s) − (s−D)Λ′(s). Then h(D) > 0 and h′ = −(s−D)Λ″ < 0 for s > D. The quotient Λ(s)/(s−D) has the derivative −h(s)/(s−D)². It tends to ∞ for s ↓ D. For s → ∞ we have Λ(s) = sm − log 2 + o(1) with m = −log(1−η), so h(s) → Dm − log 2. This is negative, because (1−η)^D > (2/3)^D = 1/2. So h has exactly one zero s₀ > D, the quotient has its minimum there, and c* = (1+D)Λ′(s₀).

*The model.* Let D < u < s₀ and ζ > 0, both chosen below, and x = Λ′(u) − ζ. Let 𝒜_n be the event S_j ≤ −x(j−1) for all j ≤ n. Put η_n = η on 𝒜_n and η_n = 0 otherwise. So Z_n = e^{S_n} on 𝒜_n, and Z stops when S first exceeds the line.

*Decay.* On 𝒜_n we have S_n + x(n−1) ≤ 0. Hence

E Z_nη_n = η·E[e^{S_n}; 𝒜_n] ≤ η·E e^{S_n − (u+1)(S_n + x(n−1))} = η·exp((n−1)[Λ(u) − (u+1)x]).

For u → s₀ and ζ → 0 the rate (u+1)x − Λ(u) tends to (s₀+1)Λ′(s₀) − (s₀−D)Λ′(s₀) = c*. So it is larger than c if u is close to s₀ and ζ is small.

*Growth.* **[Change of law.]** Let P̃ be the law under which the ξ_i are independent with the density e^{−uξ_i − Λ(u)} against the fair law. Under P̃ the mean of ξ_i is −Λ′(u) = −x − ζ. So S_j + x(j−1) is a random walk with negative drift, and with a probability ϖ > 0 it never becomes positive. By the law of large numbers the event 𝒜_n ∩ {S_n ≥ −(x+2ζ)(n−1)} has P̃-probability at least ϖ/2 for all large n. Therefore, as u > D,

E Z_n^{−D} ≥ E[e^{−DS_n}; 𝒜_n] = Ẽ[e^{(u−D)S_n + Λ(u)(n−1)}; 𝒜_n] ≥ (ϖ/2)·exp((n−1)[Λ(u) − (u−D)(x+2ζ)]).

The exponent is (n−1)[h(u) − (u−D)ζ]. As h(u) > 0, it is positive if ζ is small. ∎

As η → 0, c*(η)/η² tends to (1+D)(√D + √(1+D))²/2 = 11.818….

*Scope.* These models are not lengths of expansions. They show a limit of the argument in §5.3. They do not show that (Gap) is needed for part 2, and they say nothing against arguments that use more of the structure of the keys.

### 6.3 Why the depth J is fixed

The proof uses the comparison of §3 at the fixed depth J = 23. One could hope for a proof without a table, with one constant for all J. The next proposition shows that such a comparison would be a much stronger result. For J ≥ 1 let 𝓔_J be the energy (2.4) with w_J in place of w₂₃.

**Proposition 11.** *Suppose that for some constant C and infinitely many J the inequality P(u) ≤ C·𝓔_J(f), u(v) = f(2v), holds for all functions f on the keys of depth J+2 that are odd in the last colour. Then w_J(2v) ≥ 1/(4C) for these J and all colours v, and part 2 of Theorem 1 holds without any hypothesis on κ_n.*

*Proof.* Let v be a string of J+2 colours, v′ the string with the last colour changed, and f = 1 at 2v, −1 at 2v′ and 0 elsewhere. A^{±1} and B^{±1} change the first colour. So they fix neither v nor v′ and do not exchange them, and P(u) = 8. The key 2v lies in one list for each of the nine pairs of roles. In one of them it is alone. In each of the other eight lists its conductances 2w_iw_j/S have a sum of at most 2w_J(2v). The keys 2v and 2v′ do not lie in a common list, since the other key with seed 2 in a list with 2v is 2B^{±1}v. The same holds for 2v′, which has the same weight. So 𝓔_J(f) ≤ 2·8·2w_J(2v) = 32w_J(2v), and 8 ≤ 32C·w_J(2v).

Thus Z_J ≥ 1/(4C) for every key with seed 2 and infinitely many J. Since E Z_n^{−D} does not decrease with n ≥ 1 (Jensen), it is bounded by (4C)^D. Now use Lemma 8 and §5.5. ∎

A lower bound w_J(2v) ≥ c > 0 for all J and all colours says that the shortest expansions of a 2 grow like (3/2)^J. Whether this is true is open; see [CS].

## 7. Remarks

**The level 50 ppm.** With β = 5·10⁻⁵ in Lemma 7 the same proof (θ = 2.73) gives part 2 if the lower limit in (Gap) is larger than 1/27000. If one uses only κ_n ≤ 1 and not Lemma 4, 1/17000 is enough. Part 1 does not change. We state the theorem with 80 ppm because that level has had a line-by-line review.

**Good levels.** (Gap) follows if κ_n ≥ t for all n in a set of lower density ϑ with tϑ ≥ 1/14000, since κ_n ≥ 0 for all n. For example, κ_n ≥ 0.09 for one level in a hundred would be more than enough. So (Gap) allows κ_n → 0 along most levels. No such set of levels is known to exist.

**Consequences of part 2.** (1) By [CO, Theorem 2], p(n) = Θ(n^ρ) implies that the entropy of a window of n letters under Dekking's law (a shift-invariant probability on the smooth sequences) is ρ·log n + O(1). (2) By [CE, Theorem 3], a bounded moment and *in addition* the assumption that K omits a smooth word imply that K has at most n^{ρ−ε} factors of length n, for some ε > 0 and all large n. This has two hypotheses, and neither is proved. It does not say whether K omits a word.

**What the data show.** The first values are

| n | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| κ_n | 2 | 1 | 0.5 | 0.5 | 0.3016 | 0.2250 | 0.2002 | 0.1657 | 0.1292 | 0.1121 | 0.1010 | 0.0959 |

For 13 ≤ n ≤ 23 the computed values lie between 0.0940 and 0.0958; the last one is 0.0951. This is more than 1300 times the number needed in (Gap). **These numbers prove nothing about the limit.** (Gap) concerns n → ∞, and no finite list of values can decide it. The values come from an iteration in floating point, which estimates the gap from above, so they are not lower bounds. For n ≤ 17 the lower bound κ_n ≥ 0.094 is certified in exact integers in [GS, §5.0, (E3)]. For the loss, κ_n/δ_n is between 1.84 and 2.56 for 5 ≤ n ≤ 9 when J is an odd number from 3 to n, and it is 1.73 for J = n = 14. So the constant 30.15 of Lemma 5 is far from optimal. (`code/gaps.cpp`)

## 8. If only the sum of the gaps diverges

(Gap) asks for a numerical threshold. Here the same numbers κ_n are used without one: it is enough that their sum diverges. The conclusion is much weaker and concerns one sequence.

### 8.1 The statement

X is the set of two-sided sequences over {1,2} all of whose finite factors are smooth [DZ, §0.1], and X⁺ is the set of the right halves x₀x₁x₂… of its elements. We call the elements of X⁺ *right-infinite smooth sequences*. Such a sequence may begin inside a run, and the same holds in every row above it. Let z_N(x) be the number of 2s minus the number of 1s among the first N letters of x. For a string v of n colours let v\* be v with the last colour changed. Let ψ_n be the share of the strings v (each counted once) for which some smooth word w, crossed letter by letter, leads from v to v\*.

**Theorem 12.** *Suppose that no x ∈ X⁺ has z_N(x) = 0 for infinitely many N. Then there is n₀ such that for all N > n₀*

2^{−n₀}·∏_{n=n₀}^{N−1}(1 + κ_n) ≤ (1 − ψ_N)/2.  (8.1)

*So ∏_{n≥n₀}(1 + κ_n) ≤ 2^{n₀−1}, Σκ_n < ∞, and ψ_N ≤ 1 − 2^{1−n₀} for all N > n₀.*

**Corollary 13.** *If Σκ_n = ∞, then some right-infinite smooth sequence has equally many 1s and 2s in infinitely many of its beginnings.* It is enough that κ_n ≥ c/n for some c > 0 and all large n, or that limsup κ_n > 0, or that limsup N⁻¹Σ_{n≤N}κ_n > 0. The same conclusion holds if limsup ψ_n = 1.

**Corollary 14.** *For each n join every string v of n colours to v\* by a path with steps A^{±1}, B^{±1}, and let m_n be the largest number of these paths through one edge (v,c), which joins v to g_c(v). If Σ1/m_n = ∞, the conclusion of Corollary 13 holds. In particular it holds if v ↦ v\* is a product of ℓ_n factors A^{±1}, B^{±1} and Σ1/ℓ_n = ∞.*

**None of these hypotheses is proved.** That Σκ_n = ∞ is open. The only lower bounds for κ_n that we can prove for all n are exponentially small: κ₁ = 2 and κ_{n+1} ≥ κ_n/4, so κ_n ≥ 2·4^{1−n} (§8.3). The values of §7, near 0.095 for 13 ≤ n ≤ 23, prove nothing about the sum. As n₀ is not known, finitely many values give no contradiction either.

**Nothing follows for K.** The sequence in Corollary 13 is not constructed, it need not be K, and nothing is said about the density of its 2s. The proof cannot be run inside the set of sequences whose factors all occur in K. It needs a set that is closed under the exchange of 1 and 2, as X⁺ is, and for K this closure is equivalent to Dekking's conjecture that every smooth word occurs in K [De].

### 8.2 The proof

Suppose that no x ∈ X⁺ has z_N(x) = 0 for infinitely many N. For a string v = v₁⋯v_n and x ∈ X⁺ let E_v(x) = R_{v_n}(⋯R_{v₁}(x)⋯). Expanding the two-sided sequence, with a run that starts at place 0, shows E_v(x) ∈ X⁺ [DZ, Lemma 0.1]. As in Lemma 1, for a word w = w₁⋯w_l

E_v(wx) = E_v(w)·E_{g_w(v)}(x), g_w = g_{w_l}∘⋯∘g_{w₁}.  (8.2)

E_{v\*}(x) is E_v(x) with 1 and 2 exchanged. By (1.1) the map v ↦ v\* commutes with A and B.

**Lemma 15 (signs).** *Every x ∈ X⁺ has a sign: z_N(x) → +∞ or z_N(x) → −∞. Removing or adding finitely many letters at the beginning does not change it, as long as we stay in X⁺. Exchanging 1 and 2 reverses it.*

*Proof.* If |z_N(x)| does not tend to ∞, some value is taken for infinitely many N. Remove the letters up to the first such N. The rest is in X⁺ and has z = 0 infinitely often, which is excluded. Since z_N changes by ±1, the sign is constant from some place on. The other claims are clear. ∎

Let 𝒫_n be the set of the strings v of n colours such that E_v(x) has the sign + for *every* x ∈ X⁺, let ℳ_n be the same set for the sign −, and 𝒰_n the set of the other strings. Then ℳ_n = {v\* : v ∈ 𝒫_n}.

**Lemma 16 (start).** *𝒫_{n₀} is not empty for some n₀.*

*Proof.* X⁺ is compact. It is the union of the closed sets {x : z_N(x) ≥ −k for all N} and {x : z_N(x) ≤ k for all N}, k ≥ 0, by Lemma 15. By Baire's theorem one of them contains all x ∈ X⁺ that begin with a certain smooth word u. Exchange 1 and 2 if necessary; then all these x have the sign +. By Lemma 15 every sequence in X⁺ that contains u anywhere has the sign +. By [DZ, Corollary 0.4(b)] every smooth word lies in an expansion of the letter 2, so u is a factor of W_m(2v) for some m and v. By (2.1) this is W_{m+1}(12v). Put n₀ = m+1 and v′ = 2v. For every x ∈ X⁺ the sequence E_{v′}(x) begins with W_{n₀}(1v′) or W_{n₀}(2v′), and by (2.1) the first is a beginning of the second. So E_{v′}(x) contains u, and v′ ∈ 𝒫_{n₀}. ∎

**Lemma 17.** *(a) No smooth word leads from 𝒫_n to ℳ_n or from ℳ_n to 𝒫_n. In particular A^{±1} and B^{±1} do not. (b) If v ∈ 𝒫_n or g_c(v) ∈ 𝒫_n, then cv ∈ 𝒫_{n+1}; the same holds for ℳ.*

*Proof.* (a) Let w be smooth. It occurs in an element of X [DZ, §0.1], so there is x with wx ∈ X⁺ and x ∈ X⁺. By (8.2) and Lemma 15, E_v(wx) and E_{g_w(v)}(x) have the same sign. (b) E_{cv}(x) = E_v(R_c(x)), and R_c(x) = cx′ with x′ ∈ X⁺. So the sign is that of E_v(cx′), and by (8.2) also that of E_{g_c(v)}(x′). ∎

*End of the proof.* Let ∂_n = |A𝒫_n∖𝒫_n| + |B𝒫_n∖𝒫_n| and h_n = |𝒫_n|/2ⁿ.

*Going up.* By Lemma 17(b), cv ∈ 𝒰_{n+1} only if v and g_c(v) are in 𝒰_n. So |𝒰_{n+1}| ≤ 2|𝒰_n| − |A𝒰_n∖𝒰_n| − |B𝒰_n∖𝒰_n|. Let g be A or B, and 𝒬 = 𝒫_n ∪ ℳ_n the complement of 𝒰_n. Then |g𝒰_n∖𝒰_n| = |g𝒬∖𝒬|, and by Lemma 17(a) and the symmetry v ↦ v\* this is 2|g𝒫_n∖𝒫_n|. Hence

|𝒰_{n+1}| ≤ 2|𝒰_n| − 2∂_n.  (8.3)

*The gap.* Let f be 1 on 𝒫_n, −1 on ℳ_n and 0 on 𝒰_n. It is odd. By Lemma 17(a), (f(v) − f(gv))² is 1 if exactly one of v, gv lies in 𝒬, and 0 otherwise. The value 1 occurs for 2|g𝒬∖𝒬| = 4|g𝒫_n∖𝒫_n| strings. So P(f) = 4∂_n, while Σf² = 2|𝒫_n|, and the definition of κ_n gives

∂_n ≥ 2κ_n·|𝒫_n|.  (8.4)

*Together.* |𝒰_n|/2ⁿ = 1 − 2h_n. So (8.3) and (8.4) give 1 − 2h_{n+1} ≤ 1 − 2h_n − 2κ_nh_n, that is, **h_{n+1} ≥ (1 + κ_n)·h_n**. As h_{n₀} ≥ 2^{−n₀}, the left side of (8.1) is at most h_N. By Lemma 17(a) no string of 𝒫_N ∪ ℳ_N is counted in ψ_N, so 2h_N ≤ 1 − ψ_N. This is (8.1). The left side of (8.1) is therefore at most ½, which gives the other claims. ∎

Corollary 13 follows, since each of its hypotheses contradicts the last line of Theorem 12.

*Proof of Corollary 14.* For v ∈ 𝒫_n the path to v\* ∈ ℳ_n leaves 𝒫_n through one of the 2∂_n edges (v,c) with exactly one end in 𝒫_n. So |𝒫_n| ≤ 2∂_nm_n, and (8.3) gives h_{n+1} ≥ (1 + 1/(4m_n))·h_n. Now argue as before. If one product of ℓ_n factors is used for all v, then at each step the paths are at different strings, so each edge is used at most ℓ_n times. ∎

*The unknown level.* If one smooth word, crossed letter by letter, visits all strings of n colours, then it leads from v to v\* or from v\* to v for each v, so 𝒫_n is empty. There is such a word of 600 683 645 letters for n = 24 [FL, §6.6 and §10], computer-assisted, and a nonempty 𝒫_n makes all later ones nonempty by Lemma 17(b). So n₀ ≥ 25. The theorem does not use this.

### 8.3 Comparison

**The exponential lower bound.** Let u be odd on strings of n+1 colours, u₁(v) = u(1v) and u₂(v) = u(2v). By (1.2), P(u) is the sum of the squared norms of u₁ − u₂∘A, u₂ − u₁∘B, u₁ − u₂∘A² and u₂ − u₁∘B². Now u₁ − u₁∘A = (u₁ − u₂∘A²) − (u₁ − u₂∘A)∘A, and u₁∘B − u₁∘B² = (u₂ − u₁∘B²) − (u₂ − u₁∘B); similarly for u₂. With (s+t)² ≤ 2s² + 2t² this gives P(u₁) + P(u₂) ≤ 4P(u), so κ_{n+1} ≥ κ_n/4.

**(Gap) gives more.** Under (Gap) the sum diverges, so Corollary 13 applies. But then Theorem 1 gives density 1/2 for almost every sequence under Dekking's law, because s_n is the mean of |d_n|/L_n over the tile of height n around a typical site [DL, Lemma 2.1(a)], and it tends to 0. (The frequency of the 2s exists almost surely by the ergodic theorem, and the tiles grow on both sides of the site.) **[Law: a typical site under Dekking's law.]** Section 9 gives ergodicity, and with it density 1/2, under a weaker hypothesis. For still smaller positive averages we have, besides Corollary 13, only the statement on amenability in §3.3.

**Other ways to the same conclusion.** Σκ_n = ∞ is weaker than the other conditions on the κ_n that we use, but it is not the only way to a sequence as in Corollary 13. A balanced ergodic law gives one too. The following is a case of Atkinson's theorem on recurrence [At].

**Lemma 18.** *Let λ be an ergodic shift-invariant probability on X with λ{x₀ = 2} = 1/2. Then λ-almost every x has a shift whose right half has z_N = 0 for infinitely many N.* **[Law: λ, seen from site 0.]**

*Proof.* Otherwise, by ergodicity, |z_N| → ∞ almost surely, and with one sign, say +. Let F be the event that z_M ≥ 1 for all M ≥ 1. The minimum min_{M≥N} z_M grows by 1 from N to N+1 if the sequence shifted by N is in F, and it stays constant otherwise. It tends to ∞, so λ(F) > 0, and by the ergodic theorem it grows like λ(F)·N. But it is at most z_N = o(N), a contradiction. ∎

So the conclusion of Corollary 13 also holds if Dekking's law is ergodic, or if a set of positive mass of its ergodic components is invariant under the exchange of 1 and 2. Both are open [DL].

## 9. Small eigenvalues and the ergodicity of Dekking's law

This section does not use Section 8, and of the proof of Theorem 1 it uses only Lemmas 2, 3 and 5, the number μ, the paths of Lemma 6(a) and the bound of the Hellinger distance before (4.2).

### 9.1 The statements

Let ν be Dekking's law on the set X of two-sided smooth sequences [De], [DL, §2]. It is invariant under the shift S and under the exchange C of 1 and 2. Dekking conjectured that it is the only shift-invariant probability on X. Even its ergodicity is open.

Let 𝖬 be the average ¼(A + A⁻¹ + B + B⁻¹) on the odd functions on strings of n colours, as in §3.3. The gap κ_n is the smallest eigenvalue of 1 − 𝖬. **The main result, in words: if ν is not ergodic, then at every large level n exponentially many eigenvalues of 1 − 𝖬 lie below a small fixed number.** For example, at least 2^{0.00018n} of them are smaller than 0.01 for all large n. The exact statement is Theorem 20 in §9.4. The number can be as small as 1/262000, with a much smaller exponent. For the first eigenvalue alone this gives the following, which has a shorter proof.

**Theorem 19 (computer-assisted).** *If κ_n ≥ 1/262000 for infinitely many n, then ν is ergodic. Equivalently: if ν is not ergodic, then κ_n < 1/262000 = 3.81…·10⁻⁶ for all large n.*

(Gap) implies the hypothesis, since 1/262000 < 1/14000. The computed κ_n are about 0.095 for 13 ≤ n ≤ 23. So if ν is not ergodic, κ_n must later fall by a factor of more than 24000. **The table does not exclude this. That κ_n stays above a positive number along some subsequence is open.** It is a strong hypothesis: κ_n would not tend to 0, so by §3.3 the group G would not be amenable, and this is open too.

If ν is ergodic, then almost every sequence under ν has density 1/2, since ν is invariant under C. So the hypothesis of Theorem 19 gives density 1/2 for typical sequences too. Nothing follows for K, for the order of p(n), or for the question whether ν is the only invariant law.

The idea is known in other settings. A spectral gap forces ergodicity for group actions [CG]. For translation flows on compact surfaces it is enough that the squared systole along the Teichmüller flow has a divergent integral, because an invariant function has a bounded total energy [Tr]. See §11.

### 9.2 Proof of Theorem 19

Suppose that ν is not ergodic. Let 𝔟 be the mass of the ergodic components of ν that are invariant under C, and β = 1 − 𝔟.

**Step 1 (many components are not invariant under C).** *β ≥ 121/202.* This is [FL, Theorem A(b)], proved by hand there: 𝔟 ≤ 81/202. That β > 0 has a short proof, which shows where the ergodic components enter. Suppose that every shift-invariant event is invariant under C, up to null sets, and let F be a bounded shift-invariant function. Up to a shift and the exchange C, x is determined by its sequence of run lengths Δx. So F(x) = F₁(Δx) almost surely, and F₁ is shift-invariant. The law of Δx has the density 2y₀/3 with respect to ν [DL, Lemma 2.1(d)], so it has the same null sets, and the argument applies to F₁. By induction F is a function of Δᵏx for every k. In the construction of ν by independent labels [DL, §2], Δᵏx is a function of the labels with index at least k. By Kolmogorov's zero-one law F is constant, and ν is ergodic.

**Step 2 (an odd martingale).** *Law: ν, seen from site 0.* Let ξ be the ergodic component of x. If ξ is not invariant under C, let w be the first word, in a fixed list of all words, with ξ[w] ≠ ξ[Cw], and let F(x) be the sign of ξ[w] − ξ[Cw]. If ξ is invariant under C, let F(x) = 0. So F is shift-invariant, F∘C = −F, and ν{|F| = 1} = β.

Let Y_n be the key of depth n of the tile of height n that contains site 0: the seed is the letter of row n, and the colours are the first letters of the lower rows in this tile. By [DL, §2 and Lemma 2.1(a)] the following holds.

- Y_n has the law w_nU_n. **[Law of a typical site; its density against the fair law is w_n.]**
- Given Y₁, …, Y_n, the key Y_{n+1} is one of the three parents of Y_n, each with probability 1/3. So Y₁, Y₂, … is the path with the law P of Lemma 6(a), without cancellation.
- Given Y_n, the place of site 0 in its tile is uniform.

Put Φ_n(y) = E[F | Y_n = y]. Let 𝒢_n be the σ-algebra of Y_n and of the place of site 0 in its tile. It increases with n, and it generates everything up to null sets, since the tiles grow on both sides of the site. As ν and F are shift-invariant, the place says nothing about F, so E[F | 𝒢_n] = Φ_n(Y_n). Hence Φ_n(Y_n) is a martingale that converges to F in L². This gives |Φ_n| ≤ 1,

E Φ_n(Y_n)² → β and E(Φ_{n+2}(Y_{n+2}) − Φ_n(Y_n))² = E Φ_{n+2}(Y_{n+2})² − E Φ_n(Y_n)² → 0.  (9.1)

C changes the last colour of Y_n and nothing else in it. So Φ_n is odd in the last colour.

**Step 3 (from the site law to the weights of depth 23).** Let n ≥ 23 and r = w₂₃U_n as in §2.2. Put

g_n = Φ_n·√(w_n/w₂₃).

Neither w_n nor w₂₃ reads the last colour, so g_n is odd in it. **[Change of law: w_nU_n → r.]** It costs nothing in the norm: E_r g_n² = E Φ_n(Y_n)² by the choice of the factor. The cost appears in the loss.

Let R be the law of a key Y ~ r with two independent uniform roles, and let Z be the grandparent that is reached. Under R it has the law w₂₅U_{n+2}. Let Q be the law of (Y_n, the next two roles) under ν, where Z = Y_{n+2}. The roles are uniform under both laws, so dQ/dR = w_n(Y)/w₂₃(Y). Let Q′ be the law under which Z has the same law as under Q, namely w_{n+2}U_{n+2}, and the way back from Z is drawn as under R. So dQ′/dR = w_{n+2}(Z)/w₂₅(Z). As a predictor of g_n take h = Φ_{n+2}·√(w_{n+2}/w₂₅), a function of Z. By the triangle inequality in L²(R), and since |Φ_{n+2}| ≤ 1,

√𝓓(g_n) ≤ ‖Φ_n(Y)√(dQ/dR) − Φ_{n+2}(Z)√(dQ′/dR)‖ ≤ ‖Φ_n(Y_n) − Φ_{n+2}(Y_{n+2})‖_{L²(ν)} + ‖√(dQ/dR) − √(dQ′/dR)‖.  (9.2)

The first term tends to 0 by (9.1). The square of the second is at most D(Q‖Q′), as before (4.2). Put 𝓗_n = E log w_n(Y_n) (law: ν). Then

D(Q‖Q′) = E log(w_n(Y_n)/w₂₃(Y_n)) − E log(w_{n+2}(Y_{n+2})/w₂₅(Y_{n+2})) = μ − (𝓗_{n+2} − 𝓗_n).  (9.3)

For the last equality note that w_m is a martingale under the fair law. So the first 23 symbols have the same law under Y_n and under Y_{n+2}, with the density w₂₃, and the first 25 symbols of Y_{n+2} have the law π of §4. Hence E log w₂₃(Y_n) = E log w₂₃(Y_{n+2}), and E log(w₂₅/w₂₃)(Y_{n+2}) = E_πφ = μ.

Finally 𝓗_n = E_{U_n}[w_n log w_n]. As x log x is convex and w_n is a martingale under the fair law, 𝓗_n does not decrease. So D(Q‖Q′) ≤ μ for every such n, without an average over n. With (9.2) and (9.1),

limsup δ_n ≤ limsup 𝓓(g_n)/E_r g_n² ≤ μ/β.

**Step 4 (from the weights to counting).** Put

δ(t) = t/(18(√1.2296 + √(0.256t))²).  (9.4)

This increases with t. The proof of Lemma 5, before its last sentence, gives δ_n ≥ δ(κ_n) for all n ≥ 23. **[Change of law: weights w₂₃ → counting measure.]** If κ_n ≥ 1/262000 for infinitely many n, then for these n

δ_n ≥ δ(1/262000) > 1.0295·10⁻⁷·202/121 ≥ μ/β,

with a fixed positive difference (`code/closing.py`). This contradicts limsup δ_n ≤ μ/β. ∎

### 9.3 Remarks

- **Density 1/2 would not be enough.** That almost every component has density 1/2 does not make ν ergodic: a component with density 1/2 can still differ from its image under C, and there can be many. The proof therefore applies the gap to the sign F of the component and not to the letters. The gap bounds *all* odd functions.
- **What is not used.** Part 1 of Theorem 1, the decay of s_n and the balance bound are not used. (Gap) concerns an average; here a subsequence of levels is enough, because (9.2) and (9.3) hold at every level.
- **The threshold does not go to 0 in this way.** One could replace the depth 23 by a larger depth J. This would replace μ by the relative entropy between the depths J and J+2, and we do not know that it tends to 0. We also have no bound for the constant in Lemma 5 at depth J. It may grow exponentially in J, and by Proposition 11 a bound for all J in the comparison of Lemma 2 would already prove the order of p(n).
- **A consistency check: the letters 1 and 3.** Expansion of a 1 or of a 3 changes every colour, since all row lengths are odd. For n ≥ 2 the function that is 1 if the first and the last colour agree, and −1 otherwise, is odd in the last colour and is not changed by either map. So the analogous gaps are κ_n = 0 for n ≥ 2. No ergodic law on the smooth sequences over {1,3} is invariant under the exchange [FL, §8]. The analogue of ν is invariant under it [DL, §4], so it is not ergodic. This agrees with Theorem 19, whose constants we computed for {1,2} only.

### 9.4 Exponentially many small eigenvalues at every large level

**Statement.** Let κ₁(n) ≤ κ₂(n) ≤ … be the eigenvalues of 1 − 𝖬 on the space 𝒱_n of odd functions (§3.3), with multiplicity. So κ₁(n) = κ_n. For t > 0 let N_t(n) be the number of i with κ_i(n) < t, and let δ(t) be as in (9.4).

Let q_n = w_nU_n be the law of Y_n, and let 𝔥 be the limit of −(1/n)·log₂ q_n(Y_n). Since q_n(Y_n) = L_n(Y_n)/(2·3ⁿ), it exists and is constant ν-almost surely [DL, Theorem 6.1(a)]. By hand, q_n(y) ≤ 2(5/9)ⁿ for all y [SR, §5], so 𝔥 ≥ log₂(9/5) > 0.847. With 𝔟 ≤ 81/202 this gives **𝔥 − 𝔟 > 0.44**. With a computer-assisted theorem 𝔥 is within 10⁻⁹ of 1 ([DZ, Theorem 23]; by the proof of [DL, Theorem 6.1], 𝔥 = d/log 2 with the dimension d that is called d(ν) there), and then **𝔥 − 𝔟 > 0.59**.

**Theorem 20 (computer-assisted).** *Suppose that ν is not ergodic. Let t > 0 and 0 < α < 1 satisfy*

√((1−𝔟)·δ(t)) > √μ + √(2(log 2)·𝔟α/(1−α)).  (9.5)

*Then for every s < (𝔥−𝔟)α and all large n, at least 2^{sn} of the 2^{n−1} eigenvalues of 1 − 𝖬 on 𝒱_n are smaller than t.*

As 𝔟 ≤ 81/202, (9.5) holds in the following cases (`code/closing.py`, in exact fractions).

| t | α | s, with 𝔥 − 𝔟 > 0.44 (by hand) | s, with 𝔥 − 𝔟 > 0.59 (computer-assisted) |
|---|---|---|---|
| 1/262000 | 10⁻¹³ | 4.4·10⁻¹⁴ | 5.9·10⁻¹⁴ |
| 0.001 | 4.1·10⁻⁵ | 1.8·10⁻⁵ | 2.4·10⁻⁵ |
| 0.01 | 4.2·10⁻⁴ | 1.8·10⁻⁴ | 2.4·10⁻⁴ |
| 0.08 | 2.9·10⁻³ | 1.2·10⁻³ | 1.7·10⁻³ |

All four lines are computer-assisted through δ(t) and μ. "By hand" refers to the exponent only. The first line contains Theorem 19, since 2^{sn} > 0. If 𝔟 = 0, (9.5) only asks δ(t) > μ, which holds for t = 1/438000, and every s < 𝔥 is allowed.

*What the numbers say.* Theorem 19 tests one function. Here a family of functions is tested. Its total norm is the same, and the change of law is paid only once. A larger t leaves room in (9.5), and this room is spent on the entropy of the keys that index the family. So the line t = 0.08 does not contain Theorem 19: it speaks of very many eigenvalues below a much larger number. For 13 ≤ n ≤ 23 even the first eigenvalue is computed to be near 0.095 (floating point; certified to be at least 0.094 for n ≤ 17), so no eigenvalue below 0.08 is seen. This is no contradiction, because the theorem gives no level from which on it holds.

*Its price.* In other words: if for some t and s as in the theorem fewer than 2^{sn} odd eigenvalues lie below t for infinitely many n, then ν is ergodic. So exponentially many small eigenvalues can be allowed in a proof of ergodicity. But this hypothesis too would show that G is not amenable. Indeed let G be amenable and t < 1. By §3.3 the eigenvalue distributions σ_n of 𝖬 on 𝒱_n satisfy liminf ∫((1+x)/2)^k dσ_n ≥ ∫((1+x)/2)^k dν_G ≥ c(1−t/4)^k with c = ν_G((1−t/2, 1]) > 0. The part x ≤ 1−t contributes at most (1−t/2)^k. Take k large: for all large n a fixed positive share of all odd eigenvalues lies below t.

**Notation for the proof.** For a key y let y\* be y with the last colour changed. For a key y of depth l and a key u of depth m ≤ l let p_y(u) be the share of the sites of the tile of y that lie in its subtiles of height m with the key u. So p_y(u) = ν(Y_m = u | Y_l = y). The tile of y\* is the tile of y with 1 and 2 exchanged, so p_{y\*}(u\*) = p_y(u). Let 𝖲_l be the matrix with the entries √p_y(u), as an operator from ℓ²(keys u of depth m) to L²(q_l). Its rows 𝖲_l(y) have norm 1. Put Δ_{m,l} = H(Y_m | Y_{l+2}) − H(Y_m | Y_l), entropies in bits, law ν.

**Lemma 21.** **[Law: ν, seen from site 0.]** *(a) For every η > 0 there are ε_m → 0 such that for all l ≥ m, 𝖲_l = 𝖲′ + 𝖲″ with ‖𝖲′‖² ≤ 2^{−(𝔥−𝔟−2η)m} in operator norm and ‖𝖲″‖² ≤ ε_m in Hilbert–Schmidt norm.*
*(b) E‖𝖲_l(Y_l) − 𝖲_{l+2}(Y_{l+2})‖² ≤ (log 2)·Δ_{m,l}. All Δ_{m,l} are ≥ 0, and Σ_{l=m}^{N} Δ_{m,l} ≤ 2A_m for all N, with numbers A_m such that A_m/m → 𝔟.*

*Proof.* (a) Let 𝖲″ keep the entries with q_m(u) > 2^{−(𝔥−η)m} or p_y(u) < 2^{−(𝔟+η)m}, and 𝖲′ the others. Then ‖𝖲″‖² is the ν-probability that (Y_l, Y_m) is in one of these two cases. The first has probability o(1) by the definition of 𝔥. For the second let f_m(u;ξ) be the frequency of the key u among the m-tiles of the component ξ of x. Given ξ and Y_l, site 0 is uniform in its tile [SR, (5.1)], so E[f_m(Y_m;ξ)/p_{Y_l}(Y_m) | ξ, Y_l] ≤ Σ_u f_m(u;ξ) = 1. By Markov's inequality p_{Y_l}(Y_m) ≥ 2^{−ηm/2}·f_m(Y_m;ξ), except with probability at most 2^{−ηm/2}. And −(1/m)log₂ f_m(Y_m;ξ) → 𝔟 almost surely [SR, Corollary R(a)]. So the second case has probability o(1), uniformly in l. A row of 𝖲′ has at most 2^{(𝔟+η)m} entries that are not 0, and Σ_y q_l(y)p_y(u) = q_m(u). By Cauchy–Schwarz in each row, ‖𝖲′a‖² ≤ 2^{(𝔟+η)m}·Σ q_m(u)a_u², where only the u with q_m(u) ≤ 2^{−(𝔥−η)m} count. This is the bound for 𝖲′.

(b) Given Y_{l+2}, the law of Y_m is the mixture of the laws p_c over the subtiles c of height l, weighted by their lengths, and Y_l is one of these c, chosen with these weights. So the mean relative entropy of p_{Y_l} against p_{Y_{l+2}} is the mutual information of Y_m and Y_l given Y_{l+2}. It is (log 2)Δ_{m,l} ≥ 0, since Y_m depends on Y_{l+2} only through Y_l. It bounds Σ(√p − √p′)², as before (4.2). The sum telescopes to at most H(Y_m | Y_{N+1}) + H(Y_m | Y_{N+2}) ≤ 2A_m [SR, Theorem 1(a)]. ∎

**Lemma 22 (prefixes).** *Let l < n, and let y|l be the key of the first l+1 symbols of y.*
*(a) If Y has the law q_n, then Y|l has the density ρ(y) = 1 + d_l(y)/(3L_l(y)) with respect to q_l. So ρ ≤ 4/3 and ρ(y) + ρ(y\*) = 2.*
*(b) Under ν the pair (Y_n|l, Y_{n+2}|(l+2)) has the density ρ(first entry) with respect to the law of (Y_l, Y_{l+2}).*
*(c) E‖𝖲_l(Y_n|l) − 𝖲_{l+2}(Y_{n+2}|(l+2))‖² ≤ (log 2)·Δ_{m,l}.*

**[Change of law: the prefix of the key of a site is not the key of a site; the density is at most 4/3.]**

*Proof.* (a) The mean of w_n over the colours after y_l is w_{l+1}, which still reads y_l. By Lemma 1(iii), w_{l+1}/w_l = L_{l+1}/(qL_l) = 1 + d_l/(3L_l), and d_l changes sign with y_l. (b) Given Y_n, the key Y_{n+2} is reached by two independent uniform roles. A role puts a symbol in front, for one of the roles after T⁻¹, and T⁻¹ preserves prefixes. So cutting commutes with the roles. Use (a). (c) The map y ↦ y\* commutes with cutting and with the roles, and it preserves the law of (Y_l, Y_{l+2}). It permutes the columns of both matrices in the same way, so it does not change the squared distance. By (b) the mean on the left is the mean of ρ times this distance under the law of (Y_l, Y_{l+2}), and by symmetry ρ can be replaced by ½(ρ(y) + ρ(y\*)) = 1. Use Lemma 21(b). ∎

*Proof of Theorem 20.* Suppose that s < (𝔥−𝔟)α and that N_t(n) < 2^{sn} for infinitely many n. Choose η > 0 with s < (𝔥−𝔟−2η)α. Let n be one of these levels, large, and m = ⌊αn⌋. By Lemma 21(b) there is l with m ≤ l < n and Δ_{m,l} ≤ 2A_m/(n−m).

*(1) The family.* With Φ_n as in §9.2 put, for the keys u of depth m,

f_u(y) = Φ_n(y)·√p_{y|l}(u), f′_u(z) = Φ_{n+2}(z)·√p_{z|(l+2)}(u), G_u = f_u·√(w_n/w₂₃).

The prefix y|l does not contain the last colour of y, so every G_u is odd in it. The squares √p² have the sum 1 over u, so E_r Σ_u G_u² = E Φ_n(Y_n)² → 1 − 𝔟.

*(2) The loss.* Step 3 of §9.2 applies to all G_u at once, with the predictors f′_u·√(w_{n+2}/w₂₅), and since Σ_u f′_u² ≤ 1, the change of law costs √μ once and not once for each u:

(Σ_u 𝓓(G_u))^{1/2} ≤ (E Σ_u (f_u(Y_n) − f′_u(Y_{n+2}))²)^{1/2} + √μ ≤ ‖Φ_n(Y_n) − Φ_{n+2}(Y_{n+2})‖ + √((log 2)Δ_{m,l}) + √μ.  (9.6)

The second inequality is Lemma 22(c), since |Φ_{n+2}| ≤ 1 and the rows have norm 1.

*(3) The gap.* Let 𝒲 be the space of the functions F on keys of depth n that are odd in the last colour and for which F(2v), as a function of v, is orthogonal in counting measure to the eigenvectors of 1 − 𝖬 in 𝒱_n with eigenvalues below t. Its codimension among the odd functions is at most N_t(n). For F in 𝒲 and u(v) = F(2v) we have P(u) ≥ 4tΣu². Lemmas 2 and 3 hold for all F, so the proof of Lemma 5 gives 𝓓(F) ≥ δ(t)·E_rF². **[Change of law: r → counting measure, paid by δ(t).]** 𝓓 is a quadratic form on the odd functions in L²(r). By the min–max principle its spectral projection Π to the part below δ(t) has rank at most N_t(n) < 2^{sn}. So

Σ_u 𝓓(G_u) ≥ δ(t)·(Σ_u‖G_u‖² − Σ_u‖ΠG_u‖²), norms in L²(r).

*(4) The projection is small.* Multiplication by √(w_n/w₂₃) is an isometry from L²(q_n) to L²(r). By Lemma 22(a) and |Φ_n| ≤ 1, passing from 𝖲_l to the matrix (f_u(y)) enlarges squared norms by at most 4/3. Split 𝖲_l by Lemma 21(a). Both parts give functions that are odd in the last colour, because y|l does not contain it. As the rank of Π is below 2^{sn},

(Σ_u‖ΠG_u‖²)^{1/2} ≤ (2^{sn}·(4/3)·2^{−(𝔥−𝔟−2η)m})^{1/2} + ((4/3)·ε_m)^{1/2} → 0.

*(5) The limit.* Let n → ∞ along these levels. The first term on the right of (9.6) tends to 0 by (9.1), and Δ_{m,l} ≤ 2A_m/(n−m), which tends to 2𝔟α/(1−α). So √((1−𝔟)δ(t)) ≤ √μ + √(2(log 2)𝔟α/(1−α)), against (9.5). ∎

## 10. What is not proved

- **The hypothesis.** We have no positive lower bound for the average of κ_n, and not even a proof that κ_n does not tend to 0, or that Σκ_n = ∞. The hypothesis of Theorem 19 is open too: we know no positive lower bound for κ_n along any subsequence. So is the hypothesis that Theorem 20 allows (fewer than 2^{sn} odd eigenvalues below t for infinitely many n), which for t = 1/262000 is weaker, and so is the ergodicity of Dekking's law.
- **The upper bound for p(n).** The order n^ρ stays a conjecture.
- **A converse.** We do not know whether part 1 or part 2 implies anything about κ_n.
- **Any unconditional statement on K itself.** The theorem does not say that every smooth word occurs in K (Dekking's conjecture), and it does not say that the 2s in K have density 1/2 (Keane's question). We cannot derive either of them from (Gap). The colours are fair or free here, and p(n) counts all smooth words. Section 8 speaks of some sequence in the set of all smooth sequences, and Section 9 of typical sequences under Dekking's law, not of K.

## 11. Credits and earlier work

"We did not find" refers to our own notes, a bibliography of the Kolakoski literature and a few short web searches. No database of mathematical reviews was searched.

- **The order of p(n).** The conjecture is due to Dekking, and in general to Sing; see [CH, §1.2.4 and Conjecture 1.19]. The lower bound and the tree of records are from [CH], who extend work of Weakley [W]. That the critical inverse moment decides the order of p(n) is from our note [OA, Theorem 4]; §5.5 gives a short proof of the direction that we need. The idea of using negative powers of the lengths is also in Correia's preprint [Co]. Other sufficient conditions for the order n^ρ are known: Weakley's conjecture on the lengths of bispecial words [CH, Theorem 1.23 and Conjecture 1.24], and sufficiently fast convergence of the letter frequencies to 1/2, uniformly in all smooth words [CH, Theorem 1.35(iii)], [Co, Theorem 2]. None of them is known to hold. We do not know how they are related to (Gap).
- **The gaps κ_n** and the group generated by A and B are studied in [GS].
- **Tools.** The comparison of energies by weighted paths is a standard method; see Diaconis and Saloff-Coste [DS]. Kesten's theorem, the entropy inequality in step (d) of Lemma 6, and the bound of the Hellinger distance by relative entropy are classical. So are changes of measure for random walks, which prove Proposition 10.
- **Section 8.** Baire's theorem and the easy direction of Cheeger's inequality are standard tools, and Lemma 18 is a case of a theorem of Atkinson. We found the statement of Theorem 12 nowhere in our notes; the literature was not searched for it.
- **Section 9.** The law ν and the conjecture on it are Dekking's [De]. The bound for the balanced components is from [FL]. That a spectral gap implies ergodicity is a familiar principle for group actions (see Conze and Guivarc'h [CG]). For translation flows Treviño [Tr, Theorem 3], after Masur, derives unique ergodicity from a divergent integral of the squared systole along the Teichmüller flow; the proof of ergodicity bounds the total energy of an invariant function. Theorems 19 and 20 follow the same idea for Dekking's law. We did not find Theorem 19 itself, or a general statement that contains it. For Theorem 20 two short web searches found no earlier source. It was found by a second AI tool that worked in parallel, directed by the author.
- **New here, as far as we found:** the passage from an average of the κ_n to the decay of the imbalance and to the order of p(n), the exact form of the two-step loss and its certificate, and Propositions 10 and 11. We did not find a spectral or entropy criterion for the order of p(n).

## References

- [CE] *The complexity exponent of the Kolakoski sequence exists*, [results/structure/complexity-exponent](../../structure/complexity-exponent/NOTE.md), version 3. (In1), (2.1), Theorem 3.
- [CO] *Smooth words over {1,2}: when the count and the entropy have exactly the critical order*, [results/entropy/critical-order](../critical-order/NOTE.md). Theorem 2.
- [CS] *The contact set of the minimal tile-length problem*, [results/returns/contact-set](../../returns/contact-set/NOTE.md).
- [DB] *The frequency of 2s in the Kolakoski sequence lies in [0.499975, 0.500025]*, [results/density/density-bound](../../density/density-bound/NOTE.md), version 1.2. §1, Lemmas 1 and 2, Theorem A, status paragraph.
- [DL] *The size of windows under Dekking's law on smooth words*, [results/measures/dekking-law](../../measures/dekking-law/NOTE.md), version 1.2. §1, §2, Lemma 2.1, §4, Theorem 6.1.
- [DZ] The note [results/structure/dekking-zero-one](../../structure/dekking-zero-one/NOTE.md), version 6.4. §0.1, Lemma 0.1, Corollary 0.4(b), Theorem 23.
- [FL] *If Dekking's law is not ergodic, its balanced components have mass at most 27/67*, [results/structure/free-levels](../../structure/free-levels/NOTE.md), version 1.2. Theorem A(b), §6.6, §8, §10.
- [GS] *The Kolakoski run-length decoding group*, [results/structure/group-structure](../../structure/group-structure/NOTE.md). Remark 4.2, §5, in particular §5.0.
- [OA] *Smooth words over two letters: the growth exponent exists, and over two odd letters it is larger than conjectured*, [results/relatives/odd-alphabet-complexity](../../relatives/odd-alphabet-complexity/NOTE.md), version 2. Theorem 4.
- [SR] *Without balanced ergodic laws, short words keep returning*, [results/structure/short-returns](../../structure/short-returns/NOTE.md), version 1.2. §5: (5.1), Theorem 1(a), Corollary R(a).
- [At] G. Atkinson, *Recurrence of co-cycles and random walks*, J. London Math. Soc. (2) 13 (1976), 486–488. Not opened; the case that we use is proved in §8.3.
- [CG] J.-P. Conze, Y. Guivarc'h, *Ergodicity of group actions and spectral gap, applications to random walks and Markov shifts*, arXiv:1106.3248. Introduction and Theorem 3.6 read.
- [CH] J. Cassaigne, R. Henry, *The complexity of smooth words over binary alphabets*, preprint, arXiv:2603.10733v6. Theorem 1.31, Corollary 1.38, Conjecture 1.19, §3.
- [Co] T. Correia, *An upper factor-complexity exponent within 0.00000002 of log(3)/log(3/2) for smooth binary words*, preprint, not peer reviewed, 8 December 2026, doi:10.5281/zenodo.24974212.
- [De] F. M. Dekking, *What is the long range order in the Kolakoski sequence?*, in: The Mathematics of Long-Range Aperiodic Order, Kluwer, 1997, 115–125. The chapter was not opened. The equivalence is on p. 7 of the report with the same title, Report 95-100, Delft University of Technology, 1995; see also the paragraph on prior art of our note [results/structure/self-reader-barrier](../../structure/self-reader-barrier/NOTE.md).
- [DS] P. Diaconis, L. Saloff-Coste, *Comparison theorems for reversible Markov chains*, Ann. Appl. Probab. 3 (1993), 696–730.
- [K] H. Kesten, *Symmetric random walks on groups*, Trans. Amer. Math. Soc. 92 (1959), 336–354.
- [K2] H. Kesten, *Full Banach mean values on countable groups*, Math. Scand. 7 (1959), 146–156.
- [Tr] R. Treviño, *On the ergodicity of flat surfaces of finite area*, arXiv:1211.1313. Theorem 3 (which also gives a new proof of a criterion of Masur); Theorems 1–3, Lemma 2 and the first part of the proof of Theorem 3 read.
- [W] W. D. Weakley, *On the number of C^∞-words of each length*, J. Combin. Theory Ser. A 51 (1989), 55–62. Not opened.
