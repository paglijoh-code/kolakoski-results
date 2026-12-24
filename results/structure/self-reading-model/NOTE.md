# A word that reads itself outside a sparse set and has no early parity conflicts

**Author:** Johnny Paglino

*Version 1 (24 December 2026).*

**Abstract.** The Kolakoski sequence K = 1221121221… equals its own run-length sequence. It is not known whether for every n some word of n letters begins in K at places of both parities (a *conflict*), nor how early. We construct another word W over {1, 2} that obeys the reading rule of K outside a sparse set: below N the rule fails at O(N(log log N/log N)^d) places, for any d ≥ 2 fixed in advance. W has no 111 and no 222, it is not morphic, and every smooth word occurs in it at both parities. Yet its first conflict of length n comes only after exp(n^c) letters. The construction leaves many free bits. For a suitable choice, the parity histories of the places are equidistributed at each fixed depth, all finite words have the frequencies of Dekking's law, and for every B and all large n the first n^B windows of n letters are different. So these facts, with these rates, do not by themselves give a conflict of length n within a power of n letters. **This is a model, not a statement on K.** The letter 2 has density 1/2 in W, so the model refutes no criterion for density 1/2.

**Status.** All proofs are by hand; no computation is used. They follow unpublished write-ups made with AI research tools.
- *Sources.* The construction, Theorem 1, Theorem 2(i)–(iii) and Section 6 are due to a second AI tool. An AI reader rebuilt these steps, found no gap, wrote out Lemmas 1 to 3 with their constants, added the finite list in 4.3, and asked for one repair, on the meaning of "morphic" (4.5). Theorem 2(iv) is due to this reader.
- *Reading of this text.* An independent blind AI referee read the whole text line by line and rebuilt every proof in it by hand, with most care Section 5 with part (iv) and the common choice of bits, Lemma 1, the capture of cuts and the order of the choices. The referee compared the statements quoted from our notes with their sources, but did not open [BJM], [CLR] and [P]. No gap was found. The block lengths m_r were not integers for every d, and one equation held only mod 2; both are corrected. The conclusion in Section 7 is now stated more narrowly. These repairs, some cuts (among them in the proof in Section 6) and the reference to [PL] in 4.5 were not read again.

**Disclosure.** These results were discovered with AI research tools, directed by the author.

---

## 1. Definitions and results

Let W = W₁W₂… be a word over {1, 2}. The *cut* p ≥ 0 is the place after the first p letters, W(p, q] = W_{p+1}…W_q, and P(p) = W₁ + … + W_p. The *column* of p is its parity history c(p) = (P^i(p) mod 2)_{i≥0}. So c(P(p)) is c(p) without its first digit. The cut p is *good* if

W(P(p), P(p+1)] consists of W_{p+1} letters 1 + (p mod 2),  (1)

and *bad* otherwise. K is the word whose cuts are all good. The cut p is *good to depth k* if all cuts in [P^i(p), P^i(p+1)), 0 ≤ i < k, are good. Then W(P^k(p), P^k(p+1)] is the exact k-fold expansion of the letter W_{p+1}, with the first letters given by c(p), and the first k+1 digits of c(p+1) follow from those of c(p) and W_{p+1} as in K.

A *conflict of length n* is a word of n letters that begins at two cuts of different parity; L(n) is the least N such that W₁…W_N contains one. We say that a word has *early conflicts* if there is a B with L(n) ≤ n^B for infinitely many n. A *smooth* word is a factor of a two-sided word over {1, 2} all of whose iterated run-length words are over {1, 2}. *Morphic* means: a letter-to-letter image of σ^ω(a), σ a substitution. The *bias* of a word is (#2 − #1)/length. Logarithms are natural, except log₂. Put η_N = (log log N/log N)^d.

> **Theorem 1.** For each d ≥ 2 there are a word W over {1, 2} without 111 and 222, and constants c, C > 0, such that for large N, n, h:
> - (a) *Reading.* Below N there are at most C·Nη_N bad cuts. For each k, all but O_k(Nη_N) cuts below N are good to depth k.
> - (b) *Columns.* Each finite string of digits begins the columns of arbitrarily large cuts. But c(p) is constant from digit C(1 + log log(p+3)) on, so the cuts below N have at most (log N)^C columns.
> - (c) *Conflicts.* Each smooth word occurs arbitrarily far out at both parities, and exp(n^c) ≤ L(n) ≤ exp(n^C).
> - (d) *Balance.* The prefix of length N has bias O(η_N). So 2 has density 1/2. If W(p, q] is 2, 11, 12 or 21 and p ≤ 2^{C′h}, then W(P^h(p), P^h(q)] has bias O((log h/h)^d), with a constant depending on C′.
> - (e) W is not morphic.

By (b), two different columns of cuts below 2^H differ in one of the first O(log H) digits. So for δ > 0 and large H no two of them agree in exactly t digits with δH ≤ t ≤ H. For K, one such early pair at each scale is hypothesis (b) of [EF, Theorem 4].

> **Theorem 2.** The free bits of the construction can be chosen so that, moreover:
> - (i) for large N and all k ≥ 1, if p is uniform in {0, …, N−1}, the joint law of W_{p+1} and the first k digits of c(p) has ℓ¹-distance O(2^kη_N) from the uniform law;
> - (ii) for each infinite string s the set {p : c(p) = s} has density 0;
> - (iii) each finite word has a frequency in W, its mass under Dekking's law on the smooth sequences [DL];
> - (iv) for each B > 1 and large n, the words of n letters at the cuts 0, …, ⌊n^B⌋−1 are all different.

The frequencies in (iii) are those along the prefixes of W. Nothing is said on other intervals, or on Dekking's law itself.

## 2. The repair of one block

E(V) is the expansion of V = V₁V₂… into runs of lengths V₁, V₂, …, with alternating letters, beginning with 1. Put A(V) = Σ_{i≥1}(−1)^iV_i. Then #2 − #1 of E(V) is A(V). A *stretch* is a maximal factor in which neighbours differ.

**Gadget.** For letters a, b let ā = 3−a, and let w be 11211 or 12121 (a = b = 1), 11212 or 12122 (a = 1, b = 2), or the complement of one of these. For each (a, b) the two sums have different parity. The nine letters āā·w·b̄b̄ fit between a and b without a triple. The stretch through w has at most 7 letters. One that enters from outside ends at the first letter of a double.

> **Lemma 1.** Let R have l ≥ 128 letters, l even, no triple and no five successive alternating letters. Let β ∈ {0, 1}. By changing at most 41 letters one gets a word U of length l with:
> - (i) no triple, even sum, beginning (12)^6 11, end 22;
> - (ii) U₁₃ + … + U₂₁ ≡ β (mod 2), and U₂₂…U_{l−11} does not depend on β;
> - (iii) |A(E(U))| ≤ 254.

*Proof.* Let f(s) = A(E(R₁…R_s)) and S = f(l).

*The pivot.* E(R₁…R_{s+1}) has one more run than E(R₁…R_s). Its letters are equal and their signs alternate: two letters contribute 0, one letter at most 2 in size. So f goes from 0 to S in steps of size at most 2, and |f(s₀) − S/2| ≤ 1 for some s₀. Move s₀ to the nearest s in [22, l−21]. These are at most 22 steps, so |f(s) − S/2| ≤ 45. Replace the letters s+1, …, s+9, which lie in [23, l−12], by the gadget whose sum has the *other* parity.

*The sign.* The letter of a run of E(·) depends only on the parity of its number. Nine letters replace nine letters. So the runs with numbers above s+9 keep number, letter and length: they form the same word Z as before. But the number of letters before Z has changed its parity. In A, a word Z that starts after q letters contributes (−1)^qA(Z). So this contribution changes its sign. Let g, g′ be the contributions of the nine runs before and after; both are at most 18 in size. Z contributed S − f(s) − g. So the new sum is

f(s) + g′ − (S − f(s) − g) = 2f(s) − S + g + g′, at most 90 + 36 = 126 in size.

*The ends.* Replace the first 21 letters by (12)^6 and the gadget of parity β. The first 21 runs contribute at most 42 before and after; the contribution of the rest is kept or negated. So the size is at most 126 + 84 = 210. Last, replace the final eleven letters by a gadget and 22, with the parity that makes the whole sum even. This changes eleven runs at the end: at most 210 + 44 = 254.

The three patches do not touch each other or each other's neighbours, and the pivot was chosen before β. ∎

**Marks.** Call such a U a *repaired block*. If 22 stands before it, 2(12)^6 1 = (21)^7 is a stretch of 14 letters. All other stretches in a sequence of repaired blocks have at most 7 letters: they meet a gadget, or are factors of R with at most one more letter at each end. So **(21)^7 occurs exactly at the beginnings of repaired blocks**, from one letter before the block.

## 3. The construction

**Start.** W₁…W₃₈₄ = (12121122)^{48}. The first A₀ = 256 letters have sum A₁ = 384. *Level 0* is W(A₀, A₁], one block of 128 letters. All stretches here have at most 6 letters.

**From level to level.** Level j is W(A_j, A_{j+1}], a sequence of blocks of even length and even sum that begin with 12 and end with 22. The ends of blocks, called *boundaries*, are even. The images of the blocks under P fill (A_{j+1}, A_{j+2}], A_{j+2} = P(A_{j+1}), with even ends. Write there the raw words E(block), subdivide some of these intervals at even cuts (see below), and repair each interval by Lemma 1, with a bit β of our choice. The raw word has no triple, and no five alternating letters, since these would contain three successive runs of one letter, a 111 one level higher. Repairs keep lengths, so P maps boundaries to boundaries.

**Growth.** An interval of l letters contains at least ⌊l/3⌋ letters 2. So P maps it to one of l′ ≥ l + ⌊l/3⌋ letters, and

l′ − 2 ≥ (4/3)(l − 2), l ≤ l′ ≤ 2l.  (2)

In particular A_j lies between c(4/3)^j and C·2^j.

**Captured cuts.** The letter behind a boundary b is 1. So P(b) is a boundary and P(b+1) = P(b)+1. We call b and b+1 *captured*. Their images stay captured, and their columns are constant.

**Stages.** For r ≥ 1 put m_r = 128 + 2⌈r^d⌉ and h_r = 2 + ⌈log(4m_r)/log(4/3)⌉. Stage r has three rounds of h_r steps. In round ρ = 0, 1, 2 the *targets* are the images of those cuts of the first level of the *stage* that are ≡ ρ (mod 3) and are not yet captured. Only the last step of a round subdivides: in the image of each block insert the boundary 2⌊x/2⌋ for each target x in it, and divide the parts further into even lengths in [m_r, 2m_r].

> **Lemma 2 (simultaneous capture).** This is possible, and it captures all targets of the round. So at the end of stage r all cuts of its first level are captured.

*Proof.* Let x be a target at the beginning of the round, in the block (b, b′]. Then x − b ≥ 2 and b′ − x ≥ 1. Until the last step the images of the block are blocks, so they begin with 12 and end with 22.
- *Left.* If x − b = 2, the letters between are 12, and the next distance is 3.
- *Right.* A distance 1 (letter 2) becomes 2; a distance 2 (letters 22) becomes 4.
- *Two targets* have distance at least 3 from the beginning of the stage on. *Whole blocks* have at least 128 letters.

So after two steps all distances between neighbours in the list (left end, targets of the block, right end) are at least 3. By (2) each distance minus 2 then grows at least by the factor 4/3 per step, for all of them at once, since no boundary is inserted meanwhile. After h_r steps they are at least 4m_r + 2. The positions of the images depend only on the levels before, so they are known before the last repair. The inserted boundaries are x or x−1; their distances from each other and from the ends are at least 4m_r + 1. So the parts are even and longer than m_r. Take off pieces of the even length m_r while more than 2m_r remains. Lemma 1 applies to the pieces, and x is captured. The next round starts from the same facts: distance 3 between its targets, and distances 2 and 1 from the present boundaries. ∎

**Time and sizes.** Blocks never shrink. In stage r they have at least m_{r−1} letters (m₀ = 128) and at most 2m_r·2^{h_r}, bounded by a power of r. Stage r begins at a level of order r log r, and log x is of the order of the level of x. So for large x the block lengths near x lie between

c(log x/log log x)^d and (log x)^C.  (3)

A cut of level j is captured at the latest at the end of the next stage, after

at most 3h_r + 3h_{r+1} = O(log(j+2)) steps.  (4)

P fixes 0 and 1. For 2 ≤ p < 256 we have p < P(p) < 384, so p enters level 0 after a bounded time.

**The free bits.** Let the cut x have the offset o ∈ [21, l−11] in a block of length l that begins at b. By Lemma 1, P(x) − P(b) is congruent mod 2 to β plus a number that does not depend on β, and P(b) is even. So **β decides the parity of P(x)**, digit 1 of c(x). From the end of stage r on, h_{r+1} − 1 levels follow without subdivision. For large r some bits are *scheduled*.
- *Schedule A.* Let m = m_r and t = ⌊(log₂m)/2⌋ < h_{r+1} − 1. For each string y₀…y_t of digits take one block of the last level of stage r. Its bit and those of its next t−1 images are chosen in 4.3.
- *Schedule B.* At the end of the second round of stage r take groups of k = ⌊√r⌋ successive blocks. There are at least exp(cr log r) groups, but at most (2m_r)^k = exp(O(√r log r)) vectors of k lengths. So 2^k groups have the same vector. Their bits write all 2^k strings of length k.

In each level of stages r and r+1 at most exp(O(√r)) blocks are scheduled. All other bits are free, say 0 for Theorem 1.

## 4. Proof of Theorem 1

**4.1 Reading (a).** If p ≥ 256 is bad, the interval in (1) contains a changed letter. These intervals are disjoint, and each block has at most 41 changed letters. So (3), used above √N, gives the upper bound. For depth k, the intervals [P^i(p), P^i(p+1)) are disjoint for fixed i and lie below 2^iN. ∎

**4.2 Constant tails; lower bound in (c).** The tails are (4). They give at most 2·2^{O(log log N)} columns below N. All marks begin with a letter of even number, the last one before a block. For n ≥ (log N)^{C}, C large, each word of n letters in W₁…W_N contains a mark. So none occurs at both parities. ∎

**4.3 Schedule A: finite strings; (c).** Let U be the block for y₀…y_t. By Lemma 1 its middle half does not depend on its bit.

*Many places.* Among 20 successive letters of the middle half there is a letter 2 behind a cut of each parity. Otherwise the letters at places of one parity are all 1, and those between them are 2: an alternating factor of 19 letters, but no stretch has more than 14. So at least cm cuts x ≡ y₀ in the middle half have W_{x+1} = 2.

*A safe one.* There are 2^t choices of the bits of U and its next t−1 images. For each choice and each i ≤ t the i-step images of the letters of U are disjoint, and at most 41 letters of the i-step image of U are changed. So at most 41·t·2^t = O(√m log m) letters have, for some choice, a changed letter in one of their first t images. For large m there remains a cut x ≡ y₀ with W_{x+1} = 2 whose first t images are exact expansions for *every* choice. The images of x stay at least m/4 ≥ 32 away from the ends of the images of U. So the bits can be set one after the other so that c(x) begins with y₀…y_t. This is the first part of (b).

*Tiles.* Behind P^t(x) we now see the exact t-fold expansion of 2 with the first letters 1+y₀, …, 1+y_{t−1}, a *t-tile*, and y_t is the parity of P^t(x). So every t-tile stands at both parities in one level. By (2) it has at least 2 + (4/3)^{t−3} letters, t ≥ 3.

*Every smooth word v lies in a t-tile for all large t.* Let v be a factor of a two-sided word z as in the definition of smooth words. Go up s steps, with s-tiles longer than v. The letters whose s-step images lie completely in v are then 1s, at most two. So v lies in the s-step image of a smooth word u of at most four letters. All these u lie in tiles: 1122 and 2211 are tiles; one step gives 121122, 212211, 112212, 221121; from the factor 2112 of the first one gets 112122 and 221211. These contain 1121, 1122, 1211, 1212, 1221 and their complements, which are all smooth words of four letters. Apply to such a tile s steps, with the first letters that expand u as in z. So v lies in a tile. An s-tile is also the beginning of a t-tile, t ≥ s: let the first t−s steps begin with 2.

*Upper bound for L(n).* Take the least r with (4/3)^{t−3} ≥ n. Since t is of order log r, r ≤ n^C. The conflict lies in a level of index O(r log r). ∎

**4.4 Balance (d).** Let V be the image of a repaired block U, and Z the image of V, with b(V) ≤ b(Z) blocks. All left ends are even. So V and Z arise from E(U) and E(V) by at most 41 changes per block, and

|#2 − #1 of Z| ≤ |A(V)| + 82b(Z) ≤ |A(E(U))| + 41b(V) + 82b(Z) ≤ 377·b(Z).  (5)

These words Z partition W behind A₃. Behind √N their blocks have at least c/η_N letters, by (3). So (5) gives the bound for the prefix of length N, up to O(√N) letters at its ends.

> **Lemma 3 (separation).** Let W(p, q] be 2, 11, 12 or 21, p ≤ 2^{C′h}. For large h, uniformly in p, P^h(q) − P^h(p) ≥ (4/3)^{h/2}.

*Proof.* P(q) − P(p) ≥ 2 is the sum of W(p, q], and distances never decrease. By (4) both cuts are captured, or are 0 or 1, after τ = O(log h) steps, τ ≥ 1. Then P^τ(p) ∈ {b, b+1} and P^τ(q) ∈ {b′, b′+1}, with boundaries b, b′, or b = 0 for the fixed cuts 0, 1. If b = b′, the distance would be at most 1. So b′ − b ≥ 128, and the distance is at least 127. By (2) it is at least 2 + 125(4/3)^{h−τ} after h steps. ∎

Also P^h(q) ≤ 2^h(2^{C′h} + 2). In W(P^h(p), P^h(q)] omit the letters with numbers below (4/3)^{h/4} and the incomplete words Z at the ends. By Lemma 3 and (3) their share is exponentially small in h. The rest consists of words Z whose blocks have at least c(h/log h)^d letters. Use (5). ∎

**4.5 Not morphic (e).** The groups of Schedule B are 2^k words of one length n ≤ 2k·m_r, and they differ, since the letters 13 to 21 of its blocks give back each string. So W has at least exp(n^{c}) factors of length n, for infinitely many n. But σ^ω(a), σ non-erasing, has O(n²) factors of length n by Pansiot [P], and letter-to-letter maps do not increase this number. If σ may erase letters, the word also has such a form with a non-erasing σ, by Cobham; see [CLR]. We did not open [P] and [CLR] and use them as quoted in [PL, Section 0 and Appendix A]. ∎

## 5. Proof of Theorem 2

We choose the free bits of one level after the other. Let j be large and let level j be known up to its bits; it has L_j = A_{j+1} − A_j letters. We ask for two finite lists of tests. To see that some choice passes them, let the free bits of this level be independent fair coins. Call a cut y of level j *open* if it has an offset in [21, l−12] in an unscheduled block of length l. By (3) all but O(L_j(log j/j)^d) cuts of the level are open. For open y, W_{y+1} is known, and (−1)^{P(y)} is the sign of the coin of its block times a known sign.

*Test 1.* Let 0 ≤ i ≤ 2d log₂(j+2) + 1, let a be a letter and u a string of i+1 digits. Let p run through the cuts of level j−i with W_{p+1} = a, with c(p) beginning with u, and with P^i(p) open. All this is known before the coins. *Every partial sum of (−1)^{P^{i+1}(p)} over these p in their order is at most 2L_j^{3/4} in size.* P^i is strictly increasing. So the sum over one block is a random sign times a known number, at most the length of the block, and the squares of these numbers add up to at most L_j·j^C. By Kolmogorov's inequality some partial sum over whole blocks exceeds L_j^{3/4} with probability at most j^CL_j^{−1/2}. An incomplete block adds at most j^C. The number of tests is at most a power of j.

*Test 2.* Let n_j = ⌈exp(j^{2/3})⌉. *For each interval I of n_j letters in level j and each e ≥ 1, the word on I differs from the word on I − e.* By (3), I contains at least 2j² complete unscheduled blocks D together with the letter before them, since the scheduled blocks have only exp(O(√j)) letters. If the words agree, the mark at D has a copy e letters earlier. So a repaired block D′ begins there, before D, and the sums of the letters 13 to 21 of D and of D′ have the same parity. The places of all boundaries are known before the coins. The parity for D is its coin. The parity for D′ is known before the coin of D is tossed, if we toss from left to right: D′ is scheduled, or lies in an earlier level, or lies to the left of D. So the probability of agreement is at most 2^{−2j²}. There are at most C·4^j pairs (I, e).

Both lists use the same coins, and for large j the probabilities of failure add up to less than 1. So some choice passes all tests. Fix it and go on. Theorem 1 holds for each choice of the free bits.

**(i)** Let E_i(N) = Σ_{a,u}|Σ(−1)^{P^{i+1}(p)}|, the inner sum over p < N with W_{p+1} = a and c(p) beginning with the i+1 digits u. For i ≤ d log₂ log N,

E_i(N) = O(2^iNη_N).  (6)

Indeed, cuts below √N are trivial. The others lie in levels l of order log N, and Test 1 at level l+i, with the cuts that are not open, gives O(L_{l+i}(log l/l)^d) for each part of level l. Finally ΣL_{l+i} ≤ 2^iΣL_l ≤ 2^{i+1}N.

*First digit.* Consider Σ(−1)^p over p < N with W_{p+1} = a. Group the cuts as p = P(u)+s, 0 ≤ s < W_{u+1}. If u is good, a run of two contributes 0. So up to O(1 + Nη_N) the sum is Σ(−1)^{P(u)} over u < M with W_{u+1} = 1 and 1 + (u mod 2) = a, where N/2 − 1 ≤ M ≤ N. This is at most E₀(M). With the bias of prefixes, the joint law of W_{p+1} and the first digit is fair up to O(η_N).

*Further digits.* Replacing digit number i+2 by a fair coin changes the joint law of the letter and i+2 digits by E_i(N)/N in ℓ¹. Sum (6) over i ≤ k−2. For larger k the bound is trivial. ∎

**(ii)** By (i) the set has upper density at most 2^{−k} for each k. ∎

**(iii)** Fix a word w of n letters, and h ≥ 1. Let M be greatest with P^h(M) ≤ N. Then W₁…W_N consists of the h-step images of its first M letters and at most 2^h more letters, and M ≥ N/2^h − 1. By (a), all but o(M) of these images are exact expansions T of a letter, with the first letters given by h digits. By (i) letter and digits are uniform in the limit. Let T be random with this uniform law. Its mean length is (3/2)^h, since in each step both letters are equally frequent in the mean. So N = M((3/2)^h + o(1)). Let f_h be the mean number of occurrences of w inside T. At most nM occurrences meet two images. So the share of the cuts p < N with W(p, p+n] = w is (2/3)^hf_h up to 2n(2/3)^h + o(1). Under Dekking's law, letter, first letters and offset of the site in its h-tile are uniform on the 2·3^h possible triples [DL, Lemma 2.1]. So w has the mass (2/3)^hf_h there too, up to n(2/3)^h. Let N → ∞, then h → ∞. ∎

**(iv)** Let N = ⌊n^B⌋ and 0 ≤ x < y < N. The letters y + n/2 < z ≤ y + n lie in at most four levels, by (2). So one level j contains an interval of at least n/8 − 1 of them. Here j is large, and j = O(log n), so n_j < n/8 − 1 for large n. By Test 2 with e = y − x, the words of n letters at x and y are different. ∎

## 6. If the errors save a power of N

Let V be an infinite word over {1, 2} without triples, with O(N^{1−δ}) bad cuts below N for infinitely many N and a fixed δ in (0, 1). *Suppose* (this is open) that each smooth word of at least Cn^q letters contains a conflict of length n, with constants C, q. Then V has conflicts of length n within n^B letters, for some B and infinitely many n. *Proof.* With h = ⌊(δ/2)log₂N⌋, about a third at least of the first ⌊N/2^h⌋ letters are 2, but only O(hN^{1−δ}) of them meet a bad cut in h steps. So V₁…V_N contains an h-tile; it is smooth and has at least cN^{δ/5} letters. ∎

For K, which has no bad cuts, the assumption gives early conflicts too.

## 7. What a proof of early conflicts in K cannot use alone

All statements of Theorems 1 and 2 hold together in W, and W has no early conflicts. So a proof that K has early conflicts cannot use only these facts, with the rates given there, even if all of them were known for K. It must use something that fails in W, for instance that K reads itself exactly at *every* cut, as the proof of [EF, Theorem 9] does. Facts of the same kind with better rates are not covered; see Section 6.

Nothing is proved about K. As W has density 1/2, no criterion for density 1/2 is refuted, and no hypothesis of one is shown to be compatible with another density.

## 8. Earlier work

- *Our notes.* The [barrier theorem](../barrier-theorem/NOTE.md) treats words that agree with their literal run-length word outside a set of density zero, and only the letter balance. Condition (1) is another one: it reads at the places given by P. The [self-reader barrier](../self-reader-barrier/NOTE.md) has a third letter and reads exactly.
- *Elsewhere.* Boisson, Jamet and Marcovici [BJM] study self-reading words whose letters are chosen at random; there the lengths are read exactly. In a short web search (five queries, 24 December 2026; excerpts only, no database) we did not find a word over {1, 2} that reads itself outside a sparse set and has no early conflicts.

## References

- [BJM] C. Boisson, D. Jamet, I. Marcovici, *On a probabilistic extension of the Oldenburger–Kolakoski sequence*, RAIRO Theor. Inform. Appl. (2024); arXiv:2301.01116. Not opened; search excerpts only.
- [CLR] É. Charlier, J. Leroy, M. Rigo, *Asymptotic properties of free monoid morphisms*, Linear Algebra Appl. 500 (2016), 119–148; arXiv:1507.00206. Not opened.
- [DL] J. Paglino, *The size of windows under Dekking's law on smooth words*, this repository, [measures/dekking-law](../../measures/dekking-law/NOTE.md).
- [EF] J. Paglino, *Early splits of columns in the Kolakoski sequence and density 1/2*, this repository, [structure/early-forks](../early-forks/NOTE.md).
- [P] J.-J. Pansiot, *Complexité des facteurs des mots infinis engendrés par morphismes itérés*, ICALP 1984, Lecture Notes in Computer Science 172, Springer, 380–389. Not opened.
- [PL] J. Paglino, *Parity lock is equivalent to morphicity for the Kolakoski word*, this repository, [structure/parity-lock-morphicity](../parity-lock-morphicity/NOTE.md).
