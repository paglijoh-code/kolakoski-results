# The frequency of 2s in the Kolakoski sequence lies in [0.49998, 0.50002]

Author: Johnny Paglino

**Abstract.** Let K = 1,2,2,1,1,2,1,2,2,1,… be the Kolakoski sequence, the unique sequence over {1,2} starting with 1
that equals its own sequence of run lengths. We prove, with the help of an exhaustive computer search, that the
frequency q(N) of the letter 2 among the first N letters satisfies
0.49998 ≤ liminf q(N) ≤ limsup q(N) ≤ 0.50002 (Theorem D, §6). The same holds for the letter 1. The best bound we know of in the
literature is 0.50007969 (Nilsson 2012/2014), so the half-width of the interval drops from about 8.0·10⁻⁵ to 2.0·10⁻⁵.
Theorem B gives the slightly weaker interval [0.499975, 0.500025] in a way that other notes use. Its argument has two parts: a "passage lemma" that turns a finite search over positive-cost prefixes of smooth words into
a uniform bound on all smooth words, and an exact transfer from this bound to K through a tower of 28 run-expansion levels. Theorem D uses 29 levels
and a search that also looks at six letters of the past.
Another search of the same kind gives a bound for every finite smooth word w, in particular for every factor of K, wherever it
stands: the numbers of 2s and 1s in w differ by at most 10⁻⁴·|w| + 2769. So in long smooth words the frequency of 2 lies in
[0.49995, 0.50005], up to an error O(1/|w|). This does not improve the bound for the prefixes of K.

**Status.** Computer-assisted.
**Theorem D (§6), new in version 3,** rests on a search over 2^29 states for each sign. It was run in full by a C++ program and again, by a different program, inside a formal proof in Lean that trusts the Lean compiler; the
counts agree. §6 says exactly what was checked.
**Theorems A and B.** The passage lemma, the transfer and the full 80 ppm computation were independently
refereed (blind), and the referee reproduced the 80 ppm totals exactly with a separately written program. The
50 ppm computation reported here (the constant in Theorem B) uses the same method and the same two programs; its totals
agree exactly between the two programs, but the line-by-line referee review was done at 80 ppm (which gives
0.49996 ≤ liminf ≤ limsup ≤ 0.50004), not at 50 ppm. A reduced version of the computation reruns in about 2 to 3.5 minutes
with `check.sh`; the full run takes about 2 hours per program and sign (see `README.md`).
**Theorem C (§5), new in version 2,** rests on a further exhaustive search over 2^26 roots. Programs A and B, separately implemented, have both completed it, with equal totals. The deduction in §5 (Lemma 3, the change of sign, the
additive constant) was read line by line by a blind AI referee. The referee read both programs, reran them on a small tower and on single blocks
and batches of the long search, compared these with a third program, and checked the coverage and the sums in the logs. The referee did not repeat the
long search. With an unspecified additive constant the deduction is contained in [PC, Lemma 1(c) and the proof of Theorem 1(b)].
Version 1.2 (2026-12-22): the end of the proof of Theorem B was corrected (v1.1) and the credit for the method added, after an
outside review; the theorems and the computation are unchanged.

**Disclosure.** This result was discovered with AI research tools, directed by the author. The proofs of Theorems A and B were checked by an independent blind AI referee, who also reran the computation at 80 ppm. For Theorems C and D see the status and §6.

---

## 1. Definitions

**The sequence.** K = K₁K₂K₃… is the sequence over {1,2} with K₁ = 1 such that the run lengths of K, read in order, are
K₁, K₂, K₃, …. So K = 1 22 11 2 1 22 1 22 11 …. Write P(n) = K₁+…+K_n; the first n runs of K cover exactly the first P(n)
letters. Write Δ(n) = #{i ≤ n : K_i = 2} − #{i ≤ n : K_i = 1}, so that the frequency of 2s is
q(N) = (N + Δ(N)) / (2N) = ½ + Δ(N)/(2N). P^t denotes the t-fold iterate of P.

**Smooth words.** For a finite word w over {1,2} let D(w) be its sequence of run lengths with a run of length 1 deleted at
each end of the word where one occurs (an end run of length 2 is kept). The word w is *finite smooth* if none of the words
w, D(w), D²(w), … contains three equal consecutive letters, equivalently, if every D^k(w) is a word over {1,2}. (D
shortens every nonempty word, so the sequence ends at the empty word.)

**Lemma 1 (factor closure).** Every factor of a finite smooth word is finite smooth. Every finite factor of K is finite smooth.

*Proof.* Let w be triple-free and u a factor of w. Each interior run of u is a complete run of w and is interior in w.
Each end run of u of length 2 is a complete run of w, since w has no triple. Hence every run that D(u) keeps is a run
of w that D(w) keeps, and these runs are consecutive, so D(u) is a factor of D(w). Since D strictly shortens nonempty
words, induction on length gives the first claim. For K: the interior runs of a factor w of K, and its end runs of length 2,
are runs of K, so D(w) is a block of consecutive run lengths of K, i.e. a factor of K, and it is shorter than w. Induction
on length shows that every factor of K is triple-free at every derivative level, i.e. finite smooth. ∎

**The expansion machine.** Fix d = 28 levels, numbered 1 (bottom) to d (top). A *state* s assigns to each level a letter in
{1,2}, the next letter that level will emit; there are 2^d states. Feeding an input letter a ∈ {1,2} to the top level
makes it emit a copies of its current letter and then flip that letter; the emitted letters are fed one by one to level
d−1, which treats them in the same way, and so on down to level 1. This defines, for each state s and input a, a next
state s·a, and the word emitted by each level. Rows 1,…,r with r = 15 are *counted*: for an input word, L is the total
number of letters emitted by levels 1,…,15 and D is the total of (#2 − #1) over those letters. With fixed integers
(ppm = 50) and a sign σ = ±1, the cost of an input word x from state s is

  c(x) = 10⁶·σ·D − 50·L,

computed as the sum of edge costs along the input word. A word x₁…x_m is *live* from s if it is finite smooth and every
nonempty prefix has strictly positive cost. The empty word is live. The *live tree* is the set of live words over all
2^28 starting states. Live words from different roots are counted separately.

## 2. The passage lemma

**Lemma 2 (passage).** Suppose that the live tree is finite, i.e. there is m such that no live word of length m exists
from any state. Let B ≥ 0 be the maximum cost of a live word (the empty word counts, so B ≥ 0). Then every finite smooth
input word, from every starting state, has total cost ≤ B.

*Proof.* Let w be finite smooth, starting at state s. While w is nonempty and has a nonempty prefix of cost ≤ 0, delete
such a prefix and restart from the state reached after it. The deleted prefixes have total cost ≤ 0. What remains is a
suffix of w, hence finite smooth by Lemma 1, and it is either empty or has all nonempty prefixes of strictly positive
cost, i.e. it is live from the state at which it starts. That state is one of the 2^28 states, all of which are roots of
the search. So the remainder has cost ≤ B, and therefore the cost of w is ≤ B. Live words have length < m by finiteness. ∎

Only strictly positive prefixes need to be kept; replacing "> 0" by "≥ 0" would only enlarge the search.

## 3. The computation

**Theorem A (computer-assisted).** For d = 28, r = 15, ppm = 50 and each sign σ = ±1, the live tree over all 2^28 roots is
finite. Its size and extreme values are:

| σ | live words (nonempty) | longest | max cost B |
|---|---:|---:|---:|
| +1 | 351,263,364,217 | 977 | 3,588,876,400 |
| −1 | 349,509,639,175 | 1008 | 3,391,681,950 |

In both cases the search ended by exhaustion (no live word reached the length cap of 2048), so m = 1009 works in Lemma 2.

The search was carried out by two independently written programs (`code/passage.cpp`, program A, and `code/search.cpp`,
program B). They use different state encodings, different constructions of the 2^28-state transition table, different
smoothness recognizers, and different traversal orders. Their live counts, longest lengths and maximal costs agree exactly for both signs. Both programs
range-check every packed table entry and abort on overflow.

*Smoothness recognizer.* An online test maintains, at each level k, the current run of D^k(prefix): a second equal letter
emits "2" to the next level at once, a third letter is rejected, and a closing singleton emits "1" to the next level only if
it is not the first run (the open trailing singleton is never emitted). This gives exactly D^{k+1}(prefix) at level k+1 for
every prefix, so the recognizer neither rejects a prefix of a smooth word nor accepts a non-smooth word. Program B uses a
different recognizer (it emits a run only when it closes and tests the open doubles in a scratch copy). On all words of
length ≤ 30, on the full prefix tree of smooth words up to length 160, and on 1,379,070 factors of K, the definition and the two
recognizers agree (the `recog` program, run in reduced form by `check.sh`).

## 4. Transfer to K

**Theorem B.** Assume Theorem A. Then for every σ = ±1, σΔ(N) ≤ 0.00005·N + O(log N). Hence
0.499975 ≤ liminf q(N) ≤ limsup q(N) ≤ 0.500025, and likewise for the frequency of 1.

*Proof.* Put f(n) = σΔ(n) − 0.00005·n. For an integer a ≥ 2, build the following computation on the 28-level machine.
The input word is the top word K(a, P(a)] = K_{a+1}…K_{P(a)}. Put the machine in the state in which level ℓ holds the
letter K_{P^{29−ℓ}(a)+1} (ℓ = 1,…,28). Then, because K is its own run-length sequence, level ℓ emits exactly the word
K(P^{29−ℓ}(a), P^{30−ℓ}(a)], the "row" of K between those cut points; this is a direct consequence of the definition of
the machine and of K = its own run lengths (it was checked numerically: for 199 of 199 starting points a, the machine
started from the state above reproduces, letter by letter, rows 14,…,28 and the state at every next column). The counted levels
1,…,15 are the rows 28,…,14, which tile the interval (P^14(a), P^29(a)] without gaps, so for the counted rows
L = P^29(a) − P^14(a) and D = Δ(P^29(a)) − Δ(P^14(a)). The input word is a factor of K, hence finite smooth by Lemma 1,
and the starting state is one of the 2^28 states. By Lemma 2 and Theorem A,

  10⁶·[σΔ]_{P^14(a)}^{P^29(a)} − 50·(P^29(a) − P^14(a)) ≤ B,

that is f(P^29(a)) ≤ f(P^14(a)) + B·10⁻⁶ (B the maximum of the two values in Theorem A, so B·10⁻⁶ < 3589). (T)

The bound (T) also holds for a = 1, trivially, since P(1) = 1. For N ≥ 3 take the largest a ≥ 1 with P^29(a) ≤ N. Since
P(n+1) − P(n) ≤ 2, we have 0 ≤ N − P^29(a) < 2^29, and f changes by at most 1 + 5·10⁻⁵ per letter, so
f(N) ≤ f(P^29(a)) + 2^30. Since K has no three equal consecutive letters, among any three consecutive letters of K there is
a 2, so P(n) ≥ n + ⌊n/3⌋ ≥ 2 + (4/3)(n−2) for n ≥ 1. Applying this 15 times, M = P^14(a) satisfies
M − 2 ≤ (3/4)^15 (N − 2), so M < N. Combining with (T) gives f(N) ≤ f(M) + C₀ with C₀ = 3589 + 2^30. Iterating until the
argument is ≤ 2 takes O(log N) steps, so there is a constant C > 0, the same for both signs, with f(N) ≤ C log N for all
N ≥ 3. (This is an upper bound only: the two functions f for σ = ±1 add up to −10⁻⁴·N, so they are not both O(log N).) Thus
σΔ(N) ≤ 0.00005·N + C log N for both signs, that is |Δ(N)| ≤ 0.00005·N + C log N, and q(N) = ½ + Δ(N)/(2N) gives the
claim. ∎

## 5. Every smooth word

**Theorem C (computer-assisted).** For every finite smooth word w,

  | #{2s in w} − #{1s in w} | ≤ 10⁻⁴·|w| + 2769.

So, if w is not empty, the share of the letter 2 in w differs from ½ by at most 0.00005 + 1385/|w|.

By Lemma 1 this holds for every factor of K, at any position. It is a worst-case statement on each single word; there is no average in it.

**The search.** Use the definitions of §1 with d = 26 levels, r = 1 counted row (the bottom row only), ppm = 100 and σ = +1. So the cost
of an input word is c = 10⁶·Δ(v) − 100·|v|, where v is the word that the lowest level writes and Δ(v) = #2 − #1. For all 2^26 starting states:

| program | parts | live words (nonempty) | longest | max cost B |
|---|---:|---:|---:|---:|
| A | 16 of 16 | 430,005,263,805 | 1399 | 1,600,784,100 |
| B | 32 of 32 | 430,005,263,805 | 1399 | 1,600,784,100 |

Every part ended by exhaustion, and no live word reached the cap 2048. The parts of A are ranges of consecutive states, and those of B are unions of 512 residue classes of states modulo 2^14. In both programs the parts contain every state exactly once; `check.sh` checks this, and the sums, on the
logs in `expected/full-run/`. The proof of Lemma 2 uses nothing about d, r and ppm. So Δ(v) ≤ 10⁻⁴·|v| + B·10⁻⁶ for the bottom row v over
every finite smooth input, from every state.

**One sign is enough.** Exchange the letter that level 1 will write next. The flip of a level depends only on the letters it reads. So no
other level changes, and the bottom row is replaced by its complement: Δ(v) changes its sign, and |v| stays. This pairs the states, and the
live words for σ = −1 from a state are those for σ = +1 from its partner. So the search for σ = −1 has the same totals, and

  |Δ(v)| ≤ 10⁻⁴·|v| + 1600.7841  for every bottom row v of 26 levels over a finite smooth input.  (C)

With several counted rows this argument fails, because the other rows keep their sign. This is why Theorem A needs two searches.

**Lemma 3 (every smooth word is a bottom row, up to its ends).** Let w be finite smooth and k ≥ 0. Then w = u v u′, where v is the bottom row of k
levels over D^k(w) from some state, and u and u′ are each a product of at most k words, at most one for each i = 0, …, k−1: the bottom
row of i levels fed with one single letter, from some state. (With 0 levels the bottom row is the input itself.)

*Proof.* Induction on k; k = 0 is clear. Let k ≥ 1, and let D(w) = u₁ v₁ u₁′ be the decomposition for D(w) and k−1. By the definition of D,
w = e·E·e′, where e and e′ are empty or one letter, and E consists of the consecutive runs of w whose lengths are the letters of D(w). So a
new lowest level that is fed with D(w), and will first write the first letter of E, writes E. The parts of E written while it reads u₁, v₁
and u₁′ are consecutive words. The part over v₁ is a bottom row of k levels over D^{k−1}(D(w)) = D^k(w). A part over a bottom row of i levels
fed with one letter is a bottom row of i+1 levels fed with one letter. The letters e and e′ are the words with i = 0. ∎

**The ends.** Let M_i be the largest |#2 − #1| in the bottom row of i levels fed with one letter, over both letters and all 2^i states. The
program `code/ends.cpp` computes them exactly:

| i | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| M_i | 1 | 2 | 2 | 2 | 2 | 3 | 3 | 3 | 4 | 4 | 6 | 8 | 8 | 9 | 10 | 14 | 16 | 19 | 24 | 32 | 36 | 47 | 57 | 73 | 89 | 110 |

Their sum is 584. These are the numbers F_i of [TT, §4], where they were computed before.

*Proof of Theorem C.* Take k = 26 in Lemma 3. The input D^26(w) is finite smooth, so (C) holds for v. The words u and u′ contribute at most 584 each. So

  |Δ(w)| ≤ |Δ(v)| + 2·584 ≤ 10⁻⁴·|v| + 1600.7841 + 1168 < 10⁻⁴·|w| + 2769. ∎

Without the numbers M_i one can use M_i ≤ 2^i. Then the constant is 2^27 + 1599 in place of 2769.

**What this adds.**

* *Before.* For every factor of K we had 1.5·10⁻⁴ in place of 10⁻⁴ [BD, Lemma 3], from Theorem A; the proof given there holds for every smooth word
  (written out in [WF, Lemma 2]). Cassaigne and Henry [CH, Proposition 5.1, preprint] state for long smooth words that the share of 2 differs from ½
  by at most 0.00008; they quote computations of Rao and Nilsson. Here the number is 0.00005, and the search is in this folder.
* *Not for the prefixes of K.* There Theorem B is better by a factor 2, and Theorem D by a factor 2.5. They count 15 and 29 rows of K at once, and these rows are consecutive pieces of K itself.
* *Not the end of the method.* Let β\* be the infimum of the numbers that can stand in place of 10⁻⁴, with any additive constant. The search with one counted row closes for every β > β\* and for no
  β < β\*, at every number of levels [PC, Theorem 1]. Theorem C says β\* ≤ 10⁻⁴. Whether β\* = 0 is open.

## 6. The sharper bound along K: 20 ppm

**Theorem D (computer-assisted).** 0.49998 ≤ liminf q(N) ≤ limsup q(N) ≤ 0.50002, and likewise for the letter 1.

This replaces the numbers of Theorem B. It does not replace Theorem A or Lemma 2, which hold for every smooth input from every state:
the argument here needs a starting cut, and it is about K only. Three things change. There are d = 29 levels, all of them are counted,
and the search looks at six letters of the past.

**Costs.** Fix σ = ±1 and Q = 25000. Read the letters of K from the first one on, with every level starting at the letter 1. After x letters,
the level at distance j from the input (j = 1,…,29) has written the first P^j(x) letters of K. Its next letter is 1 if P^{j−1}(x) is even and 2 if it is
odd. Let s_x be this state. The cost of a word read from a state is the sum of Qσ·(#2 − #1) − (length) over all 29 levels, so the cost
of the first x letters of K is

  A(x) = Σ_{j=1}^{29} F(P^j(x)),  F(n) = Qσ·Δ(n) − n.

One letter costs at most R = (Q+1)·2^30 in absolute value.

**The past.** Let the state s̄ come from s by exchanging the letter of every level. If reading w leads from s to s′, then reading w backwards
leads from s̄′ to s̄, and every level writes the reversal of what it wrote before. (One level writes runs whose lengths are the letters of w. The letter it holds at the end
is the opposite of the letter of its last run. So, started at the exchanged letter, it writes the same runs in reverse order. Then use induction on the levels.) So the cost of the last letters
before a state can be computed from that state.

**Statement (H).** There are no state s and words u, v with |u| = 6 and |v| = 4096 such that uv is finite smooth, every nonempty suffix of u has
cost ≤ 0 when u is read so that it ends at s, and every nonempty prefix of v, read from s, has cost > 0.

Call an integer a ≥ 6 *admissible* if A(a) ≤ A(a−j) for j = 1,…,6.

**Lemma 4 (passage with a past).** Assume (H), and let a₀ be admissible. Then A(y) − A(x) ≤ (2·4096 + a₀)·R for all 0 ≤ x ≤ y.

*Proof.* Let a be admissible. There is a b with a < b ≤ a + 4096 and A(b) ≤ A(a): otherwise u = K_{a−5}…K_a, v = K_{a+1}…K_{a+4096} and s = s_a contradict (H), since
uv is a factor of K and hence finite smooth (Lemma 1). Let b be the least one. Then b is admissible. Indeed, let b − 6 ≤ i < b. If i > a, then A(i) > A(a) ≥ A(b). If i = a, then
A(i) = A(a) ≥ A(b). If i < a, then i ≥ a − 6, so A(i) ≥ A(a) ≥ A(b). Repeating this gives stops a₀ < a₁ < … with gaps at most 4096 and A(a₀) ≥ A(a₁) ≥ …. If no stop lies in [x, y],
then y − x ≤ max(a₀, 4096). Otherwise go from x to the first stop in [x, y], from there to the last one, and then to y. The middle part costs at most 0, the first
at most max(a₀, 4096)·R and the third at most 4096·R. ∎

**Proposition 5 (computer-assisted).** (H) holds for σ = 1 and for σ = −1. The number 6 is admissible for σ = 1, and 8 is admissible for σ = −1.

*Proof of Theorem D.* Use Lemma 4 with x = a and y = P(a). The sum telescopes: A(P(a)) − A(a) = F(P^30(a)) − F(P(a)). For N ≥ 3 let a ≥ 1 be the largest number with P^30(a) ≤ N. Then N − P^30(a) < 2^30, and
F changes by at most Q + 1 per letter. So F(N) ≤ F(P(a)) + C₀ with a constant C₀. As in §4, P(a) − 2 ≤ (3/4)^29·(N − 2). Iterating until the argument is at most 2
takes O(log N) steps, so F(N) ≤ C·(1 + log N). This is σΔ(N) ≤ N/25000 + O(log N) for both signs, and q(N) = ½ + Δ(N)/(2N) gives the claim. ∎

**The computation.** For each of the 2^29 states the program lists the words v of 5 letters with positive costs, then the possible pasts u, and then extends v until the
cost is ≤ 0 or the word stops being smooth. (H) holds if no v reaches 4096 letters.

| σ | states | live (words v longer than 5, for each state and past) | longest v | reached 4096 |
|---|---:|---:|---:|---:|
| +1 | 536,870,912 | 376,428,032,025 | 1023 | 0 |
| −1 | 536,870,912 | 373,370,289,558 | 999 | 0 |

**Who computed what.**

* *C++.* `ppm20/lab/guard.cpp` did the full search once for each sign; the logs are in `ppm20/evidence`. A second program, `crosscheck.cpp`, shares the table with it. It recomputed all 2^30 table entries for
  each sign from literal expansions, and then repeated one of the 128 parts of the search for each sign with another smoothness test. All numbers agreed.
* *Lean.* The folder [lean](../../../lean/README.md) has a formal proof of Theorem D: `share_20ppm` and `limits_20ppm` in [PpmFinal](../../../lean/PpmFinal.lean). It does the full search again for all states and both signs, with another program, whose
  correctness is proved in Lean. Its counts of live words agree exactly with the table, after the words with at most 5 letters are taken out. The
  computations use `native_decide`, so the proof trusts the Lean compiler as well as Lean's kernel. The two columns "live" and "longest" are not part of the formal proof.
* *Referees.* Two AI referees read the proof and the C++ programs and found no error in the bound. Neither repeated the full search.

## 7. Remarks and comparison with the literature

* **Previous bounds.** Chvátal (1993) gave the upper bound 0.50084 for the frequency of 2s. Nilsson (*Letter frequencies in the Kolakoski sequence*, Acta Phys. Polon. A 126 (2014), 549–552; see also his
  *A space efficient algorithm for the calculation of the digit distribution in the Kolakoski sequence*, J. Integer Seq. 15
  (2012), Art. 12.6.7, arXiv:1110.4228) improved this to sup_{n≥N} |o_n/n − ½| ≤ 455920839/911696379 − ½ < 0.00008, i.e.
  frequencies of 2s within [0.49992, 0.50008], and the same figure appears on M. Rao's web page (arthy.org/kola/kola.php).
  The interval of Theorem D, ±2·10⁻⁵, is narrower by a factor of about 4.0. It is **not** a proof that the frequency exists
  (Keane's conjecture, density ½, remains open).
* **Not the limit of the method of Theorem A.** The refereed negative controls show that the search still terminates at 79 ppm
  (about ±39.5·10⁻⁶ in frequency) and for sampled roots down to 40 ppm; the first failure (length cap 1536 reached)
  was observed at 30 ppm on a sample of 2^16 roots. The 50 ppm run here is a full-root run, which succeeded. The constant
  B enters only as an additive term, so any terminating run certifies its ppm.
* **Method.** Bounding the density by the most unbalanced walks through a finite graph of run-length states is Chvátal's
  method, carried further by Nilsson (graphs G_d up to d = 34). Rao used iterated transducers; Nilsson describes the correspondence with the graphs G_d and reports the same fraction. Here several consecutive rows are counted together, and the
  bound comes from an exhaustive search over positive-cost prefixes from every state instead of a maximal cycle ratio. The finite smooth-word recognizer and the dictionary of forbidden words used for Fédou–Fici's characterisation
  (J.-M. Fédou, G. Fici, *Automata and differentiable words*, Theoret. Comput. Sci. 443 (2012), 46–62, arXiv:1102.0913,
  Lemmas 4.3–4.4) were used for an additional cross-check at 80 ppm in the refereed material (not needed for the proof here).
* The past in §6 is used only along K, from one starting cut. A variant of Lemma 2 with a past for all smooth words is not used here.

## References

* [BD] *Block discrepancy of the Kolakoski sequence*, [../block-discrepancy](../block-discrepancy/NOTE.md).
* [CH] J. Cassaigne, R. Henry, *The complexity of smooth words over binary alphabets*, arXiv:2603.10733 (preprint).
* [PC] *The passage test for smooth words is complete*, [../passage-complete](../passage-complete/NOTE.md).
* [TT] *Tile theorem*, [../tile-theorem](../tile-theorem/NOTE.md).
* [WF] *Explicit bounds for the frequency of every word of length up to 38*, [../word-frequencies](../word-frequencies/NOTE.md).
* V. Chvátal, *Notes on the Kolakoski sequence*, DIMACS Technical Report 93-84 (1993).
* J. Nilsson, *Letter frequencies in the Kolakoski sequence*, Acta Phys. Polon. A 126 (2014), 549–552.
* J. Nilsson, *A space efficient algorithm for the calculation of the digit distribution in the Kolakoski sequence*, J. Integer
  Seq. 15 (2012), Art. 12.6.7; arXiv:1110.4228.
* J.-M. Fédou and G. Fici, *Automata and differentiable words*, Theoret. Comput. Sci. 443 (2012), 46–62; arXiv:1102.0913.
* M. Rao, *Trucs et bidules sur la séquence de Kolakoski*, web page, https://www.arthy.org/kola/kola.php.
