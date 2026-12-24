# A long unbalanced stretch of the Kolakoski sequence has no long unbalanced ancestor for three levels

**Author:** Johnny Paglino

*Version 1 (24 December 2026).*

**Abstract.** The Kolakoski sequence K = 1,2,2,1,1,2,1,2,2,1,… equals the sequence of its own run lengths. Start at any point of K and read until the 1s and the 2s are equal in number. Sometimes this takes very long. Each point also has an *ancestor*: the point one level up, in the sequence of run lengths, from which it comes. We prove that a long wait at a point rules out a long wait at its ancestors one, two and three levels up. More exactly, either the wait at the point is at most 4, 10 or 82 letters, or the balanced block at the first, second or third ancestor expands to a stretch that ends at most 4, 10 or 82 letters after the point. This holds in all sequences of 1s and 2s whose run lengths can be taken again and again, and the three numbers are attained in K. For one level there is a short proof by hand. For two and three levels the proof is a finite check by computer. Four levels up we find values up to 76,262 in K, and we do not know whether there is any bound.

**Status.** Theorem 1(a), Corollary 2, Lemma 3 and Proposition 4 are proved by hand. Theorem 1(b) and Proposition 5 are proved by exhaustive computer checks in exact integers. That the bounds are attained is computed in the sequences themselves. Two separately written programs in this folder agree on Theorem 1(b). *Reading.* For the letters 1 and 2, a second AI reader rebuilt the proof of Theorem 1 and wrote one of the two programs from the statement alone, and also checked Corollary 2 with the constant 83 in place of 82. The same reader wrote the present text. It was then read in full by one independent blind AI reader, who rebuilt every proof, found no gap, and confirmed Theorem 1(b) and Proposition 5 with a further program written from the statements (not included here). The changes this reader asked for, in the credits, in this paragraph and in three explanatory sentences, have not been read again.

**Disclosure.** This result was discovered with AI research tools, directed by the author.

---

## 1. Definitions and an example

A *run* is a maximal block of equal letters. Let x be a sequence over two letters a < b, and let Δx be its sequence of run lengths. We call x *smooth* if x, Δx, Δ²x, … are all sequences over {a,b}. Sequences may be infinite in both directions, or start at a first letter, where a run begins at every level. K is smooth over {1,2}, and ΔK = K. If no alphabet is named, it is {1,2}.

- **Cut.** A cut is a point between two neighbouring letters, or the point before the first letter. In K, cut p has p letters to its left.
- **Balanced block.** A block with as many a's as b's. For a cut p of x let **d(p)** be the length of the shortest nonempty balanced block that starts at p, and d(p) = ∞ if there is none.
- **Ancestor.** The letter right after the cut p lies in a run of x. This run is one letter of Δx. The *parent* of p is the cut of Δx just before that letter. The *k-th ancestor* of p is obtained by taking parents k times. It is a cut of Δᵏx.
- **Image.** A letter of Δx stands for a run of x, its *image*. A block of Δx has as its image the runs of its letters, joined together. Repeating this k times gives the k-fold image in x of a block of Δᵏx.
- **The second length.** Let q be the k-th ancestor of p. If d(q) is finite, let **e_k(p)** be the distance from p to the right end of the k-fold image of the shortest balanced block at q. Otherwise e_k(p) = ∞.

By definition p lies in the k-fold image of the letter right after q: at its left end or inside it, but not at its right end.

**Example.** K = 1221121|2212211211…, with the bar at cut 7. From the bar we read 2212211211, and this is the shortest balanced block, so d(7) = 10. The runs of K are 1, 22, 11, 2, 1, 22, 1, 22, …. The letter after the bar lies in the sixth run, so the parent of cut 7 is cut 5. The letter after cut 5 lies in the fourth run, so the second ancestor is cut 3. The shortest balanced block at cut 3 is 112122, the letters 4 to 9 of K. Its image consists of runs 4 to 9, which are the letters 6 to 14. Their images are runs 6 to 14, which are the letters 8 to 21. So e₂(7) = 21 − 7 = 14, and the smaller of d(7) and e₂(7) is 10.

## 2. Results

**Theorem 1.** (a) Let x be smooth over {a,b}, a < b. Then min(d(p), e₁(p)) ≤ 2b for every cut p. Over {1,2} the bound is 4.
(b) Let x be smooth over {1,2}. Then min(d(p), e₂(p)) ≤ 10 and min(d(p), e₃(p)) ≤ 82 for every cut p.
The numbers 4, 10 and 82 are best possible. In K they are attained at the cuts 1, 7 and 3374.

**Corollary 2.** Let x be smooth over {1,2}, let q₀ be a cut of x, and let q₁, q₂, … be its ancestors. If d(q_i) > 82 and d(q_j) > 82 for some i < j, then j ≥ i + 4.

*Proof.* Let k = j − i and suppose that k ≤ 3. Theorem 1 in the sequence Δⁱx, at the cut q_i, gives e_k(q_i) ≤ 82, because d(q_i) > 82. So d(q_j) is finite, and the shortest balanced block at q_j has d(q_j) letters. The image of its first letter contains the letter right after q_i. The images of the other d(q_j) − 1 letters are nonempty and lie further to the right. So e_k(q_i) ≥ d(q_j) > 82, a contradiction. ∎

## 3. Proof of Theorem 1

**(a).** Let p be a cut and q its parent. Let u ≥ 1 be the number of letters from p to the end of the run that contains the letter after p, and let w be the length of the next run.
- *Case u ≤ w.* The first u letters after p are equal, and the next u letters are all equal to the other letter. So d(p) ≤ 2u ≤ 2w ≤ 2b.
- *Case u > w.* The run that contains the letter after p has length at least u > w. So its length is b and w = a. The two letters of Δx after q are therefore b, a. They form a balanced block, whose image ends u + w letters after p. So e₁(p) = u + w ≤ a + b < 2b. ∎

**(b).** The point is that a finite piece of Δᵏx decides the matter. Let p be a cut of x, q its k-th ancestor, and t the block of the first l letters of Δᵏx after q. The k-fold image of t is a block of x. It is determined by t and by the first letters of the images of t in Δᵏ⁻¹x, …, Δx, x, because runs alternate. The cut p lies in the image of the first letter of t.

*The finite data decide min(d, e_k) as soon as one of the two blocks ends inside them.* The shortest balanced block at a cut, once found, is the same in every continuation. If the block at p ends inside the image of t and the one at q does not end inside t, then e_k(p) is larger than the distance from p to the end of the image, and so larger than d(p). In the opposite case d(p) is larger than e_k(p), for the same reason.

So it is enough to go through all possible t, all 2ᵏ choices of first letters, and all cuts p in the image of the first letter of t. As words t we use all words of length l that pass this test: all runs have length at most 2, and after an end run of length 1 is deleted at each end where there is one, the word of run lengths passes the test again, until nothing is left. Every block of a smooth sequence passes. Indeed, its inner runs are complete runs, and so is an end run of length 2, since no run is longer. An end run of length 1 may be cut, and it is deleted. So the word of the remaining run lengths is a block of the next sequence of run lengths. It is shorter than the word itself: if all runs have length 1, the end runs are deleted, and otherwise there are fewer runs than letters. Words that pass but occur in no smooth sequence do no harm to an upper bound.

| k | l | words t | cases | cases where neither block ends | largest min(d, e_k) |
|---|---|---|---|---|---|
| 1 | 10 | 50 | 150 | 0 | 4 |
| 2 | 14 | 110 | 990 | 0 | 10 |
| 3 | 28 | 534 | 14,418 | 0 | 82 |

This proves (b). The values at the cuts 1, 7 and 3374 of K are computed in K itself, so the bounds are attained. ∎

*Programs.* `code/words.py` builds the words with the test above and follows the ends of the blocks through the levels. `code/factors.py` was written separately. It takes as words the blocks of the first 400,000 letters of K and recomputes each image from the start. These blocks pass the test and have the same numbers 50, 110, 534, so both programs treat the same words.

## 4. Four levels

In K we computed the largest value of min(d(p), e₄(p)) over all cuts p ≤ 0.9·N, using the first N letters.

| N | k = 1 | k = 2 | k = 3 | k = 4 |
|---|---|---|---|---|
| 10⁵ | 4 | 10 | 82 | 1,124 |
| 10⁶ | 4 | 10 | 82 | 26,696 |
| 10⁷ | 4 | 10 | 82 | 76,262 |

For every one of these cuts at least one of the two blocks ends within the first N letters, so the values are exact. They come from one program, `code/data.c`. The last one is attained at p = 1,406,689. So a bound for four levels, if there is one, is at least 76,262. We do not know whether there is one, in K or for all smooth sequences, and we cannot explain why the change comes between three and four.

## 5. Other letters

Theorem 1(a) holds for all pairs of letters. How many levels are possible depends on the letters.

**The letters 1 and 3.** Let z = 1,3,3,3,1,1,1,3,3,3,1,3,1,… be the sequence over {1,3} that starts with 1 and equals its own sequence of run lengths. Here already two levels fail. Let S(p) be the number of 3s minus the number of 1s among the first p letters, and P(r) = z₁ + … + z_r, the cut after the r-th run.

**Lemma 3.** S(P(P(r))) = r for even r, and r − 2 for odd r.

This is not new: it is the case a = 1, b = 3 of a formula of Hammam [Ha] for two odd letters. As S(p) = P(p) − 2p, it also says that P³(r) − 2P²(r) − r is 0 or −2. We give a proof because Proposition 4 uses its details.

*Proof.* The r-th run of z consists of 1s for odd r and of 3s for even r. All letters are odd, so P(r) ≡ r mod 2. The letter z_r has as its image the z_r letters of run r, which have the numbers P(r−1)+1, …, P(r). The first of these numbers has the parity of r. For odd r these letters are 1s. Their images are single letters, 1 first, then in turn: the 2-fold image of z_r is 1 or 131, and S changes by −1. For even r these letters are 3s, and the 2-fold image is 333 or 333111333. So S changes by +3. ∎

**Proposition 4.** For every odd r there is an odd cut p(r) with second ancestor r such that no balanced block starts at p(r). Hence there are infinitely many cuts p of z for which d(p) = e₂(p) = ∞. The same holds with e_k for every even k ≥ 2.

*Proof.* Let r be odd. If z_{r+1} = 1, let p = P(P(r)). If z_{r+1} = 3, let p = P(P(r)) + 6, the cut after 333111 in the image 333111333. In both cases p is odd, its second ancestor is r, S(p) = r − 2, and the next three letters are 333. They lead to the cut P(P(r+1)), where S = r + 1. After that cut S never falls below r. Indeed, by Lemma 3, S ≥ r at all later cuts P(P(r′)). Inside the images 1 and 131 of an odd letter number r′+1 ≥ r+2, S is at least S(P(P(r′))) − 1 = r′ − 1 ≥ r. Inside 333 and 333111333 it is at least its value at the start. So S > r − 2 after p, and no balanced block starts at p.

Now let r₁ = p(1) and r_{i+1} = p(r_i). For i ≥ 1 no balanced block starts at r_i. The second ancestor of r_{i+1} is r_i, and r_{i+1} > r_i. So d(r_{i+1}) = e₂(r_{i+1}) = ∞, and in the same way the cut r_{i+m} and its 2m-th ancestor r_i have no balanced block. ∎

The chain begins 7, 33, 161, 783, 3809. In z the letter 3 is more frequent than 1 [BS] (they treat the sequence that starts with 3, which is z without its first letter).

**The letters 1 and 8.** Here the statement holds for two levels. For three levels we found no small bound.

**Proposition 5** (computer-assisted). Let x be smooth over {1,8}. Then min(d(p), e₂(p)) ≤ 584 for every cut p, and the bound is attained.

*Proof.* The check is the one of Section 3(b), with l = 30. In the test for words, runs are complete runs of length 1 or 8 in the inside and have length at most 8 at the ends; an end run of length 1 is deleted, and one of length 2 to 8 counts as 8, since it is part of a run of length 8. There are 318 words and 25,758 cases, and in each of them one of the blocks ends. The largest value is 584. It is attained at cut 1261 of the sequence over {1,8} that starts with 1 and equals its own sequence of run lengths. ∎

*Data.* In that sequence, min(d(p), e₃(p)) takes the value 1,424,280 at p = 766,502. So a bound for three levels, if there is one, is at least that large.

## 6. What this does not say

- *Density.* It is an open question of Keane whether half of the letters of K are 2s. Theorem 1 gives no information on it. It limits how the long unbalanced stretches of four consecutive levels lie to each other, but not how many there are at one level.
- *Balance of all long blocks.* Theorem 1 does not show that the share of 2s in long blocks of K tends to 1/2.
- *Substitutions.* Theorem 1 holds in every smooth sequence over {1,2}. So it cannot decide whether K is generated by a substitution, and it cannot tell K from the other smooth sequences.
- *More levels.* Nothing is proved for four or more levels over {1,2}.

## 7. Earlier work

Smooth sequences go back to Dekking [De]. We did not find Theorem 1, Corollary 2 or Proposition 5 in the literature (search of December 2026). The nearest result we found is about a different kind of return: a smooth word in which both letters occur an even number of times splits into such words of length at most 8 (Kilpatrick [Ki], who also names independent work of Zwierzyński). There the two numbers need only be even, not equal, and the statement does not compare levels. MacAulay [Mac] studies the groups that act on the first letters of the levels; his paper has no statement on balanced blocks. For the sequence over {1,3} the letter frequencies are due to Baake and Sing [BS], and Lemma 3 is a case of a formula of Hammam [Ha].

## 8. Checking

`check.sh` reruns all programs and compares with `expected/` (a few seconds, Python standard library and a C compiler): `code/words.py` and `code/factors.py` for Theorem 1(b), `code/words.py` for Proposition 5, `code/onethree.py` for the example in Section 1, Lemma 3 and Proposition 4 (r < 61,670), and `code/data.c` for the values in K and over {1,8}.

## References

- [BS] M. Baake, B. Sing, *Kolakoski-(3,1) is a (deformed) model set*, Canad. Math. Bull. 47 (2004), 168–190; arXiv:math/0206098.
- [De] F. M. Dekking, *On the structure of self-generating sequences*, Séminaire de Théorie des Nombres de Bordeaux 1980–81, Exposé 31. (Not read; cited from later papers.)
- [Ha] A. Hammam, *Some formulas for the generalized Kolakoski sequence Kol(a,b)*, Turkish J. Anal. Number Theory 5 (2017), 139–142.
- [Ki] K. Kilpatrick, *Shuffle squares in smooth binary words and the Kolakoski sequence*, arXiv:2610.02262 (preprint), Lemmas 3.1 and 3.2.
- [Mac] N. MacAulay, *Group Theory of the Kolakoski Sequence*, arXiv:2605.14234 (preprint).
