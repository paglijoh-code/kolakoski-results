# Balanced returns in the Kolakoski sequence at the fourth generation

**Author:** Johnny Paglino

*Version 1 (28 December 2026). The full text with all proofs is the paper in this folder: [paper.pdf](paper.pdf), source [paper.tex](paper.tex).*

**The question.** Stand between two letters of the Kolakoski sequence K = 1221121221… and read on until the 1s and 2s you have read are equal in number. Call the number of letters read the *wait* at this cut. K is its own list of run lengths, so every cut has a parent cut, and by repeating this a k-th ancestor. Take the first balanced block at the k-th ancestor and expand it k times. Compare the wait at the cut with the distance from the cut to the end of this expanded block. The *score* is the smaller of the two. An [earlier note](../three-levels/NOTE.md) proves that the score is at most 4, 10 and 82 for k = 1, 2, 3, and that these bounds are sharp.

**Two conjectures, both open.** At k = 4 the scores are unbounded:

- **Conjecture A:** over all cuts in all *smooth rows*, the sequences of 1s and 2s whose run lengths, run lengths of run lengths, and so on, stay in {1, 2};
- **Conjecture B:** over the cuts of K itself.

B implies A. If every finite smooth word occurs in K (Dekking's question, also open), then A implies B.

**Status.** Theorems 1 and 3 are computer-assisted, and so are the results that use them (Proposition 2, its smooth version, the test at every depth, Corollary 4). Theorem 6, Lemma 7, Corollary 8 and Theorem 9 are proved by hand. Two AI referees checked the proofs, the second without having seen the first report, and found no gap. Their repairs are applied. [Lean 4 proofs](https://github.com/paglijoh-code/fourth-generation-palomar) cover every numbered result, the smooth version of Proposition 2 and the depth criterion, except that the two bounds of Theorem 3 are attained. No person has checked the proofs line by line, and there has been no peer review.

**Disclosure.** These results were discovered with AI research tools, directed by the author. The text of the paper was written mainly by AI tools.

## What is proved

1. **Forced alignment (Theorem 1).** If the score at k = 4 exceeds 54, then the letter after the fourth ancestor is 2, its first three expansions begin with 1, and the cut is the one after the third letter of the fourth image. The constant 54 is sharp.
2. **One word decides (Proposition 2).** Conjecture B holds exactly when there is an infinite word t that satisfies two inequalities on its beginnings and has a marked image occurring in K. Conjecture A holds exactly when some infinite smooth word satisfies the two inequalities.
3. **A finite test at every depth (Section 6.5).** Conjecture A holds exactly when a finite test succeeds at every depth. Each single test is decidable. It succeeds up to depth 46.
4. **Four waits (Theorem 3).** For four cuts, each the fourth ancestor of the next, the smallest of the four waits is at most 254. If all four are measured from the lowest cut, the smallest is at most 894. Both bounds are attained in K.
5. **Long waits return if the depth may vary (Theorem 6).** Below every odd cut of K, cuts with waits above M return within 2^(CM) generations, C an absolute constant.
6. **Other alphabets (Theorem 9).** Over {1, b} with even b ≥ 4, the sharp bound at k = 2 is b³ + b² + b. For odd b ≥ 3 both distances can be infinite at k = 2.

## Evidence for the conjectures

The largest score found in K at k = 4 is 204,741,077, at cut 849,250,755. This is a value found by search, not a proved maximum. In another smooth row a score exceeds 11,734,008,313,649. That supports Conjecture A only. No finite list of examples proves that the scores are unbounded.

Nothing here gives information on whether the 2s of K have a limiting share, or on Dekking's question.

## Programs

`./check.sh` (about half a minute) reruns both proof tables, a second independent enumeration, the small examples, both sharp chains, the test through depth 14 and the checks for even b up to 34. `./check.sh --full` (about seven minutes, up to 3 GB) adds the large examples, the depth-46 certificate and the exclusion of short periods. `./check.sh --search` repeats the search through 12,656,231,189 letters. They need Bash, Python 3 and a C++17 compiler. [COMPUTATIONS.md](COMPUTATIONS.md) says which statement uses which program, and [certificates/README.md](certificates/README.md) explains the certificates.
