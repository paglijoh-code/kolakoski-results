# The first 1,153 letters of the Kolakoski sequence are forced in smooth words

**Author:** Johnny Paglino

*Version 1.*

**Abstract.** Every two-sided smooth word over {1,2} contains the first 1,153 letters of K. The proof extends the finite transfers from the earlier 340-letter theorem to a 15-digit phase. It yields bounded gaps for the longer prefix without an explicit finite-word length.

**Status.** Computer-assisted. The full searches were replayed by both centre-out and sweep implementations, which share permutation initialization and word generation. An independent reader checked the implication from the recorded outputs to the prefix by hand. The [recorded outputs](expected/results.txt) follow the order of the script, alternating centre-out and sweep for the four controls and then the six targets. Run `./check.sh --full` for the six targets in both programs. The default `./check.sh` runs the four controls in each program.

**Disclosure.** These results were discovered with AI research tools, directed by the author.

---

## Statement

Let K start 122112… and equal its own run-length sequence. A two-sided word x is smooth when all its iterated run-length rows remain over {1,2}. Every such x contains the first **1,153 letters** of K. Consequently this prefix occurs in every sufficiently long finite smooth word and has bounded gaps in K. The existing explicit bound on the required finite-word length is for the 340-letter prefix.

## The finite transfers

A cut between letters carries one bit per expansion, for the first letter of the run opened by that cut (letter minus one). A transfer consumes one digit at a time and descends through the tower of rows. With a cut of phase bu, define A_a on strings by A_a(bu)=(1−b)A_(1+b)^a(u), with A_a of the empty string empty and the superscript denoting iteration. These are prefix-preserving permutations. On going down one level, the image cut has the phase u. The cut one site to its right has phase A_(1+b)(u), and the cut one site to its left has phase A_(2−b)^(-1)(u). Indeed, the run starting at the image has colour 1+b and the preceding run has colour 2−b.

The three-move test marks each q-bit input except the target as a failure. At length j+1 mark a word when all three moves lead to failures at length j. Induction shows that a word marked this way has no path to the target in the specified number of steps. Equivalently, iterate once per level by following all possible cuts. Consecutive image cuts are at distance one or two. The available one-site shifts fill any gap and extend both ends of the interval. In particular, after d steps from a cut with p starting ones, for d≤p the entire interval about the central image is reachable, with the words on its two sides prescribed by those ones.

[The centre-out program](code/wing.cpp) constructs a failure table at an intermediate width l. It descends p+f−l levels from a word with p ones and f free bits, transports the table along both sides of the central cut and intersects failures in common suffix coordinates. The left search uses bitwise complementation to invert a crossing, since C A_a C=A_a^(-1). [The sweep program](code/sweep.cpp) descends p levels, then pushes surviving masks from the left end of the interval through consecutive cuts. At the left end the free suffix is still arbitrary because the crossings are bijective. Both programs share the small permutation initializer and word generation.

For the three rows the centre-out program uses intermediate widths 30, 31 and 31 respectively. Its first descent therefore uses 11, 12 and 14 steps, each within the prescribed initial ones. The tests below check every free suffix. The target in each row is all ones.

| Initial ones p | Free bits f | Target bits q | Steps p+f−q | Failures in each program |
|---:|---:|---:|---:|---:|
| 12 | 29 | 13 | 28 | 0 |
| 13 | 30 | 14 | 29 | 0 |
| 14 | 31 | 15 | 30 | 0 |

The separate targets coded by integer 1 are fourteen, thirteen or twelve zeros followed by a one, as appropriate to q. They also have zero failures. These are finite exit tests at the listed depths. They do not supply further all-one transfers.

## Recovering the prefix

In an arbitrary two-sided tower start 175 expansions above the desired row. Lemma 5 of [Parity columns](../parity-columns/NOTE.md) reaches twelve ones in 73 steps, leaving 102 levels. When applying each computation, longer unused suffixes are harmless by prefix preservation. The successive transfers use inputs of 41, 43 and 45 bits. They consume 28, 29 and 30 levels respectively, leaving 74, 45 and finally 15 bits. Follow the fifteen ones down to a run start. Lemma 6 of the same note gives the two prescribed words about this cut. At 15 levels the word to the right is the 1,152-letter beginning after the first letter of K. The letter immediately to the left is 1, so together they give the first 1,153 letters. For comparison, the corresponding right lengths at levels 12, 13 and 14 are 339, 510 and 767. The lengths follow by expanding the two adjacent words, or by generating K and taking their prefix sums.

If there were arbitrarily long smooth finite words avoiding this prefix, centre them and take a subsequential two-sided limit. Every finite window in the limit is smooth, and the limit avoids the prefix. This contradicts the two-sided result. Applying the finite-word result to factors of K gives bounded gaps. The compactness step gives no numerical finite-word length.
