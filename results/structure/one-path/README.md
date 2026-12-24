# structure/one-path

`NOTE.md` gives a condition under which the letter 2 has a density in the Kolakoski sequence K. **The condition is not proved**, so nothing follows for Keane's question or Dekking's conjecture.
- **The condition:** expand the second letter of K again and again inside K and cut the images into pieces of at most two letters, in a binary tree. Let x_t be the largest difference between the biases of the two parts of a cut after t more expansions. The sums of x_t over blocks of h consecutive t, squared and added over all blocks after the first, must tend to 0 as h → ∞.
- **Theorem 1:** then 2 has a density in K, and it is 1/2 if and only if K is not morphic.
- **Theorem 2 (one path):** in a finite binary tree with decreasing labels, one path keeps many weighted sums, one for each future height, small at once. The bound does not depend on the number of sums or on the depth. This theorem does not refer to K.
- **Theorem 3:** it is enough to know the condition for the middle cuts of all words 22 of K and for the cuts where a letter 1 first becomes a 2.

`check.sh` runs three programs (about 15 seconds, Python 3, standard library): exact checks of the lemmas behind Theorem 2, finite checks of the tree on the first 400,000 letters of K, and the inequalities between the conditions. No proof depends on them, and they do not test the condition.
