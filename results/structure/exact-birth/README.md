# structure/exact-birth

`NOTE.md`: expand a letter 1 or 2 again and again, with a free first letter in each new row. A word fixes the first m of these letters (a column) if its first m rows have even length.

- **Theorem 1.** If Dekking's law has no balanced components (none symmetric under exchange of 1 and 2, up to mass 0), then for every λ > 0 and large d a typical column has exponentially many different words that fix its first λd letters and, together with the next letter, appear for the first time exactly at height d. There are at least 2^{(log₂ 3 + α − ε)d} of them, α ≥ log₂(3/2); up to a factor 2^{o(d)} this is the number of all words of this length and height.
- **The same with constants.** If the number of these words is smaller with probability at least p > 0 (limsup over d), then the balanced components have mass at least min{ε log₂(3/2)/λ, p/(600(1+λ))}.

**What it does not give:** no height d from which on the statement holds, no word that fixes an infinite column, no decision whether balanced components exist, and nothing about the Kolakoski sequence.

**Reading status:** the theorem and its proof in the source text were confirmed line by line by one AI reader who was not blind. The whole note, except its paragraph on literature, was then read by one independent blind AI referee, who rebuilt the proofs and recomputed the inequality; no gap was found. See the status paragraph of `NOTE.md`.

`./check.sh` (about 10 seconds, Python 3 and a C++17 compiler) proves the one computed inequality in integers, repeats it with an independent program, and tests three lemmas at small heights.
