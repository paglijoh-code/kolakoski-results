# structure/first-conflict

`NOTE.md` gives tests for density 1/2 in the Kolakoski sequence K, under a condition from [mean square gaps](../mean-square-gaps/NOTE.md): certain averages Δ_h on the expansion tree of K are summable. An equivalent form without the tree is Σ_kW(k) < ∞. Here W(k) is the supremum over N ≥ 2^k of the mean absolute difference between the bias (#2−#1)/length of the 2^k letters that begin at a uniform random one of the first N places and the bias of the first N letters. **This condition is open**, and so is every second hypothesis below. Nothing follows for K without them. All statements in the list except Proposition 8 assume this condition.

- **Theorem 1:** suppose the condition, and that K is not morphic. Let L(n) be the length of the shortest beginning of K in which some word of n letters starts at cuts of both parities, and b(n) the number of words of n letters seen with both next letters before that. If the density of the letter 2 is not 1/2, then b(n) ≥ log₂(L(n)/n) − C, and this tends to infinity. The proof uses Theorem 4 of [first repeats](../first-repeats/NOTE.md).
- **Corollary 2:** the density is 1/2 if, for infinitely many n, the first repeated word of n letters starts at cuts of different parity.
- **Corollary 3:** the same if some long prefixes contain many different words. If the density is not 1/2, words repeat at linear distance and with equal columns (parity histories).
- **Theorem 4 and Corollary 5:** if the density is not 1/2, some column has positive upper density, and some piece other than K₂ at its place has a proper descendant of its own type. So the condition and Conjecture 1 of Della Corte together give density 1/2.
- **Proposition 8:** the two forms of the condition are equivalent, with explicit constants.
- **Theorem 9 and Corollary 10:** if the density is not 1/2, some letter with its column returns to itself down the tree at the full growth rate. So, under the condition, the density is 1/2 if for every q the 3^q histories of length q (ways to go up q steps in the tree) have different fixed types. The statement on histories does not mention K. It is open, contains "K is not morphic", and asks for more than K needs.

A biased morphic K is not excluded.

There is no program and no `check.sh` in this folder: no proof uses a computation.
