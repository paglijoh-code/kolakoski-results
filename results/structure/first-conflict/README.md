# structure/first-conflict

`NOTE.md` gives a test for density 1/2 in the Kolakoski sequence K, under a condition from [mean square gaps](../mean-square-gaps/NOTE.md): certain averages Δ_h on the expansion tree of K are summable. An equivalent form without the tree is Σ_kW(k) < ∞. Here W(k) is the supremum over N ≥ 2^k of the mean absolute difference between the bias (#2−#1)/length of the 2^k letters that begin at a uniform random one of the first N places and the bias of the first N letters. **This condition is open**, and so is every second hypothesis below. Nothing follows for K without them.

- **Theorem 1:** suppose the condition, and that K is not morphic. Let b(n) be the number of words of n letters that are seen with both next letters before some word of n letters has started at cuts of both parities. If b(n) does not tend to infinity, the letter 2 has density 1/2.
- **Corollary 2:** the same if, for infinitely many n, the first repeated word of n letters starts at cuts of different parity.
- **Corollary 3:** the same if some long prefixes contain many different words. If the density is not 1/2, words repeat early and with equal columns (parity histories).
- **Theorem 4 and Corollary 5:** if the density is not 1/2, some column has positive upper density, and some piece other than K₂ at its place has a proper descendant of its own type. So the condition and Conjecture 1 of Della Corte together give density 1/2.
- **Proposition 8:** the two forms of the condition are equivalent, with explicit constants.

A biased morphic K is not excluded.

There is no program and no `check.sh` in this folder: no proof uses a computation. The table of b(n) in Section 7 is for orientation only. Its program is not included, and we have not rerun it; the values that are also in [early forks](../early-forks/NOTE.md) are named there.
