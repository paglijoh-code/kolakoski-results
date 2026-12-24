# structure/mean-square-gaps

`NOTE.md` gives an average condition under which the letter 2 has a density in the Kolakoski sequence K. **The condition is open**, so nothing follows for Keane's question or Dekking's conjecture.
- **The condition:** in the tree of [one path](../one-path/NOTE.md), let γ̃_a² be the largest mean square difference between the biases of the two parts of a cut after a more expansions, with cuts weighted by the letters below them at any later level. Then Σ_a a^{3/2}γ̃_a² < ∞.
- **Theorems 1 and 2:** under it a random piece follows the bias of the whole prefix at all large heights at once, and 2 has a density in K.
- **Theorem 3:** if the density d is not 1/2, then for each δ > 0 one finite list of types carries all but a share δ of every level, P^h(2) grows like a constant times (1+d)^h, and for each n all but a share ε of the places begin an n-letter word that occurs in the first C_ε·n letters. This is weaker than morphicity.
- **Proposition 4:** in a tree model the exponent 3/2 cannot be lowered. This is a limit of the argument, not a statement about K.
- **Proposition 5:** the gaps cannot decay too fast (no hypothesis; computer-assisted through an imported bound).

`check.sh` runs two programs on 10⁶ letters (under 30 seconds, Python 3 with numpy), `long.sh` on 10⁷ (about a minute). No proof depends on them, and they do not test the condition.
