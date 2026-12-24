# structure/mean-square-gaps

`NOTE.md` gives an average condition under which the letter 2 has a density in the Kolakoski sequence K. **The conditions are open**, so nothing follows for Keane's question or Dekking's conjecture.
- **The condition:** in the tree of [one path](../one-path/NOTE.md), let γ̃_a² be the largest mean square difference between the biases of the two parts of a cut after a more expansions, with cuts weighted by the letters below them at any later level. Then Σ_a a^{3/2}γ̃_a² < ∞.
- **Theorems 1 and 2:** under it a random piece follows the bias of the whole prefix at all large heights at once, and 2 has a density in K.
- **Theorem 3:** if the density d is not 1/2, then for each δ > 0 one finite list of types carries all but a share δ of every level, P^h(2) grows like a constant times (1+d)^h, and for each n all but a share ε of the places begin an n-letter word that occurs in the first C_ε·n letters. This is weaker than morphicity.
- **Proposition 4:** in a tree model the exponent 3/2 cannot be lowered. This is a limit of the argument, not a statement about K.
- **Theorem 6 (version 1.1):** the density and the finite list also follow from a second open condition, in which the letter is drawn from the level on which the bias is read.
- **Proposition 7 (version 1.1):** an inequality over a fixed number of levels that implies this condition and can be tested level by level. In a finite test up to level 77 it held for L = 10 and 12, and for L = 8 at the depths listed there (6 and 7 are left out); for L = 6 it failed; nothing follows for larger ages.
- **Theorem 8 (version 1.1):** if the mean square gaps of Section 8 decay exponentially and, at infinitely many lengths n, a word of n letters that starts in K at cuts of both parities occurs early enough, then the density is 1/2. Both hypotheses are open.
- **Proposition 5:** the gaps cannot decay too fast (no hypothesis; computer-assisted through an imported bound).

`check.sh` runs two programs on 10⁶ letters and the programs of Section 8 on short ranges (under 30 seconds; Python 3 with numpy, and a C++17 compiler for Section 8, whose checks are skipped if there is none). `long.sh` runs the first two on 10⁷ letters (about a minute). No proof depends on them, and they do not prove any condition.

The finite test of Section 8 up to level 77 (64-bit Linux or Mac, one core):

    c++ -O3 -std=c++17 code/jumps.cpp -o jumps
    c++ -O3 -std=c++17 code/split_ratio.cpp -o split_ratio
    ./jumps 50 26 26 > cuts.txt
    ./split_ratio 10000000 cuts.txt > ratios.csv
    python3 code/by_age.py ratios.csv | grep -v '^max' | diff expected/by_age_level77.txt -

The jumps need about 2 GB of memory; a similar run took about 12 minutes. The same quotients directly on K, up to level 55, with about 2.5 GB:

    ./split_ratio 10000000000 > ratios55.csv

The columns of the tables are explained in `code/by_age.py`. The saved table up to level 77 was made with these programs before two small changes in `split_ratio.cpp` (L = 6 added, any number of jump levels allowed). Since then only the short runs of `check.sh` have been made.
