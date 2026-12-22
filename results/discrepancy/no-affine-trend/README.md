# no-affine-trend

`NOTE.md`, version 2. K leaves every line locally, at a positive proportion of starts and with one length for all slopes (Theorem A);
the mean of one logarithm of the increments diverges with the slope refitted for every N (Theorem B); the counts of all words of length
at most 3 have the same local excursions and diverging fitted errors (Theorems C1–C3). At slope 3/2, Theorem A is due to Liu and Liu, with better
constants, and so is an upper-limit form of Theorem B. The theorem of version 1, that P(n) − βn is unbounded for every real β, is Theorem 1. Part II of version 1 is removed; see `CHANGELOG.md`.

`./check.sh` (about a minute, needs python3 with sympy and numpy) reruns five finite checks and diffs against `expected/`:
- `pisot_check.py`: exact Pisot-interval inequalities, Sturm counts, small Pisot numbers, a search of integer polynomials of degree ≤ 6;
- `window_check.py`: the window substitution on the real sequence;
- `excursions_check.py`: the least fraction of bad starts over all slopes, for K and two control words, and the code used at slope 3/2;
- `logarithm_check.py`: the expansion rule, inequalities of the stopping lemma on K, a control word, constants;
- `patterns_check.py`: the exact formulas for the word counts, and fitted errors for K and control words.

The checks do not prove the theorems.
