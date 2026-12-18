# no-affine-trend

`NOTE.md`, Part I: for every real β, P(n) − βn is unbounded (proof via window substitution, Pisot numbers and the range theorem
in `../range-theorem`). Part II: the stronger logarithmic-moment theorem; its q > 1 branch is a sketch and is labelled as such.

`./check.sh` (about 12 s, needs python3 with sympy and numpy) reruns three finite checks and diffs against `expected/`:
exact Pisot-interval inequalities and run-expansion identities (`identities_check.py`), Sturm counts, the list of small Pisot numbers
and a brute-force search of integer polynomials of degree ≤ 6 (`pisot_check.py`), and the window substitution on the real
sequence (`window_check.py`). The checks do not prove the theorems.
