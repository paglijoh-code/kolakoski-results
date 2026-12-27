# relatives/odd-alphabet-complexity

Let p(n) be the number of smooth words of length n over an alphabet {a,b}, and let ρ = log(a+b)/log((a+b)/2). Cassaigne and Henry (arXiv:2603.10733v6, Conjecture 1.19, following Sing) conjecture that p(n) has exact order n^ρ. `NOTE.md` proves:

- **Every alphabet.** log p(n)/log n has a limit 1+d. The number d is defined by the zero of a limit function, not by a closed formula.
- **Two odd letters.** p(n) has exact order n^{1+d}, and 1+d > ρ, so the conjecture fails. An explicit lower bound is included: over {1,3}, where ρ = 2, p(n) ≥ n^{2.0025}/130 for every n ≥ 1. For {3,5}, the failure was reported earlier by He (10 December 2026, doi:10.5281/zenodo.25034266).
- **When the conjecture holds.** Over every alphabet it is equivalent to the boundedness of one explicit sequence of sums of negative powers of word lengths.

Numerical only: the decimal values of d (over {1,3}, 1+d ≈ 2.0292). The upper bounds in Section 8, such as p(n) = O(n^{2.11}) over {1,3}, rest on a double-precision computation.

Not claimed: a limit of p(n)/n^{1+d}, or anything that decides the conjecture over {1,2} and other mixed alphabets. Nothing here settles the density of 2s in the Kolakoski sequence K or whether every smooth word occurs in K. Over even alphabets the conjecture is a theorem of Cassaigne and Henry.

The proofs use one inequality from the preprint of Cassaigne and Henry (their Proposition 3.12) and are otherwise self-contained.

`check.sh` (about a minute, standard-library Python 3) runs two programs. `code/check.py` tests the length recursion, compares a direct count of smooth words with the formulas, and recomputes the table for {1,3}. `code/check2.py` tests the inequalities behind the new theorems on small cases over seven alphabets and computes the numerical values. No proof rests on them.
