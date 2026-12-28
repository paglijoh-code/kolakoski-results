# Which statements depend on computation?

This is a reading guide to the [paper](paper.pdf). The source of each calculation is linked below. From this directory run `./check.sh`, then `./check.sh --full`. They compare fresh outputs with the files in [expected](expected). None of the finite searches establishes unboundedness.

## Proofs and examples

| Location | Claim or dependency | Reproduction |
| --- | --- | --- |
| §1, §2, Theorem 1 | The threshold 54, forced phases and offset, Tables 1 and 2, the finite exclusions including discarded continuations, and the sharp witness at cut 1,237. | [Tables](code/tables.py), [6,318 cases](code/certify.py), [6,480 independent cases](code/independent.cpp), [witness](expected/witness.txt) |
| §2, Proposition 2 and both variants | The necessity of the alignment invokes Theorem 1. The prefix limits, marker argument, implications between A and B and the marked depth criterion in §6.5 use no further search. | [Proof](paper.tex) |
| §3, Theorem 3 and Corollary 4 | The bounds 254 and 894, the conclusion about the bottom wait if all four exceed 54, and both sharp chains in K. The first bound uses Theorem 1 and the finite iteration on 22. The second uses the continuations in Table 2. Corollary 4 inherits these dependencies. | [Iteration](expected/certify.txt), [tables](expected/tables.txt), [independent bounds](expected/independent.txt), [two chains](expected/witness.txt) |
| §§1, 6.1 and 7 | All cuts, phases, first returns, image endpoints and scores in Table 3, including the 204,741,077 witness. The raw initial run lengths at its ancestor in §6.5 also come from this example. | [Direct calculation](code/witness.cpp), [results](expected/full.txt) |
| §6.3 | The unmarked 49-level smooth example, both lengths, gains and prefix minima, and the score above 5,737,587,383. | [Two cache settings](code/smooth.cpp), [outputs](expected/smooth.txt) |
| §§6.6–6.7, §7 and Appendix A.3 | Marked counts through 14 and their ratios, unmarked counts through 26, the depth-seven survivor, rejection sizes, and every child set for the seven depth-20 parents. The two equal prefixes and the differing next choices are checked literally. | [Verifier](code/boundary.cpp), [counts and rejection lengths](expected/boundary.txt) |
| §6.7 and Appendix A.1 | A, B and all phase, gain and minimum checks for the depth-46 witness. Survival at smaller depths follows by absorbing inner expansions. | [Verifier](code/branch.cpp), [results](expected/branch.txt) |
| Appendix A.2 | All 96,915 forced prefixes at depth 20, 1,685,800 tests, the final failure at 56, and the six latest failures for repetitions after the 75 unmarked starts. The finite-state consequence uses the first exclusion and the pigeonhole principle. | [Verifier](code/rule.cpp), [period counts](expected/rule.txt) |
| §6.8, §7 and Appendix A.4 | The 68-pair word and score above 11,734,008,313,649, the two signed minima, the greedy trap at depth 24, the winning product, exhaustion after length four and the alternatives 21 and 22. | [Score](code/measure.cpp), [totals](expected/measure.txt), [trap](expected/boundary.txt), [discovery rule](certificates/README.md) |
| §7, unsuccessful trials | Individual inputs at depths 48 and 50 return all phases, yet cross a bound inside a cycle. They are observations from the search. Both were confirmed by separate programs. | [Exact inputs, failures and limits](certificates/README.md#a-phase-return-alone-can-fail) |

## Earlier and auxiliary calculations

- The values 4, 10 and 82 are prior results. The programs also reproduce their finite bounds and examples. The earlier three-level note supplied the first K score of 76,262.
- The 12,656,231,189-letter scan describes discovery. [scan.cpp](code/scan.cpp) and [its recorded output](expected/scan.txt) are available via `./check.sh --search`. The paper uses the shorter direct checks of the witnesses. It makes no assertion of global maximality.
- Theorem 6, Lemma 7 and Corollary 8 use analytic arguments. The comparison with fixed separation uses Theorem 1. Theorem 9 is by hand, including the odd-alphabet construction and the even equality cases. [Checks through 34](expected/alphabets.txt) are supplementary.
- The restricted full-boundary computation of 17 colours, the 1,636-letter common prefix, its exchanged occurrence at site 40,967,911 and the incompatible 119-letter start are documented [separately](certificates/README.md). They do not assert a universal start for arbitrary cuts.
