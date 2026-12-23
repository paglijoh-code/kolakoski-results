# entropy/average-gap

Let p(n) be the number of smooth words of length n over {1,2}, and ρ = log 3/log(3/2) = 2.7095…. Dekking conjectured that p(n) has exact order n^ρ. Repeated run-length expansion of a letter gives two permutations A and B of the 2ⁿ strings of n starting letters. Let κ_n be the spectral gap of the random walk by A, A⁻¹, B, B⁻¹ on the functions that change sign with the last starting letter. `NOTE.md` proves:

- **The theorem.** Suppose that the average of κ₁, …, κ_N has a lower limit of at least 1/14000. Then the imbalance between 2s and 1s after n expansions with fair starting letters is exponentially small compared with the mean length, an inverse moment of the lengths is bounded, and p(n) has exact order n^ρ.
- **Without a threshold (Section 8, new in version 2).** If only Σκ_n = ∞, then some right-infinite smooth sequence has equally many 1s and 2s in infinitely many of its beginnings. This is proved by hand. That the sum diverges is open; the only lower bounds for κ_n that are proved for all n are exponentially small. The sequence is not constructed and need not be K.
- **Two limits of the method.** Some decay of the imbalance is needed, and the rate that the proof asks for is the exact one for this step of the method (Proposition 10). A comparison with one constant for all depths would prove the order of p(n) without the hypothesis (Proposition 11).

**Neither hypothesis is proved.** The computed values of κ_n for n ≤ 23 are about 1300 times larger than the theorem needs, but they prove nothing for n → ∞. The theorem concerns fair choices of the starting letters and all smooth words. Nothing follows for the density of 2s in the Kolakoski sequence K or for Dekking's conjecture that every smooth word occurs in K.

**Computer-assisted.** Both conclusions of the theorem use a finite table over 2²⁴ strings, checked by two programs that share only the certificate. Two entropy constants over 2²⁵ strings are enclosed by one program and recomputed in floating point by the other. The upper bound for p(n) also uses the balance bound of `density/density-bound` at 80 parts per million, which its published theorem at 50 parts per million implies. The lower bound for p(n) needs neither.

## Checking

- `check.sh` (about 1.5 minutes; two cores, 1 GB of memory; a C++ compiler and Python 3 with its standard library) runs both programs at the full depth 23 in exact integers, the certificate check and the closing arithmetic in exact fractions, tests on small cases (also for Section 8), and the data for n ≤ 20.
- `long.sh` (about 3 minutes, one core) computes the remaining data of §7. No proof uses them.

The search of `density/density-bound` is not repeated here; see that folder.

| file | content |
|---|---|
| `code/certificate.txt` | the certificate: lower bounds, path weights and shares for 16 classes |
| `code/table.cpp`, `code/words.cpp` | the two programs for the table; `words.cpp` also encloses the entropy constants |
| `code/certificate.py`, `code/closing.py` | the certificate and the final inequalities in exact fractions |
| `code/small_cases.py` | tests of the identities; no proof depends on them |
| `code/divergent_sum.py` | tests of the counting steps of Section 8 for n ≤ 10; no proof depends on them |
| `code/gaps.cpp` | numerical data, in floating point |
