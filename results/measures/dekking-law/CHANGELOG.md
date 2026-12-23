# Changelog

v1.2 (2026-12-23):
- Better constants, from the new note `structure/free-levels`: if Dekking's law is not ergodic, its components that are invariant under the exchange have mass 𝔟 ≤ 27/67 (before: 𝔟 < ½). So the exponent inside a component is then less than 1.6890 (before: 1.8548), and h_back ≥ 0.41340 nats (before: 0.34348). Changed in the abstract, Section 1, Theorem A(ii), Corollaries 7.4(c) and 7.5(b) and README.
- Theorem 8.1(d) and Corollary 8.6(a) ask for less: χ₊ − 1 or ε larger than (27/67) log 2/γ, for which 0.689 is enough (before: at least log 2/(2γ), 0.855). The inequality is now strict. The case of U(h,⌈θh⌉) after Theorem 8.4 needs only θ ≥ 0.689 (before: θ = 1).
- `code/check.py` and `code/returns.py` print the new constants. No other statement and no other proof has changed.

v1.1 (2026-12-23):
- New: Corollary 7.5. The exponent of a typical window inside its ergodic component is 1 + 𝔟 log 2/γ, where 𝔟 is the probability that the component is invariant under the exchange of 1 and 2. It is 1 if and only if 𝔟 = 0. The mean square deviation of the frequency of 2s from 1/2, over the components, is at most 9/2 times the dimension deficit log 2 − d(ν).
- Better constant: if Dekking's law is not ergodic, this exponent is less than 1.8548 (before: 1.8624), again without a computation. Changed in the abstract, Section 1, Theorem A(ii), Corollary 7.4(c) and README.
- New: Section 8 on return times, with Theorem A(iii): the return exponents are constant, the upper one is at most 1 + 𝔟 log 2/γ, a test shell by shell, late returns of types, and a control system in which the exponent is 1. The old Sections 8 and 9 are now 9 and 10; no other number has changed.
- `code/returns.py` is new. The line of `code/check.py` with the old constant is shortened.
- New: Corollary 8.6, on the number of different words of length n in a block of ⌈n^{1+ε}⌉ starting places. A positive mean share for infinitely many n gives an ergodic law invariant under the exchange. This hypothesis is not proved.
- Corollary 7.5 and Section 8 were read by a further independent blind AI reader. Corollary 8.6 and some short additions named in the status paragraph were supplied by this reader and checked by another AI reader who was not blind. No error in version 1 is known.

v1 (2026-12-22): first version. The proofs were checked by independent referees, part by part and once as a whole, and their repairs are applied.
