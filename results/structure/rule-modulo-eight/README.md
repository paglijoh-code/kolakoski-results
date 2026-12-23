# structure/rule-modulo-eight

`NOTE.md`: what it would force on Dekking's law ν if ν were not ergodic. All statements assume that it is not. Those on components without the eigenvalue −1, on balanced components and on type P are empty if these have mass 0; whether they do is open.

- **Theorem 1.** On almost every ergodic component without the eigenvalue −1 there is a function with values in the eighth roots of unity such that between two places at even distance with the same value the alternating sum of the letters is divisible by 8. On almost every balanced component the number of 2s minus the number of 1s has a similar rule modulo 8. If ν is ergodic, there is no such function.
- **Proposition 2.** A component of type P and its image under exchange of the letters choose the same lift of type A1 if and only if the component has the eigenvalue i.
- **Corollary 3 (computer-assisted).** The reflections in the groups along a row meet each of the four possible residues modulo 8 with frequency at least 1/88.
- **Proposition 4.** Under two more assumptions they come close to every 2-adic integer. So the groups along the rows take infinitely many values. Input: the discrepancy of the Kolakoski sequence is unbounded (`../../discrepancy/range-theorem`).
- **Proposition 5.** A relation between the limits β₂ and β₃ of `../equal-types-phases`.
- **Proposition 6.** An example of groups, not of laws, in which type P has the eigenvalue i with positive mass and T is never followed by T.
- **Proposition 7.** Either the groups of almost all components are large, or the rule modulo 8 holds modulo every power of 2.

**Not claimed:** no bound for the mass of the balanced components, no ergodicity, no contradiction to non-ergodicity, nothing about the Kolakoski sequence.

**Reading status:** version 1 was read in full by one independent blind AI referee, Propositions 6 and 7 in a second reading; no gap was found. Some proofs have had only this reader; see the status paragraph of `NOTE.md`. A search of the literature in December 2026 found no such statement.

`./check.sh` (about 35 seconds, Python 3, standard library) counts the tiles for Corollary 3 in whole numbers and runs finite tests of the other statements.
