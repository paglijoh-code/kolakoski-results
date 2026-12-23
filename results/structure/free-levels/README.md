# structure/free-levels

`NOTE.md`: Dekking's law ν is a shift-invariant probability on the two-sided sequences over {1,2} whose run lengths can be taken again and again. It is open whether ν is ergodic. Let 𝔟 be the mass of the ergodic components of ν that are invariant under exchange of 1 and 2.

- **Theorem A.** If ν is ergodic, 𝔟 = 1. If not, 𝔟 ≤ 27/67 = 0.4029… (by hand), and 𝔟 ≤ 0.40001 with a computer-assisted bound for letter frequencies. If almost every sequence drawn from ν has letter frequency 1/2, the bound is 2/5.
- **Section 5.** So several earlier criteria for ergodicity of ν need less than before: wherever 𝔟 ≥ 1/2 was needed, 𝔟 > 27/67 is enough. For example, the frequency of a typical window of length n in its own sequence is n^(−κ+o(1)) with κ < 1.6890 if ν is not ergodic (before: 1.8548). None of the criteria is known to be met.
- **Theorem B, Proposition C (the limit of the method).** There are finite words whose repeated expansions, to any given depth, have all the properties used in the proof, with the shares 1/3 or 2/5 in place of 𝔟. A better bound than 2/5 needs another input.
- **Proposition D.** The share 2/5 also occurs for a stationary process of groups that is a function of independent fair bits. It is a model; it is not shown to belong to Dekking's law.

**Not claimed:** that ν is ergodic, or not; that 𝔟 > 0; that 𝔟 is 0 or 1; anything about the Kolakoski sequence K.

**Reading status:** one independent blind AI referee read the complete text. Some parts had no other reader; the status paragraph of `NOTE.md` names them.

`./check.sh` (about a second, Python 3, standard library) tests the finite statements on small cases: the types of the lifts of cyclic words, the law of the types for all group elements up to depth 6, the elements with share 2/5 up to depth 11, one real word, the six groups of Proposition D, and the constants. No proof depends on it.
