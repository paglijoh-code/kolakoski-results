# measures/keane-criteria

`NOTE.md` collects conditional criteria around Keane's question (does the letter 2 have density 1/2 in the Kolakoski sequence K?). It proves:
- **ergodicity of Dekking's measure from a finite-table inequality:** if an explicit matching statistic of the fair expansion stays below a threshold in the limit, Dekking's measure on the smooth hull is ergodic, with summable rates;
- **reversible components:** Dekking's measure is ergodic if and only if a positive mass of its ergodic components is invariant under reflection; and the smooth hull is uniquely ergodic if and only if every invariant measure on it is reversible;
- **switch rates:** positive limiting rates at which the hidden phase bit changes between consecutive copies of a tile type are equivalent to full support of every row limit, and imply that every smooth word is a factor of K;
- **a signed-graph test:** if the switches that survive the worst choice of parent orientations have a divergent sum over depths, K has density 1/2; a second version adds the cost of orientation changes;
- **a limit of the method:** cycle certificates of bounded length cannot prove the length-weighted form of the test.

None of the criteria is known to hold for K. "Every smooth word is a factor of K" and "the smooth hull is uniquely ergodic" are different statements; the second implies the first, and the converse is not known. The note says which one each result concerns.

There is no code: no proof step depends on a computation.

Prior art: Dekking's measure (Dekking 1995/97). The note says what is new.
