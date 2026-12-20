# density/four-guess-dichotomy

`NOTE.md` gives a prediction test for the Kolakoski sequence K that needs no fair-coin hypothesis and no rate of finite-window prediction. Sample a site of a late row of K, show the type of a fixed lower tile containing it and all but the last three phase bits of a much older ancestor, hide the ancestor's seed, and allow four guesses for the three missing bits. It proves:
- **Theorem 1.** Either the limiting miss rate is 1/2 for every fixed selector, or one fixed selector of positive mass predicts nearly perfectly at every large depth. The first case is exactly G: K is generic for Dekking's symmetric measure ν and ν is ergodic. A finite-table statement (L4) is equivalent to G.
- **Theorem 1a.** A charge-weighted version (W4) of the test implies Keane's conjecture (density 1/2).

Both (L4) and (W4) are open for K.

`check.sh` (about one minute; a C++17 compiler) reruns the finite table of §4, which is numerical context only and is not used in any proof.

Prior art: ν is Dekking's Kolakoski measure; G at the level of keys is Shen's generalised uniformness conjecture (arXiv:1703.00180, Conj. 2.1); the nearest Keane-sufficient conditions in print are Della Corte's (arXiv:2002.08306, Thm 5). The note says what is new.
