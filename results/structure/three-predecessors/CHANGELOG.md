# Changelog

## v2 (2026-12-22)
New results; everything that version 1 proves is kept.
- **Theorem A.** From site 3 on, every letter of K is forced by the letters after it, and fewer than 7t of them are enough for site t. There is an exact formula, and the order t is attained. By hand.
- **Theorem B.** For t uniform on {3,…,N}: the mean number of letters needed is O(log N), and there are upper and lower bounds for the tail. Theorem F gives an equivalent form of the missing bound C/m, and two sufficient conditions.
- **Theorem C.** The factors of K of length n have pairwise different follower sets of length m, once m is large. This answers a question of version 1. Also a dichotomy on which factors of K have a continuation that forces them.
- **Theorem D.** K₃K₄K₅… is recurrent if and only if K contains every smooth word or some later cut has the same parity column as cut 2. The method, and the corresponding statement for K itself, are Della Corte's.
- **Theorem E.** For all smooth words of length n, continuations of length C·n^θ already separate the follower sets. This answers the other question of version 1.
- **Theorem 4.1** now gives the exact cost ⌈log₂ p(n)⌉ without coins in both languages, for long enough second words.
- The new parts were checked by an independent reader, and the whole text of version 2 by another independent referee. The repairs asked for are applied.
- The title is new. Theorem 1, Corollaries 2 and 3, Theorem 4 and Lemmas 1 to 4 keep their numbers; section numbers have changed. New program `code/backward.py`.

## v1 (2026-12-22)
Initial release. The proof was checked by independent referees and the repairs asked for are applied.
