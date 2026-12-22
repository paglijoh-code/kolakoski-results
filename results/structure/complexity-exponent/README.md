# structure/complexity-exponent

Let K be the Kolakoski sequence and p_K(n) the number of its factors of length n. `NOTE.md` proves:

- **The exponent exists.** log p_K(n)/log n converges, to a number 1 + d_K with d_K ≥ 0. The factors whose starting sites have positive upper Banach density already have this exponent: there are at least c·n^{1+d_K}/log(2n) of them. This part uses no computation.
- **The logarithm.** It can be removed if all shift-invariant probabilities on the hull of K give the letter 2 the same mass, or if d_K > 0.7757. By a computer-assisted frequency bound it can be removed unless 0 < d_K < 1/12000. In that case K would not be morphic, and it would omit a smooth word.
- **Minimal subsystems.** If the hull of K has finitely many minimal subsystems, then K is morphic or d_K > 0 (Corollary 7).
- **What these factors are.** They are the words charged by some shift-invariant probability on the hull of K, that is, the factors of the points of its measure centre.
- **If K omits a smooth word.** Put ρ = log 3/log(3/2) = 2.7095…. Then either p_K(n) ≤ n^{ρ−ε} for some ε > 0 and all large n, or an explicit moment grows at least linearly in the number of generations and there are at least c·n^ρ·log n smooth words of length n. The new content of the second case is the case in which the smooth words have the exponent ρ.
- **All smooth words.** If their number has exponent 1 + d, it is at least c·n^{1+d}. For 1 + d = ρ this is a theorem of Cassaigne and Henry.

Not known: the value of d_K (not even whether d_K > 0), whether K contains every smooth word, and whether 0 < d_K < 1/12000 can happen. Nothing follows for the density of 2s in K.

The proofs use no computation, except for the bound with 1/12000 and for the statement that K would not be morphic. The facts on smooth words that they take from Cassaigne and Henry and from the notes `relatives/odd-alphabet-complexity`, `structure/omission-markers`, `entropy/critical-order`, `structure/parity-lock-morphicity` and `density/block-discrepancy` are listed in §1.4.

`check.sh` (a few seconds, standard-library Python 3) tests the identities and inequalities on small cases. No proof rests on it.
