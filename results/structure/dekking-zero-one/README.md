# structure/dekking-zero-one

`NOTE.md` studies a finite-word game behind Dekking's conjecture (every smooth word occurs in the Kolakoski sequence K). Expand one letter 2 again and again, with the colours chosen by an adversary, and follow a path of descendants; a level scores when the block of radius M around the path recurs in the same row at the opposite parity, and adjacent scored levels are counted. Γ is the best density of such pairs that can be guaranteed, as the radius grows. The note proves:
- **zero-one law:** Γ is 0 or 1, and Γ = 1 exactly when the point mass at the full smooth hull X is the only probability on subshifts of X invariant under the derivative (equivalently, every derivative-invariant probability on X lives on points with dense orbit); otherwise one infinite colour string defeats every radius;
- **where this sits:** minimality of X (Dekking) ⇒ Γ = 1 ⇒ no proper derivative-invariant subshift ⇒ Dekking's conjecture; so Γ = 1 is a priori stronger than Dekking's conjecture, and no reverse implication is known;
- **one marker per scale:** an explicit sequence of smooth words U_h with Γ = lim d(U_h), giving a finite sufficient target for Dekking's conjecture (U_h in half the rows of every long expansion, for arbitrarily large h); a rank version and a finite-graph version;
- **small radii (computer-assisted):** for radius at most 4 the guaranteed score is at least n − 84;
- **a second criterion:** if smooth words of length 2ⁿ visit every n-bit phase fewer than 2^{(½−δ)n} times for infinitely many n, Dekking's conjecture holds (same minimising-history method). It is not known whether this can hold.

The note also proves the tile-embedding lemma (every smooth word is a factor of an expansion of one letter, for suitable colours).

`check.sh` (about thirty seconds; standard-library Python 3) reruns the two graph identities behind the radius-4 theorem, the certificate checker of §2.3 on an example, and an avoidance scan (Appendix B: every subshift of X contains every smooth word of length at most 26, and the markers U_0, …, U_8; not used in any proof).

Prior art: Dekking's conjectures (Dekking 1995/97; Mitchell–Walton–Whittaker arXiv:2611.06878; Cassaigne–Henry arXiv:2603.10733, Conjecture 1.16; Henry's thesis, HAL tel-05785290), the same-parity case (Henry; Jamet–Marcovici–Poirier–de la Rue arXiv:2604.11387), S-adic minimality (Berthé–Delecroix arXiv:1309.3960). The note says what is new.
