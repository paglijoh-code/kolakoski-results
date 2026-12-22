# Changelog

v3 (2026-12-22): two new sections.
- §10, all macroscopic splits of a survivor: for a uniform element conditioned on having a fixed leaf at depth n, the point process of all splits of neighbouring fixed leaves converges, jointly with the number of fixed leaves, to a coalescent point process (Theorem P). The limit is classical for critical branching and is credited; the transfer to this group is what is added. §10 also has the first-moment bound for small families (Lemma 12), Theorems N and O with the block sizes kept (Propositions 3, 4), and the number of families (corollary).
- §11, the free energy of old permutations: the coset law at every even level is an Ising model with couplings 0 and ±τ/2 (Theorem Q); for almost every element its free energy converges to a deterministic function (Theorem R), which is analytic below the critical point (Theorem S). Analyticity at the critical points and beyond is open.
- The proofs of each new section were checked by an independent reader; the repairs are applied. A further independent referee read the text of version 3; those repairs are applied too.
- Two scripts, `splits.py` and `dilute.py`, are added. The theorems and proofs of versions 1 and 2 are unchanged. The former §§10–12 are now §§12–14; the lists of laws, controls, open points, credits and references are extended, two sentences in §3 and §8.5 point to the new sections, and one reference in §9 is renumbered.

v2 (2026-12-22): two new sections.
- §8, the path of a survivor: for a uniform element conditioned on having a fixed leaf at depth n, the numbers of fixed vertices at depths 0, …, n, divided by n, converge as a path to a conditioned Feller diffusion (Theorem J).
- §9, k marked fixed leaves: exact means of the number of k-tuples with given split depths (Theorem L), a uniform limit of the split depths with total variation error O(1/n) (Theorem M), the joint limit with the size (Theorem N), and the limit law without a weight (Theorem O).
- The proofs of each new section were checked by an independent reader, and a further independent referee read the complete text of version 2; the repairs are applied. The limit laws are credited to the literature on critical branching.
- Two scripts, `path.py` and `marks.py`, are added. The theorems and proofs of version 1 are unchanged. The later sections are renumbered, and the lists of laws, open points, credits and references are extended.

v1 (2026-12-22): initial version. The three parts were checked by independent referees and the proofs added by two of them by a further reader; their repairs are applied. A last independent referee read the complete note.
