v7 (2026-12-28): adds Section 9: what a missing smooth word would leave. Earlier statements and proofs are unchanged. All statements suppose a missing word; no case is excluded.
- Theorem 9.1 (computer-assisted): few words in long stretches, at infinitely many lengths; or almost all places lie in tiles that outgrow the mean, and rows gain rank at a fixed share of the heights.
- Theorem 9.2 (no computation): few words in long stretches, or at least n^(ρ+κ) smooth words of length n.
- Theorem 9.3 (computer-assisted): without short lists, one short word shows every pattern of even and odd starts at linearly many heights.

v6 (2026-12-24): adds Section 8, on reversal and coinvariants. Earlier statements and proofs are unchanged. All statements on K are conditional; no case is excluded.
- Theorem 8.1: for a reversal-invariant subshift on which continuous invariant functions are constant, the quotient ker N/im N on the F₂-coinvariants has dimension 1 without reflected points and f − 1 with f of them. Elementary proof; close to a theorem of Ortega and Scarparo (arXiv:2007.02329), no novelty claimed.
- Theorem 8.2: for a recurrent K the quotient on the hull has dimension 0 if K omits a smooth word and 3 if it does not.
- Theorem 8.3: if K omits a smooth word and is not morphic, each reversal-invariant minimal subsystem has an odd or infinite d₂. If it is also invariant under exchange, d₂ is at least 5.
- Proposition 8.4 and Corollary 8.5: d₂ of the derivative of an exchange-invariant minimal subsystem is at most the lower limit of the differences v(h+1) − v(h) of the number of column beginnings, and what this gives for towers.
- Section 8 was read blind by a separate AI referee, who found no gap. The repairs (a reference in the proof of Theorem 8.2, now written out; wording; status) were made after that reading and not read again.
- New test `code/coinvariants.py`. The abstract, the status, the disclosure, the prior art and the references are extended.

v5 (2026-12-22): adds the end of Section 4, from Corollary 4.3 on. Earlier statements and proofs are unchanged. The additions assume that the hull of K has few minimal subsystems. It is not known whether there are even only finitely many.
- Corollary 4.3: at most five minimal subsystems, permuted by reversal (for instance if K is recurrent), give K morphic or every smooth word. The same holds for any finite number if each is invariant under reversal.
- Proposition 4.6: with at most four, a nonmorphic K that omits a smooth word has infinitely many cuts with one and the same parity column, against a conjecture of Della Corte.
- A pointer to the new note `structure/finitely-many-subsystems`, which treats any finite number under further open hypotheses.
- New test `code/reflection.py`. The abstract, the status, the disclosure, the prior art and the references are extended.

v4 (2026-12-22): adds Corollary 4.2: if the hull of K has at most two minimal subsystems, then K is morphic or contains every smooth word. Versions 1 to 3 had this only for one minimal subsystem, with "morphic" as the conclusion if a smooth word is missing. The abstract, the status and the references name it. Nothing else is changed.

v3 (2026-12-22): adds Section 7, on what a missing word would cost in complexity. Everything in v2.1 is kept, with its numbering.
- Theorem 7.1: if K omits a smooth word, then K has at most n^{ρ−ε} factors of length n for large n, ρ = log 3/log(3/2), under any one of three open hypotheses, and without a hypothesis (computer-assisted) if the missing word has height at most 32. By a computation every smooth word of height at most 26 occurs in K.
- Theorem 7.2: without this loss, K contains arbitrarily long complementary pairs of words with a fixed imbalance of letters.
- The exponential loss of tile mass from a missing key is credited to Theorem 1 of `structure/dekking-chain`.
- New programs `code/cover.c`, `code/check.py`, `code/keys.c`; `long.sh` for the longer runs. The abstract, the status and the references are extended, and one sentence in §6 points to the larger computation.
- The proofs of Section 7 were checked by independent readers, and the text was read blind by another referee; the repairs are applied.

v1 (2026-12-20): first release. Refereed blind (the rank bound once, the theorem twice); the referees' repairs are applied.

v2: adds a proof of the tile-embedding lemma (§0, Lemmas 0.1–0.2, Corollary 0.3), which v1 used as an unproved input, so "K omits a smooth word ⇒ K misses a typed key" is now proved; the conditional wording in the abstract, §0, Theorem C and the contrapositive is removed. §0 now states Dekking's exact convention for the finite derivative. The proof was written and checked (also by computer on all smooth words of length at most 40) by the blind referee of another note that uses the lemma; it is marked as not in the refereed version of this note. Prior art: credits for the induction on height (Cassaigne–Henry, Mitchell–Walton–Whittaker) and for the both-parity lifting in Lemma 3.2 (Henry's thesis). No other change.

v2.1 (2026-12-22): corrections after an outside review. Theorem C and all proofs are unchanged.
- The title and one sentence of the prior-art section said that every ergodic law has a parity marker. Theorem C gives a marker for the law or for its derivative; both places now say so.
- Proof of Theorem C: "the disjunction cannot be collapsed" claimed more than was shown. It now says that this argument does not remove the "or", with an example outside the hull of K where it is needed.
- The equivalence of a finite-length parity lock with morphicity is now credited to `structure/parity-lock-morphicity`, Theorem A, instead of unpublished work.
