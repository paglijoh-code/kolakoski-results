# Changelog
- v2.1 (2026-12-23): the bound on letter sums of factors of K used in the remark on nearly linear flanks (§9) was called unpublished; it is Lemma 3 of `density/block-discrepancy`, and the text now cites it. No statement or proof has changed.
- v2 (2026-12-22): new results; everything that version 1 proves is kept.
  - **Theorem D (§6).** For n ≥ 46 all windows of length n that meet a finite change are pairwise different words, so exactly n+s−1 words gain and exactly n+s−1 lose one occurrence, where s is the span. 46 is best possible.
  - **Theorem E (§7).** An upper bound for the flanks of a replacement that is not on the finite list, in terms of the length ratio of expansions of the letter 2. If this ratio is bounded, which is an open problem, flanks of length C·max(|u|,|v|) are enough. Without this hypothesis: an exponent below 1.00027 (computer-assisted input) or 1.26 for all smooth words, in place of 1.7757; the constants are not given.
  - **Theorem F and Corollary G (§8).** A linear bound without that hypothesis when the differences are isolated or their number is bounded.
  - The proofs of the new parts were checked by independent readers. Another referee then read the whole text of version 2 blind and recomputed the example of Theorem D(b) and the length ratios used in Theorem E(c). All repairs are applied.
  - §§1.1 and 2–5 are the text of version 1. The old §6 (remarks) is now §9, with additions, and the old §7 (computation) is §10. Eight programs are added, three of them in the separate script `check-long.sh`.
- v1.1 (2026-12-22): corrections after an outside review. The proof of Corollary C assumed that one word of length H fixes the parity; it needs, and the hypothesis gives, that every factor of length H does. §3 now treats the case in which the pair is itself a core state. The Status line says that the proof includes a finite computer enumeration. No statement, count or computation has changed.
- v1 (2026-12-18): first release.
