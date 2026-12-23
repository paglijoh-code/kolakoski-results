# Changelog

v1 (2026-12-22): first release. A lower bound for the maximum of V_Y and an averaged form were refereed blind, one referee each. The version printed here has better constants and holds for every N ≥ 2.

v1.1 (2026-12-22): status corrected. v1 said that a further reader had checked this version step by step. That was wrong: only its constants had been re-evaluated by a program. An independent check of the whole version is under way. No mathematical change.

v1.2 (2026-12-22): Context corrected. Earlier versions said that no lower bound for the mean square was known, with or without a rate; unboundedness without a rate follows from Part II of the note no-affine-trend. Status updated: a further independent referee checked this version step by step and found no wrong step. Small wording repairs. No change to any theorem or proof.

v1.3 (2026-12-22): Context: the preprint of Liu and Liu (20 December 2026) is cited; its Theorem 2 also implies that the mean square is unbounded, without a rate. No change to any theorem or proof.

v1.4 (2026-12-22): §3, Step 1: the bound for the right ends x+L was stated without saying that only starts in the chunks are meant; for x close to M the right end leaves the interval. The restriction is now stated. The proof used only these starts, so nothing else changes. Found by an outside review. No theorem has changed.

v1.5 (2026-12-22): Context and reference [NA] adapted to version 2 of the note no-affine-trend. That note no longer contains the part cited here before; its Corollary B(e) now proves, without a rate, that the average in Theorem 1 tends to infinity, under the same law. No theorem or proof has changed.

v2 (2026-12-22): new §7, "Arbitrary aligned towers": Theorem 4, Lemma 5, Corollary 6 and a remark. The bound of Theorem 2 holds along every sequence of rows in which each row is the sequence of run lengths of the next, for every choice of first letters; if the rows repeat with period p, Theorem 1 and Corollary 3 hold for the largest of the p variances (Corollary 3(d) for their sum). An independent referee checked a shorter version, found no gap, wrote the proof out, and replaced the sum of the p variances by their maximum. A further independent referee read the merged text blind, including the parts the first had not seen (inheritance of smoothness, Lemma 5 in this form, the written-out proofs of Corollary 6(b) and (c), the closing remark), and found no wrong step; the repairs are to wording and one credit. The old §§7 and 8 are now §§8 and 9, each with one added sentence. The abstract, the status and the Context paragraph mention the new section. New program `code/towers_check.py`. Sections 1 to 6, with all earlier theorems, constants and proofs, are unchanged.

v2.1 (2026-12-23): §7, a corollary of Theorem 4 is stated directly after it: H consecutive derivative rows of a smooth word, all of range at most B, force H < 2^{3612B²}. Derived by an AI referee of another note, who was not blind, and checked by a blind AI reader. Nothing else is changed.
