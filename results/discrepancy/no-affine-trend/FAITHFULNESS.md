# Faithfulness table: no-affine-trend

Sources (private repo, not linked): F = the short supplement proving the unbounded-residual claim from the range theorem, Chvátal's bounds and the Pisot list ("fallback");
M = the main argument (log-moment theorem), sections cited M§n; RF = the blind referee report on both; PA = prior-art check; RT = range theorem (public folder `../range-theorem`).

## Mapping

| NOTE.md item | Source | Remark |
|---|---|---|
| Notation, expansion lemma (word + parity, complementary expansions) | F paragraph 3; M§2; RF §1 table "Phase determined by a length-L word" | wording only |
| Import [Ch] 0.50084, u₂₂ = 616904/1231743 | F paragraph 2 ("by Chvátal"); RF §1 (constants 0.499162/0.500838, "quote Chvátal's constants"); Chvátal tech. report p. 6 (as in the project's reading note) | repair applied (RF §4.1) |
| Import [HM] | M§8, sources [2]; RF Pisot check | page pointer unverified, stated |
| Import [R] (P(n) − 3n/2 = h(n)/2) | F paragraph 2; RF §1 "β = 3/2 contradicts" | |
| Theorem 1 | F "Claim" | |
| Step 1 slope band | F paragraph 2; RF §1 row 1 (both upper-density bounds needed) | |
| Step 3 phase determination | F paragraph 3; RF §1 row "Phase determined by a length-L word" (ℓ|β−3/2| ≤ 2C) | arithmetic written out in NOTE (adding the two inequalities) |
| Step 4 window substitution; non-erasing | F paragraph 4; RF row "τ well defined" | the unnecessary "no 111 / L ≥ 4" dropped (RF §4.2) |
| Step 5 two equal-length returns | F paragraph 5; RF row "Two distinct equal-length return paths" | "simple cycle in the multigraph sense" added (RF §4.2) |
| Step 6 prefix argument, Σ|d_{n+1} − βd_n| ≤ 4C | F paragraph 6; RF row "Prefix-choice argument" | the summability "Σ_n ≤ 4Ch" form is RF's remark; NOTE uses the weaker consequence d_{n+1} − βd_n → 0 |
| Step 7 Pisot | F paragraph 7; RF row "β is Pisot"; M§8 | "algebraic integer" statement (RF §4.5) |
| Step 8 exclusion in [1.499,1.501], margins 0.148/0.0058/0.371 | M§8; RF "Pisot check"; `code/pisot_check.py` | the 1.501595 near-miss from RF |
| Corollary | F last paragraph; M Corollary 2 | |
| Part II statements §II.1 (Theorem 2, Corollaries 1–4, limitations) | M§1 | q > 1 labelled sketch (RF verdict row §6); math delimiters reformatted |
| II.2 – II.5, II.7, II.8 | M§2 – §5, §7, §8 | verbatim except internal-name edits below |
| II.6, II.6.1, II.6.2 | M§6 | verbatim; **sketch, not completed** |
| II.9 | M§9 last paragraph, shortened | |

Edits in Part II besides formatting: removal of internal milestone names (a construction attributed to an earlier internal note is described by its formula only; "the project's range argument" → link to `../range-theorem`); removal of the reproduction/audit paragraph and of git-branch remarks; Chvátal's constants inserted (RF §4.1); "(6) holds with probability 1 − 2δ" (RF §2 minor note); "null sets chosen shift-invariant" (RF §2); "algebraic integer from II.7" (RF §4.5, applied in II.8).

## Referee repairs (RF §4 "Requested changes")

| # | Repair | Applied? |
|---|---|---|
| 1 | Quote Chvátal's constants; note the 0.0006 margin to 1.501595 | yes: [Ch] import and Step 8 |
| 2 | "simple cycle" for multigraphs; drop unneeded "no 111", L ≥ 4 | yes: Steps 4–5 |
| 3 | Write the three §6 estimates as lemmas | **not done** (instruction: keep as sketch); q > 1 labelled a sketch in the abstract, Status, II.1 and II.6 |
| 4 | Write the limiting-tower construction as a lemma | **not done**; stated in the Status of Part II |
| 5 | §8: "algebraic integer" | yes: II.8 and Step 7 |

## "Not in the refereed version"
None.
