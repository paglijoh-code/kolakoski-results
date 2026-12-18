# Faithfulness table: range-theorem

Sources (private repo, not linked here): S1 = the refereed rewriting of the proof (Part I = proof, Part II = referee report; cited as "PROOF §n");
S2 = the earlier candidate proof (superseded by S1); R-K = referee report in S1 Part II; R-J = first referee report;
P = prior-art check.

| NOTE.md item | Source | Remark |
|---|---|---|
| Notation, §0 (K, h, W, σ, r) | PROOF §0 | wording only |
| Theorem 1 incl. N_B = 2^{4J+6}, constant 6150 | PROOF §0, §5 "Rate" | same |
| Theorem A (abstract form) | PROOF §0 (Theorem A), §6 | statement only; proof is "the proof of Theorem 1" as in PROOF §6 |
| F1 expansion | PROOF §1 F1 | same |
| F2 exact step | PROOF §1 F2 | same |
| F3 (i)(ii), error sum B(r^j−1) | PROOF §1 F3 | same |
| F4, p(ℓ) ≤ 64ℓ⁵ (steps 1–3, exponent 4.8188) | PROOF §1 F4 | referee's sharpened 64 (S2 had 96) |
| Lemma 5 + Remark 5′ | PROOF §2 | same |
| Lemma 6, constants 0.2813, 0.3432, 0.6244, 2^75.6 | PROOF §3 | "nonnegative integer vectors" (R-J fix 1) |
| Lemma 7, steps 1–7, constants I/256, 4M | PROOF §4 | hypotheses stated explicitly (R-K §11.1, R-J fix 2); "for fixed j" (R-K §11.3, R-J fix 3) |
| "Why r^j cancels" paragraph | PROOF §9 "Why this version is different", items 1–5 | condensed |
| §5 parameters, steps 1–5, rate steps 1–4 | PROOF §5 | same |
| N₁ in rate step 3 | PROOF §5 "Large N" | NOTE adds only the gloss "the value of N_B at B = 1" |
| §6 table and bullets | PROOF §6, §7, §10 (E6) | condensed; numbers 2,481,092 and ~22,800 from PROOF §7, §10 |
| §7 context (Brent–Osborn, OEIS, Séébold Conj. 2, Chvátal) | P "Bottom line", §1; PROOF §12 | prior-art summary |
| §8 files | PROOF §13 | the subset in `check.sh` is new packaging, not mathematics |

## Referee repairs and where applied

| Repair | Where applied |
|---|---|
| R-K §11.1 state (3) as a lemma with hypotheses | Lemma 7 statement |
| R-K §11.2 name the heights of width B | Lemma 7 hypothesis, step 3; §5 step 2 |
| R-K §11.3 "at most m" is for fixed j | Lemma 7 step 4 |
| R-K §11.4 complexity only for the rate | §6 first bullet; abstract |
| R-K §11.5 explicit constant | Theorem 1 |
| R-K §11.6 abstract form + necessity examples | Theorem A, §6 |
| R-K §11.8 scope | Theorem 1 "Scope" |
| R-J fix 1 nonnegative integer vectors, exponents | Lemma 6 steps 2–3 |
| R-J fix 2 m ≥ 2B, hypotheses | Lemma 7 |
| R-J fix 3 room x+3m < M | Lemma 7 step 1 |
| R-J fix 4 three letters give ≥ ℓ+2; 16·4^s < 64ℓ^4.82 | F4 steps 2–3 (the remark that any exponent < 21 suffices is not included) |
| R-J fix 5 s > 512B suffices | not applied; s = 1024B kept as in S1 |
| R-J fix 6 missing script | replaced by `code/consts.py` etc. |
| R-J fix 7 prior-art check, second referee | done (P; R-K) |

No "Not in the refereed version" blocks. Wording additions: the "Scope" sentence, the gloss on N₁, header/status/disclosure.
