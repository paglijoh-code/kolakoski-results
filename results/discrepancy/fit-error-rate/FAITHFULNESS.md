# Faithfulness table: fit-error-rate

Sources (private repo, not linked): S = the refereed note "How closely can a prefix of K follow a biased trend?" (sections S§n);
RF = the blind referee report (RF §n; "RF §4" = its numbered wording repairs); RT = range theorem (public: `../range-theorem`);
NA = the unbounded-residual note (public: `../no-affine-trend`).

## Mapping

| NOTE.md item | Source | Remark |
|---|---|---|
| Definitions P, S, λ, R_N, V_N, t | S§1 | S = h identification added by cross-reference to RT (P = (3x+h)/2 gives 2P − 3x = h); S§1 says "S(x) = 2P(x) − 3x" and, in §5, cites RT for W |
| Theorem 1, (1), (2) | S§1 | |
| Theorem 2, (3) | S§1 | |
| Balance form (4) | S§1, proof in S§5 | |
| Qualifiers (non-effective, trivial outside band, scope, exponent) | RF "Verdict" qualifiers, RF §2(b), RF §3, RF §4.1–4.2, 4.8 | numbers 10^237000, 0.00008, 4·10^10 not repeated except the first |
| Finite lemma, (5), certificate and counting proof | S§2; RF §2(a) | statement amended per RF §4.3–4.4 |
| Exhaustive check paragraph | RF §2(a) "Exhaustive check", `ref_finite.py` | |
| §3 estimate and exponent check | S§3 "Use the published estimate"; RF §2(b) | p = p_K ≤ p_smooth (RF §4.5) |
| §3 choice n = 3t, H, conflict, complements through 4t letters, identity (6), proof of (2) in this branch | S§3; RF §2(c) | "4t" per RF §4.5; the e = P − f computation is RF §2(c) |
| §3 finite criterion paragraph | S§3 "For clarity…"; reworded per RF §4.6 | |
| §3 Remark (Cayley–Hamilton) | S§3 "For the disproof side…" | kept as a remark; the reference to an internal earlier note is replaced by its argument |
| §4 (7), §4.1, (8) | S§4, S§4.1 | cross-link to NA Steps 5–6 added in place of a reference to an internal earlier note |
| §4.2, (9) | S§4.2; RF §2(d) "4.2" | |
| §4.3 | S§4.3; RF §2(d) | |
| §4.4 and Pisot exclusion | S§4.4; RF §2(d) "4.4, Pisot", RF "Pisot check" | "c ≠ 0" and constant 0.00008 per RF §4.7 |
| §5 | S§5; RF §2(c), "Theorem 2 and (4)" | |
| §6 | S§6 "What is actually added", "What remains" (shortened); RF §3 | the idea log and T1–T5 test descriptions of S§6 omitted (RF §4.9) |
| §7 sources and computations | S§7; RF §1 table | |

## Referee repairs (RF §4)

| # | Repair | Where applied |
|---|---|---|
| 1 | (1) trivial for |b − 3/2| > 0.00008; N₀ not effective; branch undecided | §1 Qualifiers |
| 2 | scope sentence about the (log N)^0.58 remainder | §1 Qualifiers, "Scope" |
| 3 | tags from cuts below U_H (U_{j+1} for the certificate) | §2 intro and Lemma statement |
| 4 | count lands in E_{H−1} | (5) and end of §2 proof |
| 5 | complements through n + ⌊n/3⌋ = 4t letters; p in (5) is p_K ≤ p_{C∞} | §3 |
| 6 | why stabilization certifies lock | §3 "Finite criterion" |
| 7 | Proposition 5.1 with constant 0.00008; c ≠ 0 | §4.4 |
| 8 | exponent depends on Cor. 1.38; any polynomial bound gives positive exponent, below 1/4 from F4 | §1 Qualifiers, §7 |
| 9 | idea log and T1–T5 labels moved out | omitted from NOTE |

## "Not in the refereed version"
None. Wording additions only: the identification S = h and the explicit "x ≥ U_j − 1" in the counting step (both implied by definitions in the source), and cross-links.
