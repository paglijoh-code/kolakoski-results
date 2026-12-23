# Changelog

v1.2 (2026-12-23):
- New: Section 6.6. Proposition E: the free share 2/5 also occurs with five groups that need more than one generator; on the one of type A1 ω is divisible by 4. Proposition F: a restriction for the groups that belong to rows. If ν is not ergodic, 𝔟 > 0 and these groups take only finitely many values, then a string of bits after which the group no longer depends on the row has length at least 24 (computer-assisted). Groups that are conjugate to those of Propositions D and E with a moving conjugator are not excluded.
- The old Section 6.6 is now Section 6.7 and is adapted. Status, README, Sections 7, 9 and 10 are adapted.
- New programs: `code/groups.py` and `code/cover.py` in `check.sh`, and the optional `check-cover.sh`.
- Theorems A and B, Propositions C and D and all bounds are unchanged.

v1.1 (2026-12-23):
- Better bound by hand in Theorem A(b): 𝔟 ≤ 81/202 = 0.4009… (before: 27/67 = 0.4029…). The proof was found by a further AI research assistant. It averages a new inequality between the letter frequency of a sequence and the mean letters of its first three derivatives. Theorem A(a), (c), (d) are unchanged. The title keeps the older bound, which stays true.
- Lemma 4 is new: each letter has a frequency between 0.4766 and 0.5234 under every law on X, by hand (before: between 4/9 and 5/9). Chvátal's computed bounds (64/123 at depth 8, 0.50084 at depth 22) are better.
- The numbers by hand in Section 5 are better: locked mass at least 121/202, I(n)/n at least 0.5989, κ < 1.6855, exponent 0.686 in place of 0.689, S_n < 0.1839.
- New: equations (6a), (6b) and Remark 4 in Section 4. Remark 3, Sections 7 to 10, status, README and items 2 and 7 of the program are adapted. The numbers (7) to (10) in Section 6 are as before.

v1 (2026-12-23): first version.
