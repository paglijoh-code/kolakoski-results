# Changelog

## v1.2 (2026-12-22)
Correction found during Lean verification. No theorem changes.
- §4.1 said the lower value 3280 is attained by a double with h = 13 phases, ratio 16403/5. That ratio came from an exploratory run with weight floor 4, not 5; a full enumeration at h = 13 finds no such type. The supremum at 18 bits is now stated to lie in [3609.5, 3650], witnessed by a double with h = 14 phases and ratio 25267/7 (confirmed in Lean). The later remark is changed to match.

## v1.1 (2026-12-22)
Corrections after an outside review. Theorem 1, its proof and the computations are unchanged.
- The abstract and Remark 1 called 10.53 bits per observation a ceiling. That number limits the choice of a path below a given starting cut, so it limits the adaptive form (3); it is not an upper bound for the entropy of the joint law. Both places now say so.
- The value 9.5239 from the unweighted bound was given without its condition: it needs observations that keep at least 21 phase bits.
- Input A was restated wrongly (a lower limit of at least 0.499975 does not give "eventually at least 0.499975"); the proof uses only the weaker value 1.49997.
- Wording: Nilsson's bound, the witness 16403/5 = 3280.6, and the claim about earlier entropy bounds.

## v1 (draft, 2026-12)
- First version of the note, code, expected outputs and check script.
