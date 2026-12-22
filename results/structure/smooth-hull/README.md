# structure/smooth-hull

`NOTE.md` contains:
- §1: the discrepancy–irreversibility involution (Keane's question ⟺ Pomeau's time-reversal indicator vanishes along Z = IK);
- §2: the exact discrepancy transfer T_{n+1}(η) = T_n(Dη);
- §3: the invariant measures of the smooth hull:
  - singularity of every ergodic measure other than Dekking's;
  - no mass of type-0 laws other than Dekking's measure itself in its decomposition;
  - the contrast theorem: 1 or infinitely many ergodic measures;
- §4: lift types and the A1 → P dichotomy;
- Appendix A: the Dictionary.

`check.sh` (about 30 seconds, Python standard library only) runs the five scripts in `code/` and compares each with `expected/`. What each script checks is listed in §6 of the note.

Prior art: see the note's prior-art paragraph and references. The run-length decoding group is MacAulay's, the digit coding is Mitchell–Walton–Whittaker's, and the indicator is Pomeau's.
