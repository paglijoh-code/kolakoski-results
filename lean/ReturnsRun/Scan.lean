import ReturnsNative

/-!
# The scan of `returns/prefix-returns`, Theorem 4, run by `native_decide`

The cuts `2 ≤ m ≤ 556,582,010` contain none with letter 2 and 26 phase bits all one, and
`P⁴⁸(2) = 556,582,010` (the note's `code/anchor.cpp`).
-/

namespace Kol.RN

theorem scan_run : scanOK 556582010 = true := by native_decide

/-- `P²⁸(2) = 167,388` and `H₂₆ = 149,531`, so `D₂₅ = 17,857`. -/
theorem gap_run : gapOK = true := by native_decide

end Kol.RN
