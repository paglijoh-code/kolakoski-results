import ConstProg
import ConstRun

/-! constant-progressions: the two maxima. -/
namespace Kol.CP
open List DB

/-- The statement for the step d: M terms at most, attained in K at the cut s, by a segment of
length L that is unique up to reversal and exchange; then the table row (words that start with 1
at length L, longest surviving prefix D, number T of surviving prefixes with the empty one). -/
def Row (d M L D T s : ℕ) : Prop :=
  (∀ w s' m, Smooth w → Prog w d m s' → m ≤ M) ∧ Prog (seg s (s+L)) d M 0 ∧
  (∀ w, Smooth w → w.length = L → Prog w d M 0 →
    w = seg s (s+L) ∨ w = (seg s (s+L)).reverse ∨ w = (seg s (s+L)).map (!·) ∨
      w = ((seg s (s+L)).map (!·)).reverse) ∧ seg s (s+L) ≠ (seg s (s+L)).reverse ∧
  {w | Pre d w ∧ w.length = L}.ncard = 2 ∧ (∃ w, Pre d w ∧ w.length = D) ∧
  (∀ w, Pre d w → w.length ≤ D) ∧ {w | Pre d w}.ncard = T

/-- Step 9: 86 terms. The first site of the witness is 926016. -/
theorem nine : Row 9 86 766 774 919492 926015 := check_spec (M := 85) rfl run_nine
/-- Step 27: 97 terms. The first site of the witness is 2597578. -/
theorem twentyseven : Row 27 97 2593 2619 14212916 2597577 := check_spec (M := 96) rfl run_twentyseven

#print axioms nine
#print axioms twentyseven
end Kol.CP
