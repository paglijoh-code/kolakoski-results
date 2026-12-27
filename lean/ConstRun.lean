import ConstDefs

/-! constant-progressions: the two searches, run by compiled code. Needs the plugin of ConstDefs. -/
namespace Kol.CP

theorem run_nine : check 9 (85*9+1) 774 919492 620000 926015 true = true := by native_decide
theorem run_twentyseven : check 27 (96*27+1) 2619 14212916 1740000 2597577 true = true := by
  native_decide

#print axioms run_nine
#print axioms run_twentyseven
end Kol.CP
