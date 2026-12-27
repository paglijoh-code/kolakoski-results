import MixForceDef

/-! mixed-alphabets, Theorems 4(a) and 5: the native computations. -/
namespace Kol.MF

theorem run_three : three 1 255 = true := by native_decide
theorem run_four : four 1 2047 = true := by native_decide
theorem run_six : force 6 3 13 23 = true := by native_decide
theorem run_len : len 6 1 12 = 3382838 ∧ len 6 6 12 = 11839283 := by native_decide

#print axioms run_three
#print axioms run_four
#print axioms run_six
#print axioms run_len
end Kol.MF
