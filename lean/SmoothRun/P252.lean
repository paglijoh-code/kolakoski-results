import SmoothDedicated

namespace Kol.Serial
theorem p252 : dual 26 252 = true := by native_decide
theorem c252 : chunk26 252 ≠ 0 := (dual_sound 252 p252).1
theorem c253 : chunk26 253 ≠ 0 := (dual_sound 252 p252).2
#print axioms c252
#print axioms c253
end Kol.Serial
