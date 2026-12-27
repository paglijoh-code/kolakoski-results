import SmoothDedicated

namespace Kol.Serial
theorem p224 : dual 26 224 = true := by native_decide
theorem c224 : chunk26 224 ≠ 0 := (dual_sound 224 p224).1
theorem c225 : chunk26 225 ≠ 0 := (dual_sound 224 p224).2
#print axioms c224
#print axioms c225
end Kol.Serial
