import SmoothDedicated

namespace Kol.Serial
theorem p160 : dual 26 160 = true := by native_decide
theorem c160 : chunk26 160 ≠ 0 := (dual_sound 160 p160).1
theorem c161 : chunk26 161 ≠ 0 := (dual_sound 160 p160).2
#print axioms c160
#print axioms c161
end Kol.Serial
