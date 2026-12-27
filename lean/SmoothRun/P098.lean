import SmoothDedicated

namespace Kol.Serial
theorem p098 : dual 26 98 = true := by native_decide
theorem c098 : chunk26 98 ≠ 0 := (dual_sound 98 p098).1
theorem c099 : chunk26 99 ≠ 0 := (dual_sound 98 p098).2
#print axioms c098
#print axioms c099
end Kol.Serial
