import SmoothDedicated

namespace Kol.Serial
theorem p148 : dual 26 148 = true := by native_decide
theorem c148 : chunk26 148 ≠ 0 := (dual_sound 148 p148).1
theorem c149 : chunk26 149 ≠ 0 := (dual_sound 148 p148).2
#print axioms c148
#print axioms c149
end Kol.Serial
