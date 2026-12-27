import SmoothDedicated

namespace Kol.Serial
theorem p158 : dual 26 158 = true := by native_decide
theorem c158 : chunk26 158 ≠ 0 := (dual_sound 158 p158).1
theorem c159 : chunk26 159 ≠ 0 := (dual_sound 158 p158).2
#print axioms c158
#print axioms c159
end Kol.Serial
