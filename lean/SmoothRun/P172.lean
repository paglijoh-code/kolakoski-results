import SmoothDedicated

namespace Kol.Serial
theorem p172 : dual 26 172 = true := by native_decide
theorem c172 : chunk26 172 ≠ 0 := (dual_sound 172 p172).1
theorem c173 : chunk26 173 ≠ 0 := (dual_sound 172 p172).2
#print axioms c172
#print axioms c173
end Kol.Serial
