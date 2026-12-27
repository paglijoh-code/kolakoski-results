import SmoothDedicated

namespace Kol.Serial
theorem p186 : dual 26 186 = true := by native_decide
theorem c186 : chunk26 186 ≠ 0 := (dual_sound 186 p186).1
theorem c187 : chunk26 187 ≠ 0 := (dual_sound 186 p186).2
#print axioms c186
#print axioms c187
end Kol.Serial
