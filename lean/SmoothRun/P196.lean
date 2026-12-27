import SmoothDedicated

namespace Kol.Serial
theorem p196 : dual 26 196 = true := by native_decide
theorem c196 : chunk26 196 ≠ 0 := (dual_sound 196 p196).1
theorem c197 : chunk26 197 ≠ 0 := (dual_sound 196 p196).2
#print axioms c196
#print axioms c197
end Kol.Serial
