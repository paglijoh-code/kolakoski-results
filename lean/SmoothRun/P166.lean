import SmoothDedicated

namespace Kol.Serial
theorem p166 : dual 26 166 = true := by native_decide
theorem c166 : chunk26 166 ≠ 0 := (dual_sound 166 p166).1
theorem c167 : chunk26 167 ≠ 0 := (dual_sound 166 p166).2
#print axioms c166
#print axioms c167
end Kol.Serial
