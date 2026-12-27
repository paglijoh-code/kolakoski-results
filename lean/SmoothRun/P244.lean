import SmoothDedicated

namespace Kol.Serial
theorem p244 : dual 26 244 = true := by native_decide
theorem c244 : chunk26 244 ≠ 0 := (dual_sound 244 p244).1
theorem c245 : chunk26 245 ≠ 0 := (dual_sound 244 p244).2
#print axioms c244
#print axioms c245
end Kol.Serial
