import SmoothDedicated

namespace Kol.Serial
theorem p086 : dual 26 86 = true := by native_decide
theorem c086 : chunk26 86 ≠ 0 := (dual_sound 86 p086).1
theorem c087 : chunk26 87 ≠ 0 := (dual_sound 86 p086).2
#print axioms c086
#print axioms c087
end Kol.Serial
