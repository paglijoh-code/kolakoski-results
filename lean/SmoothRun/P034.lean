import SmoothDedicated

namespace Kol.Serial
theorem p034 : dual 26 34 = true := by native_decide
theorem c034 : chunk26 34 ≠ 0 := (dual_sound 34 p034).1
theorem c035 : chunk26 35 ≠ 0 := (dual_sound 34 p034).2
#print axioms c034
#print axioms c035
end Kol.Serial
