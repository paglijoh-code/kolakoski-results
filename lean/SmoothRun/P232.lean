import SmoothDedicated

namespace Kol.Serial
theorem p232 : dual 26 232 = true := by native_decide
theorem c232 : chunk26 232 ≠ 0 := (dual_sound 232 p232).1
theorem c233 : chunk26 233 ≠ 0 := (dual_sound 232 p232).2
#print axioms c232
#print axioms c233
end Kol.Serial
