import SmoothDedicated

namespace Kol.Serial
theorem p156 : dual 26 156 = true := by native_decide
theorem c156 : chunk26 156 ≠ 0 := (dual_sound 156 p156).1
theorem c157 : chunk26 157 ≠ 0 := (dual_sound 156 p156).2
#print axioms c156
#print axioms c157
end Kol.Serial
