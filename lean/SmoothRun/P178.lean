import SmoothDedicated

namespace Kol.Serial
theorem p178 : dual 26 178 = true := by native_decide
theorem c178 : chunk26 178 ≠ 0 := (dual_sound 178 p178).1
theorem c179 : chunk26 179 ≠ 0 := (dual_sound 178 p178).2
#print axioms c178
#print axioms c179
end Kol.Serial
