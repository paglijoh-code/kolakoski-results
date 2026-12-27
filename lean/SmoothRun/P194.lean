import SmoothDedicated

namespace Kol.Serial
theorem p194 : dual 26 194 = true := by native_decide
theorem c194 : chunk26 194 ≠ 0 := (dual_sound 194 p194).1
theorem c195 : chunk26 195 ≠ 0 := (dual_sound 194 p194).2
#print axioms c194
#print axioms c195
end Kol.Serial
