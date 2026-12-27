import SmoothDedicated

namespace Kol.Serial
theorem p188 : dual 26 188 = true := by native_decide
theorem c188 : chunk26 188 ≠ 0 := (dual_sound 188 p188).1
theorem c189 : chunk26 189 ≠ 0 := (dual_sound 188 p188).2
#print axioms c188
#print axioms c189
end Kol.Serial
