import SmoothDedicated

namespace Kol.Serial
theorem p182 : dual 26 182 = true := by native_decide
theorem c182 : chunk26 182 ≠ 0 := (dual_sound 182 p182).1
theorem c183 : chunk26 183 ≠ 0 := (dual_sound 182 p182).2
#print axioms c182
#print axioms c183
end Kol.Serial
