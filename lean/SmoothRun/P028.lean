import SmoothDedicated

namespace Kol.Serial
theorem p028 : dual 26 28 = true := by native_decide
theorem c028 : chunk26 28 ≠ 0 := (dual_sound 28 p028).1
theorem c029 : chunk26 29 ≠ 0 := (dual_sound 28 p028).2
#print axioms c028
#print axioms c029
end Kol.Serial
