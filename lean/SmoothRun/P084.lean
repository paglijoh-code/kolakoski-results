import SmoothDedicated

namespace Kol.Serial
theorem p084 : dual 26 84 = true := by native_decide
theorem c084 : chunk26 84 ≠ 0 := (dual_sound 84 p084).1
theorem c085 : chunk26 85 ≠ 0 := (dual_sound 84 p084).2
#print axioms c084
#print axioms c085
end Kol.Serial
