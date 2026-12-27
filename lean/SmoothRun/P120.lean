import SmoothDedicated

namespace Kol.Serial
theorem p120 : dual 26 120 = true := by native_decide
theorem c120 : chunk26 120 ≠ 0 := (dual_sound 120 p120).1
theorem c121 : chunk26 121 ≠ 0 := (dual_sound 120 p120).2
#print axioms c120
#print axioms c121
end Kol.Serial
