import SmoothDedicated

namespace Kol.Serial
theorem p124 : dual 26 124 = true := by native_decide
theorem c124 : chunk26 124 ≠ 0 := (dual_sound 124 p124).1
theorem c125 : chunk26 125 ≠ 0 := (dual_sound 124 p124).2
#print axioms c124
#print axioms c125
end Kol.Serial
