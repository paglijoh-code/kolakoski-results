import SmoothDedicated

namespace Kol.Serial
theorem p022 : dual 26 22 = true := by native_decide
theorem c022 : chunk26 22 ≠ 0 := (dual_sound 22 p022).1
theorem c023 : chunk26 23 ≠ 0 := (dual_sound 22 p022).2
#print axioms c022
#print axioms c023
end Kol.Serial
