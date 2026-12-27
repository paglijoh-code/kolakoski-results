import SmoothDedicated

namespace Kol.Serial
theorem p052 : dual 26 52 = true := by native_decide
theorem c052 : chunk26 52 ≠ 0 := (dual_sound 52 p052).1
theorem c053 : chunk26 53 ≠ 0 := (dual_sound 52 p052).2
#print axioms c052
#print axioms c053
end Kol.Serial
