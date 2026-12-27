import SmoothDedicated

namespace Kol.Serial
theorem p032 : dual 26 32 = true := by native_decide
theorem c032 : chunk26 32 ≠ 0 := (dual_sound 32 p032).1
theorem c033 : chunk26 33 ≠ 0 := (dual_sound 32 p032).2
#print axioms c032
#print axioms c033
end Kol.Serial
