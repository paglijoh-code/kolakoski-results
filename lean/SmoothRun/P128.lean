import SmoothDedicated

namespace Kol.Serial
theorem p128 : dual 26 128 = true := by native_decide
theorem c128 : chunk26 128 ≠ 0 := (dual_sound 128 p128).1
theorem c129 : chunk26 129 ≠ 0 := (dual_sound 128 p128).2
#print axioms c128
#print axioms c129
end Kol.Serial
