import SmoothDedicated

namespace Kol.Serial
theorem p170 : dual 26 170 = true := by native_decide
theorem c170 : chunk26 170 ≠ 0 := (dual_sound 170 p170).1
theorem c171 : chunk26 171 ≠ 0 := (dual_sound 170 p170).2
#print axioms c170
#print axioms c171
end Kol.Serial
