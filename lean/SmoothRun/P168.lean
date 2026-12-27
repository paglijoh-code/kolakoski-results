import SmoothDedicated

namespace Kol.Serial
theorem p168 : dual 26 168 = true := by native_decide
theorem c168 : chunk26 168 ≠ 0 := (dual_sound 168 p168).1
theorem c169 : chunk26 169 ≠ 0 := (dual_sound 168 p168).2
#print axioms c168
#print axioms c169
end Kol.Serial
