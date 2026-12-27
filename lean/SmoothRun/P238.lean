import SmoothDedicated

namespace Kol.Serial
theorem p238 : dual 26 238 = true := by native_decide
theorem c238 : chunk26 238 ≠ 0 := (dual_sound 238 p238).1
theorem c239 : chunk26 239 ≠ 0 := (dual_sound 238 p238).2
#print axioms c238
#print axioms c239
end Kol.Serial
