import SmoothDedicated

namespace Kol.Serial
theorem p248 : dual 26 248 = true := by native_decide
theorem c248 : chunk26 248 ≠ 0 := (dual_sound 248 p248).1
theorem c249 : chunk26 249 ≠ 0 := (dual_sound 248 p248).2
#print axioms c248
#print axioms c249
end Kol.Serial
