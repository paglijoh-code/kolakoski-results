import SmoothDedicated

namespace Kol.Serial
theorem p246 : dual 26 246 = true := by native_decide
theorem c246 : chunk26 246 ≠ 0 := (dual_sound 246 p246).1
theorem c247 : chunk26 247 ≠ 0 := (dual_sound 246 p246).2
#print axioms c246
#print axioms c247
end Kol.Serial
