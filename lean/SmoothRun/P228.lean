import SmoothDedicated

namespace Kol.Serial
theorem p228 : dual 26 228 = true := by native_decide
theorem c228 : chunk26 228 ≠ 0 := (dual_sound 228 p228).1
theorem c229 : chunk26 229 ≠ 0 := (dual_sound 228 p228).2
#print axioms c228
#print axioms c229
end Kol.Serial
