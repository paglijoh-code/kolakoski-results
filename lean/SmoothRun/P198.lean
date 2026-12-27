import SmoothDedicated

namespace Kol.Serial
theorem p198 : dual 26 198 = true := by native_decide
theorem c198 : chunk26 198 ≠ 0 := (dual_sound 198 p198).1
theorem c199 : chunk26 199 ≠ 0 := (dual_sound 198 p198).2
#print axioms c198
#print axioms c199
end Kol.Serial
