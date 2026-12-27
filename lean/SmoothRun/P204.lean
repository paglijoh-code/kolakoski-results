import SmoothDedicated

namespace Kol.Serial
theorem p204 : dual 26 204 = true := by native_decide
theorem c204 : chunk26 204 ≠ 0 := (dual_sound 204 p204).1
theorem c205 : chunk26 205 ≠ 0 := (dual_sound 204 p204).2
#print axioms c204
#print axioms c205
end Kol.Serial
