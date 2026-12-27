import SmoothDedicated

namespace Kol.Serial
theorem p234 : dual 26 234 = true := by native_decide
theorem c234 : chunk26 234 ≠ 0 := (dual_sound 234 p234).1
theorem c235 : chunk26 235 ≠ 0 := (dual_sound 234 p234).2
#print axioms c234
#print axioms c235
end Kol.Serial
