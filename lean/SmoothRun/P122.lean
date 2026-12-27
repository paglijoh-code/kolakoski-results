import SmoothDedicated

namespace Kol.Serial
theorem p122 : dual 26 122 = true := by native_decide
theorem c122 : chunk26 122 ≠ 0 := (dual_sound 122 p122).1
theorem c123 : chunk26 123 ≠ 0 := (dual_sound 122 p122).2
#print axioms c122
#print axioms c123
end Kol.Serial
