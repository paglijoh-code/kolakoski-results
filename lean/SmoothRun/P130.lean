import SmoothDedicated

namespace Kol.Serial
theorem p130 : dual 26 130 = true := by native_decide
theorem c130 : chunk26 130 ≠ 0 := (dual_sound 130 p130).1
theorem c131 : chunk26 131 ≠ 0 := (dual_sound 130 p130).2
#print axioms c130
#print axioms c131
end Kol.Serial
