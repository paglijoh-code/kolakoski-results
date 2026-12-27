import SmoothDedicated

namespace Kol.Serial
theorem p140 : dual 26 140 = true := by native_decide
theorem c140 : chunk26 140 ≠ 0 := (dual_sound 140 p140).1
theorem c141 : chunk26 141 ≠ 0 := (dual_sound 140 p140).2
#print axioms c140
#print axioms c141
end Kol.Serial
