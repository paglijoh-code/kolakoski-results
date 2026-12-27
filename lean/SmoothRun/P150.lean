import SmoothDedicated

namespace Kol.Serial
theorem p150 : dual 26 150 = true := by native_decide
theorem c150 : chunk26 150 ≠ 0 := (dual_sound 150 p150).1
theorem c151 : chunk26 151 ≠ 0 := (dual_sound 150 p150).2
#print axioms c150
#print axioms c151
end Kol.Serial
