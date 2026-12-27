import SmoothDedicated

namespace Kol.Serial
theorem p012 : dual 26 12 = true := by native_decide
theorem c012 : chunk26 12 ≠ 0 := (dual_sound 12 p012).1
theorem c013 : chunk26 13 ≠ 0 := (dual_sound 12 p012).2
#print axioms c012
#print axioms c013
end Kol.Serial
