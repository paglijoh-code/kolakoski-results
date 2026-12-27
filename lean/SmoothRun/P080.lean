import SmoothDedicated

namespace Kol.Serial
theorem p080 : dual 26 80 = true := by native_decide
theorem c080 : chunk26 80 ≠ 0 := (dual_sound 80 p080).1
theorem c081 : chunk26 81 ≠ 0 := (dual_sound 80 p080).2
#print axioms c080
#print axioms c081
end Kol.Serial
