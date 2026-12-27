import SmoothDedicated

namespace Kol.Serial
theorem p070 : dual 26 70 = true := by native_decide
theorem c070 : chunk26 70 ≠ 0 := (dual_sound 70 p070).1
theorem c071 : chunk26 71 ≠ 0 := (dual_sound 70 p070).2
#print axioms c070
#print axioms c071
end Kol.Serial
