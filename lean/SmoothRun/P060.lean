import SmoothDedicated

namespace Kol.Serial
theorem p060 : dual 26 60 = true := by native_decide
theorem c060 : chunk26 60 ≠ 0 := (dual_sound 60 p060).1
theorem c061 : chunk26 61 ≠ 0 := (dual_sound 60 p060).2
#print axioms c060
#print axioms c061
end Kol.Serial
