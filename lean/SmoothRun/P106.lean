import SmoothDedicated

namespace Kol.Serial
theorem p106 : dual 26 106 = true := by native_decide
theorem c106 : chunk26 106 ≠ 0 := (dual_sound 106 p106).1
theorem c107 : chunk26 107 ≠ 0 := (dual_sound 106 p106).2
#print axioms c106
#print axioms c107
end Kol.Serial
