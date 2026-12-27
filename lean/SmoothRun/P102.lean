import SmoothDedicated

namespace Kol.Serial
theorem p102 : dual 26 102 = true := by native_decide
theorem c102 : chunk26 102 ≠ 0 := (dual_sound 102 p102).1
theorem c103 : chunk26 103 ≠ 0 := (dual_sound 102 p102).2
#print axioms c102
#print axioms c103
end Kol.Serial
