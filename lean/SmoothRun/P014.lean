import SmoothDedicated

namespace Kol.Serial
theorem p014 : dual 26 14 = true := by native_decide
theorem c014 : chunk26 14 ≠ 0 := (dual_sound 14 p014).1
theorem c015 : chunk26 15 ≠ 0 := (dual_sound 14 p014).2
#print axioms c014
#print axioms c015
end Kol.Serial
