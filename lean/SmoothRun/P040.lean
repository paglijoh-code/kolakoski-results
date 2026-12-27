import SmoothDedicated

namespace Kol.Serial
theorem p040 : dual 26 40 = true := by native_decide
theorem c040 : chunk26 40 ≠ 0 := (dual_sound 40 p040).1
theorem c041 : chunk26 41 ≠ 0 := (dual_sound 40 p040).2
#print axioms c040
#print axioms c041
end Kol.Serial
