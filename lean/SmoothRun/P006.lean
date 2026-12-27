import SmoothDedicated

namespace Kol.Serial
theorem p006 : dual 26 6 = true := by native_decide
theorem c006 : chunk26 6 ≠ 0 := (dual_sound 6 p006).1
theorem c007 : chunk26 7 ≠ 0 := (dual_sound 6 p006).2
#print axioms c006
#print axioms c007
end Kol.Serial
