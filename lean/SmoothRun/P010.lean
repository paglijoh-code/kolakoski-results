import SmoothDedicated

namespace Kol.Serial
theorem p010 : dual 26 10 = true := by native_decide
theorem c010 : chunk26 10 ≠ 0 := (dual_sound 10 p010).1
theorem c011 : chunk26 11 ≠ 0 := (dual_sound 10 p010).2
#print axioms c010
#print axioms c011
end Kol.Serial
