import SmoothDedicated

namespace Kol.Serial
theorem p016 : dual 26 16 = true := by native_decide
theorem c016 : chunk26 16 ≠ 0 := (dual_sound 16 p016).1
theorem c017 : chunk26 17 ≠ 0 := (dual_sound 16 p016).2
#print axioms c016
#print axioms c017
end Kol.Serial
