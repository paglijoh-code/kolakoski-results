import SmoothDedicated

namespace Kol.Serial
theorem p058 : dual 26 58 = true := by native_decide
theorem c058 : chunk26 58 ≠ 0 := (dual_sound 58 p058).1
theorem c059 : chunk26 59 ≠ 0 := (dual_sound 58 p058).2
#print axioms c058
#print axioms c059
end Kol.Serial
