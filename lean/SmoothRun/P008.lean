import SmoothDedicated

namespace Kol.Serial
theorem p008 : dual 26 8 = true := by native_decide
theorem c008 : chunk26 8 ≠ 0 := (dual_sound 8 p008).1
theorem c009 : chunk26 9 ≠ 0 := (dual_sound 8 p008).2
#print axioms c008
#print axioms c009
end Kol.Serial
