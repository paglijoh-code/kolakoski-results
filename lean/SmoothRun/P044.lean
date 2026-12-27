import SmoothDedicated

namespace Kol.Serial
theorem p044 : dual 26 44 = true := by native_decide
theorem c044 : chunk26 44 ≠ 0 := (dual_sound 44 p044).1
theorem c045 : chunk26 45 ≠ 0 := (dual_sound 44 p044).2
#print axioms c044
#print axioms c045
end Kol.Serial
