import SmoothDedicated

namespace Kol.Serial
theorem p118 : dual 26 118 = true := by native_decide
theorem c118 : chunk26 118 ≠ 0 := (dual_sound 118 p118).1
theorem c119 : chunk26 119 ≠ 0 := (dual_sound 118 p118).2
#print axioms c118
#print axioms c119
end Kol.Serial
