import SmoothDedicated

namespace Kol.Serial
theorem p250 : dual 26 250 = true := by native_decide
theorem c250 : chunk26 250 ≠ 0 := (dual_sound 250 p250).1
theorem c251 : chunk26 251 ≠ 0 := (dual_sound 250 p250).2
#print axioms c250
#print axioms c251
end Kol.Serial
