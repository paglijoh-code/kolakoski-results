import SmoothDedicated

namespace Kol.Serial
theorem p212 : dual 26 212 = true := by native_decide
theorem c212 : chunk26 212 ≠ 0 := (dual_sound 212 p212).1
theorem c213 : chunk26 213 ≠ 0 := (dual_sound 212 p212).2
#print axioms c212
#print axioms c213
end Kol.Serial
