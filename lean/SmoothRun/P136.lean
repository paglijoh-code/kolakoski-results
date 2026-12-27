import SmoothDedicated

namespace Kol.Serial
theorem p136 : dual 26 136 = true := by native_decide
theorem c136 : chunk26 136 ≠ 0 := (dual_sound 136 p136).1
theorem c137 : chunk26 137 ≠ 0 := (dual_sound 136 p136).2
#print axioms c136
#print axioms c137
end Kol.Serial
