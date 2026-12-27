import SmoothDedicated

namespace Kol.Serial
theorem p210 : dual 26 210 = true := by native_decide
theorem c210 : chunk26 210 ≠ 0 := (dual_sound 210 p210).1
theorem c211 : chunk26 211 ≠ 0 := (dual_sound 210 p210).2
#print axioms c210
#print axioms c211
end Kol.Serial
