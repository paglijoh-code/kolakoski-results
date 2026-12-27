import SmoothDedicated

namespace Kol.Serial
theorem p068 : dual 26 68 = true := by native_decide
theorem c068 : chunk26 68 ≠ 0 := (dual_sound 68 p068).1
theorem c069 : chunk26 69 ≠ 0 := (dual_sound 68 p068).2
#print axioms c068
#print axioms c069
end Kol.Serial
