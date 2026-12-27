import SmoothDedicated

namespace Kol.Serial
theorem p222 : dual 26 222 = true := by native_decide
theorem c222 : chunk26 222 ≠ 0 := (dual_sound 222 p222).1
theorem c223 : chunk26 223 ≠ 0 := (dual_sound 222 p222).2
#print axioms c222
#print axioms c223
end Kol.Serial
