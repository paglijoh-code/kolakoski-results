import SmoothDedicated

namespace Kol.Serial
theorem p152 : dual 26 152 = true := by native_decide
theorem c152 : chunk26 152 ≠ 0 := (dual_sound 152 p152).1
theorem c153 : chunk26 153 ≠ 0 := (dual_sound 152 p152).2
#print axioms c152
#print axioms c153
end Kol.Serial
