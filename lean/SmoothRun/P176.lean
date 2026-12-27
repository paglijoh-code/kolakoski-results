import SmoothDedicated

namespace Kol.Serial
theorem p176 : dual 26 176 = true := by native_decide
theorem c176 : chunk26 176 ≠ 0 := (dual_sound 176 p176).1
theorem c177 : chunk26 177 ≠ 0 := (dual_sound 176 p176).2
#print axioms c176
#print axioms c177
end Kol.Serial
