import SmoothDedicated

namespace Kol.Serial
theorem p142 : dual 26 142 = true := by native_decide
theorem c142 : chunk26 142 ≠ 0 := (dual_sound 142 p142).1
theorem c143 : chunk26 143 ≠ 0 := (dual_sound 142 p142).2
#print axioms c142
#print axioms c143
end Kol.Serial
