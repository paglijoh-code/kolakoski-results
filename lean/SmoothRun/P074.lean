import SmoothDedicated

namespace Kol.Serial
theorem p074 : dual 26 74 = true := by native_decide
theorem c074 : chunk26 74 ≠ 0 := (dual_sound 74 p074).1
theorem c075 : chunk26 75 ≠ 0 := (dual_sound 74 p074).2
#print axioms c074
#print axioms c075
end Kol.Serial
