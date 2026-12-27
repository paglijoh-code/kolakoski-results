import SmoothDedicated

namespace Kol.Serial
theorem p138 : dual 26 138 = true := by native_decide
theorem c138 : chunk26 138 ≠ 0 := (dual_sound 138 p138).1
theorem c139 : chunk26 139 ≠ 0 := (dual_sound 138 p138).2
#print axioms c138
#print axioms c139
end Kol.Serial
