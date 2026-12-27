import SmoothDedicated

namespace Kol.Serial
theorem p114 : dual 26 114 = true := by native_decide
theorem c114 : chunk26 114 ≠ 0 := (dual_sound 114 p114).1
theorem c115 : chunk26 115 ≠ 0 := (dual_sound 114 p114).2
#print axioms c114
#print axioms c115
end Kol.Serial
