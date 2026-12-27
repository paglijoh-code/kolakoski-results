import SmoothDedicated

namespace Kol.Serial
theorem p088 : dual 26 88 = true := by native_decide
theorem c088 : chunk26 88 ≠ 0 := (dual_sound 88 p088).1
theorem c089 : chunk26 89 ≠ 0 := (dual_sound 88 p088).2
#print axioms c088
#print axioms c089
end Kol.Serial
