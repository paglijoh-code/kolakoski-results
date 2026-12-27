import SmoothDedicated

namespace Kol.Serial
theorem p076 : dual 26 76 = true := by native_decide
theorem c076 : chunk26 76 ≠ 0 := (dual_sound 76 p076).1
theorem c077 : chunk26 77 ≠ 0 := (dual_sound 76 p076).2
#print axioms c076
#print axioms c077
end Kol.Serial
