import SmoothDedicated

namespace Kol.Serial
theorem p038 : dual 26 38 = true := by native_decide
theorem c038 : chunk26 38 ≠ 0 := (dual_sound 38 p038).1
theorem c039 : chunk26 39 ≠ 0 := (dual_sound 38 p038).2
#print axioms c038
#print axioms c039
end Kol.Serial
