import SmoothDedicated

namespace Kol.Serial
theorem p082 : dual 26 82 = true := by native_decide
theorem c082 : chunk26 82 ≠ 0 := (dual_sound 82 p082).1
theorem c083 : chunk26 83 ≠ 0 := (dual_sound 82 p082).2
#print axioms c082
#print axioms c083
end Kol.Serial
