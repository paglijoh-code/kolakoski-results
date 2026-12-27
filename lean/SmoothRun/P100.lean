import SmoothDedicated

namespace Kol.Serial
theorem p100 : dual 26 100 = true := by native_decide
theorem c100 : chunk26 100 ≠ 0 := (dual_sound 100 p100).1
theorem c101 : chunk26 101 ≠ 0 := (dual_sound 100 p100).2
#print axioms c100
#print axioms c101
end Kol.Serial
