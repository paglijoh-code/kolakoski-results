import SmoothDedicated

namespace Kol.Serial
theorem p110 : dual 26 110 = true := by native_decide
theorem c110 : chunk26 110 ≠ 0 := (dual_sound 110 p110).1
theorem c111 : chunk26 111 ≠ 0 := (dual_sound 110 p110).2
#print axioms c110
#print axioms c111
end Kol.Serial
