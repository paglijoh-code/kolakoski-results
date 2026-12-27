import SmoothDedicated

namespace Kol.Serial
theorem p132 : dual 26 132 = true := by native_decide
theorem c132 : chunk26 132 ≠ 0 := (dual_sound 132 p132).1
theorem c133 : chunk26 133 ≠ 0 := (dual_sound 132 p132).2
#print axioms c132
#print axioms c133
end Kol.Serial
