import SmoothDedicated

namespace Kol.Serial
theorem p144 : dual 26 144 = true := by native_decide
theorem c144 : chunk26 144 ≠ 0 := (dual_sound 144 p144).1
theorem c145 : chunk26 145 ≠ 0 := (dual_sound 144 p144).2
#print axioms c144
#print axioms c145
end Kol.Serial
