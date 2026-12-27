import SmoothDedicated

namespace Kol.Serial
theorem p240 : dual 26 240 = true := by native_decide
theorem c240 : chunk26 240 ≠ 0 := (dual_sound 240 p240).1
theorem c241 : chunk26 241 ≠ 0 := (dual_sound 240 p240).2
#print axioms c240
#print axioms c241
end Kol.Serial
