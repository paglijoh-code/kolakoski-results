import SmoothDedicated

namespace Kol.Serial
theorem p064 : dual 26 64 = true := by native_decide
theorem c064 : chunk26 64 ≠ 0 := (dual_sound 64 p064).1
theorem c065 : chunk26 65 ≠ 0 := (dual_sound 64 p064).2
#print axioms c064
#print axioms c065
end Kol.Serial
