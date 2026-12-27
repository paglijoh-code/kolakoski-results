import SmoothDedicated

namespace Kol.Serial
theorem p020 : dual 26 20 = true := by native_decide
theorem c020 : chunk26 20 ≠ 0 := (dual_sound 20 p020).1
theorem c021 : chunk26 21 ≠ 0 := (dual_sound 20 p020).2
#print axioms c020
#print axioms c021
end Kol.Serial
