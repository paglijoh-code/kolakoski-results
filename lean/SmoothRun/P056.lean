import SmoothDedicated

namespace Kol.Serial
theorem p056 : dual 26 56 = true := by native_decide
theorem c056 : chunk26 56 ≠ 0 := (dual_sound 56 p056).1
theorem c057 : chunk26 57 ≠ 0 := (dual_sound 56 p056).2
#print axioms c056
#print axioms c057
end Kol.Serial
