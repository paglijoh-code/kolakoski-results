import SmoothDedicated

namespace Kol.Serial
theorem p164 : dual 26 164 = true := by native_decide
theorem c164 : chunk26 164 ≠ 0 := (dual_sound 164 p164).1
theorem c165 : chunk26 165 ≠ 0 := (dual_sound 164 p164).2
#print axioms c164
#print axioms c165
end Kol.Serial
