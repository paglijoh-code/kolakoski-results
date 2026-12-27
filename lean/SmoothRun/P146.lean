import SmoothDedicated

namespace Kol.Serial
theorem p146 : dual 26 146 = true := by native_decide
theorem c146 : chunk26 146 ≠ 0 := (dual_sound 146 p146).1
theorem c147 : chunk26 147 ≠ 0 := (dual_sound 146 p146).2
#print axioms c146
#print axioms c147
end Kol.Serial
