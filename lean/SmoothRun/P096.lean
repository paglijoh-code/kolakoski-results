import SmoothDedicated

namespace Kol.Serial
theorem p096 : dual 26 96 = true := by native_decide
theorem c096 : chunk26 96 ≠ 0 := (dual_sound 96 p096).1
theorem c097 : chunk26 97 ≠ 0 := (dual_sound 96 p096).2
#print axioms c096
#print axioms c097
end Kol.Serial
