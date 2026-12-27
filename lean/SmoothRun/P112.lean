import SmoothDedicated

namespace Kol.Serial
theorem p112 : dual 26 112 = true := by native_decide
theorem c112 : chunk26 112 ≠ 0 := (dual_sound 112 p112).1
theorem c113 : chunk26 113 ≠ 0 := (dual_sound 112 p112).2
#print axioms c112
#print axioms c113
end Kol.Serial
