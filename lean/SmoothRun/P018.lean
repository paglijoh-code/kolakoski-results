import SmoothDedicated

namespace Kol.Serial
theorem p018 : dual 26 18 = true := by native_decide
theorem c018 : chunk26 18 ≠ 0 := (dual_sound 18 p018).1
theorem c019 : chunk26 19 ≠ 0 := (dual_sound 18 p018).2
#print axioms c018
#print axioms c019
end Kol.Serial
