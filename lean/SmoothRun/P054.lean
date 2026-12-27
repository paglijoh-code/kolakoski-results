import SmoothDedicated

namespace Kol.Serial
theorem p054 : dual 26 54 = true := by native_decide
theorem c054 : chunk26 54 ≠ 0 := (dual_sound 54 p054).1
theorem c055 : chunk26 55 ≠ 0 := (dual_sound 54 p054).2
#print axioms c054
#print axioms c055
end Kol.Serial
