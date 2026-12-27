import SmoothDedicated

namespace Kol.Serial
theorem p104 : dual 26 104 = true := by native_decide
theorem c104 : chunk26 104 ≠ 0 := (dual_sound 104 p104).1
theorem c105 : chunk26 105 ≠ 0 := (dual_sound 104 p104).2
#print axioms c104
#print axioms c105
end Kol.Serial
