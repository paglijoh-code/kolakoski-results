import SmoothDedicated

namespace Kol.Serial
theorem p004 : dual 26 4 = true := by native_decide
theorem c004 : chunk26 4 ≠ 0 := (dual_sound 4 p004).1
theorem c005 : chunk26 5 ≠ 0 := (dual_sound 4 p004).2
#print axioms c004
#print axioms c005
end Kol.Serial
