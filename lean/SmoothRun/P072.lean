import SmoothDedicated

namespace Kol.Serial
theorem p072 : dual 26 72 = true := by native_decide
theorem c072 : chunk26 72 ≠ 0 := (dual_sound 72 p072).1
theorem c073 : chunk26 73 ≠ 0 := (dual_sound 72 p072).2
#print axioms c072
#print axioms c073
end Kol.Serial
