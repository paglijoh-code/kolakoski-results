import SmoothDedicated

namespace Kol.Serial
theorem p126 : dual 26 126 = true := by native_decide
theorem c126 : chunk26 126 ≠ 0 := (dual_sound 126 p126).1
theorem c127 : chunk26 127 ≠ 0 := (dual_sound 126 p126).2
#print axioms c126
#print axioms c127
end Kol.Serial
