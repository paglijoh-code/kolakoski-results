import SmoothDedicated

namespace Kol.Serial
theorem p046 : dual 26 46 = true := by native_decide
theorem c046 : chunk26 46 ≠ 0 := (dual_sound 46 p046).1
theorem c047 : chunk26 47 ≠ 0 := (dual_sound 46 p046).2
#print axioms c046
#print axioms c047
end Kol.Serial
