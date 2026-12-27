import SmoothDedicated

namespace Kol.Serial
theorem p242 : dual 26 242 = true := by native_decide
theorem c242 : chunk26 242 ≠ 0 := (dual_sound 242 p242).1
theorem c243 : chunk26 243 ≠ 0 := (dual_sound 242 p242).2
#print axioms c242
#print axioms c243
end Kol.Serial
