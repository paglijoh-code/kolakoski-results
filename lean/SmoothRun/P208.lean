import SmoothDedicated

namespace Kol.Serial
theorem p208 : dual 26 208 = true := by native_decide
theorem c208 : chunk26 208 ≠ 0 := (dual_sound 208 p208).1
theorem c209 : chunk26 209 ≠ 0 := (dual_sound 208 p208).2
#print axioms c208
#print axioms c209
end Kol.Serial
