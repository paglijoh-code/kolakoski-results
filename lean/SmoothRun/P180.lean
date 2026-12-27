import SmoothDedicated

namespace Kol.Serial
theorem p180 : dual 26 180 = true := by native_decide
theorem c180 : chunk26 180 ≠ 0 := (dual_sound 180 p180).1
theorem c181 : chunk26 181 ≠ 0 := (dual_sound 180 p180).2
#print axioms c180
#print axioms c181
end Kol.Serial
