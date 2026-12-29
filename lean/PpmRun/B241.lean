import PpmNative

namespace Kol.Ppm
theorem b241 : search 26 25000 true 4096 505413632 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b241
end Kol.Ppm
