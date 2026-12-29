import PpmNative

namespace Kol.Ppm
theorem b054 : search 26 25000 true 4096 113246208 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b054
end Kol.Ppm
