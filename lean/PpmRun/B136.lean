import PpmNative

namespace Kol.Ppm
theorem b136 : search 26 25000 true 4096 285212672 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b136
end Kol.Ppm
