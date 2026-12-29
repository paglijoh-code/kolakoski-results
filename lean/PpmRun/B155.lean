import PpmNative

namespace Kol.Ppm
theorem b155 : search 26 25000 true 4096 325058560 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b155
end Kol.Ppm
