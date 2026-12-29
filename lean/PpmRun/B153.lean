import PpmNative

namespace Kol.Ppm
theorem b153 : search 26 25000 true 4096 320864256 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b153
end Kol.Ppm
