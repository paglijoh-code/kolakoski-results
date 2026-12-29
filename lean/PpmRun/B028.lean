import PpmNative

namespace Kol.Ppm
theorem b028 : search 26 25000 true 4096 58720256 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b028
end Kol.Ppm
