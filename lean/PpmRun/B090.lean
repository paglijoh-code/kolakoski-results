import PpmNative

namespace Kol.Ppm
theorem b090 : search 26 25000 true 4096 188743680 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b090
end Kol.Ppm
