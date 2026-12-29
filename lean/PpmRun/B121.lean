import PpmNative

namespace Kol.Ppm
theorem b121 : search 26 25000 true 4096 253755392 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b121
end Kol.Ppm
