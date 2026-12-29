import PpmNative

namespace Kol.Ppm
theorem b189 : search 26 25000 true 4096 396361728 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b189
end Kol.Ppm
