import PpmNative

namespace Kol.Ppm
theorem b182 : search 26 25000 true 4096 381681664 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b182
end Kol.Ppm
