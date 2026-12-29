import PpmNative

namespace Kol.Ppm
theorem b140 : search 26 25000 true 4096 293601280 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b140
end Kol.Ppm
