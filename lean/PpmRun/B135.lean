import PpmNative

namespace Kol.Ppm
theorem b135 : search 26 25000 true 4096 283115520 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b135
end Kol.Ppm
