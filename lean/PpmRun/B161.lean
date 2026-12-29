import PpmNative

namespace Kol.Ppm
theorem b161 : search 26 25000 true 4096 337641472 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b161
end Kol.Ppm
