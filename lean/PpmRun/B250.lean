import PpmNative

namespace Kol.Ppm
theorem b250 : search 26 25000 true 4096 524288000 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b250
end Kol.Ppm
