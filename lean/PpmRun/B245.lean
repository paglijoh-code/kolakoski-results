import PpmNative

namespace Kol.Ppm
theorem b245 : search 26 25000 true 4096 513802240 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b245
end Kol.Ppm
