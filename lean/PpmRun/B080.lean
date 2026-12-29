import PpmNative

namespace Kol.Ppm
theorem b080 : search 26 25000 true 4096 167772160 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b080
end Kol.Ppm
