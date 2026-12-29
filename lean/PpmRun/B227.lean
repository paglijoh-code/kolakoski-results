import PpmNative

namespace Kol.Ppm
theorem b227 : search 26 25000 true 4096 476053504 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b227
end Kol.Ppm
