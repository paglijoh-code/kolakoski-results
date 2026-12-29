import PpmNative

namespace Kol.Ppm
theorem b103 : search 26 25000 true 4096 216006656 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b103
end Kol.Ppm
