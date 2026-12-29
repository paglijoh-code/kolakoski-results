import PpmNative

namespace Kol.Ppm
theorem a068 : search 26 25000 false 4096 142606336 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a068
end Kol.Ppm
