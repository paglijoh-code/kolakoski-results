import PpmNative

namespace Kol.Ppm
theorem a162 : search 26 25000 false 4096 339738624 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a162
end Kol.Ppm
