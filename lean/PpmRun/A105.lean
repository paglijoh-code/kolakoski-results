import PpmNative

namespace Kol.Ppm
theorem a105 : search 26 25000 false 4096 220200960 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a105
end Kol.Ppm
