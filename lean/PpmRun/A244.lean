import PpmNative

namespace Kol.Ppm
theorem a244 : search 26 25000 false 4096 511705088 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a244
end Kol.Ppm
