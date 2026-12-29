import PpmNative

namespace Kol.Ppm
theorem a224 : search 26 25000 false 4096 469762048 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a224
end Kol.Ppm
