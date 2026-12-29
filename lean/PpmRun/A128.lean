import PpmNative

namespace Kol.Ppm
theorem a128 : search 26 25000 false 4096 268435456 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a128
end Kol.Ppm
