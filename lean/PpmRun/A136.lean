import PpmNative

namespace Kol.Ppm
theorem a136 : search 26 25000 false 4096 285212672 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a136
end Kol.Ppm
