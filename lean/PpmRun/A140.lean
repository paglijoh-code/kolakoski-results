import PpmNative

namespace Kol.Ppm
theorem a140 : search 26 25000 false 4096 293601280 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a140
end Kol.Ppm
