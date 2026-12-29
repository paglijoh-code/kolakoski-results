import PpmNative

namespace Kol.Ppm
theorem a114 : search 26 25000 false 4096 239075328 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a114
end Kol.Ppm
