import PpmNative

namespace Kol.Ppm
theorem a102 : search 26 25000 false 4096 213909504 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a102
end Kol.Ppm
