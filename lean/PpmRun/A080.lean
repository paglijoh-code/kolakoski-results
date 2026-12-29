import PpmNative

namespace Kol.Ppm
theorem a080 : search 26 25000 false 4096 167772160 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a080
end Kol.Ppm
