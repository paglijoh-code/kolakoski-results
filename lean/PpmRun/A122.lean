import PpmNative

namespace Kol.Ppm
theorem a122 : search 26 25000 false 4096 255852544 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a122
end Kol.Ppm
