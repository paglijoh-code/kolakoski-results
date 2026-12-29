import PpmNative

namespace Kol.Ppm
theorem a148 : search 26 25000 false 4096 310378496 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a148
end Kol.Ppm
