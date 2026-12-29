import PpmNative

namespace Kol.Ppm
theorem a135 : search 26 25000 false 4096 283115520 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a135
end Kol.Ppm
