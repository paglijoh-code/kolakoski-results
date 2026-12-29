import PpmNative

namespace Kol.Ppm
theorem b222 : search 26 25000 true 4096 465567744 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b222
end Kol.Ppm
