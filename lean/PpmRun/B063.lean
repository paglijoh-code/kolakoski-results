import PpmNative

namespace Kol.Ppm
theorem b063 : search 26 25000 true 4096 132120576 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b063
end Kol.Ppm
