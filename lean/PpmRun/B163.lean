import PpmNative

namespace Kol.Ppm
theorem b163 : search 26 25000 true 4096 341835776 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b163
end Kol.Ppm
