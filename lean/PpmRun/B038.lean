import PpmNative

namespace Kol.Ppm
theorem b038 : search 26 25000 true 4096 79691776 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b038
end Kol.Ppm
