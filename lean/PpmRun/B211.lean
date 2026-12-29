import PpmNative

namespace Kol.Ppm
theorem b211 : search 26 25000 true 4096 442499072 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b211
end Kol.Ppm
