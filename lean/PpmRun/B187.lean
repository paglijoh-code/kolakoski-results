import PpmNative

namespace Kol.Ppm
theorem b187 : search 26 25000 true 4096 392167424 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b187
end Kol.Ppm
