import PpmNative

namespace Kol.Ppm
theorem b205 : search 26 25000 true 4096 429916160 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b205
end Kol.Ppm
