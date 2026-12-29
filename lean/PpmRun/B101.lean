import PpmNative

namespace Kol.Ppm
theorem b101 : search 26 25000 true 4096 211812352 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b101
end Kol.Ppm
