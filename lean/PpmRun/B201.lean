import PpmNative

namespace Kol.Ppm
theorem b201 : search 26 25000 true 4096 421527552 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b201
end Kol.Ppm
