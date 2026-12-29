import PpmNative

namespace Kol.Ppm
theorem b137 : search 26 25000 true 4096 287309824 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b137
end Kol.Ppm
