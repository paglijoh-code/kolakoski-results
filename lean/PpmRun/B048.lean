import PpmNative

namespace Kol.Ppm
theorem b048 : search 26 25000 true 4096 100663296 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b048
end Kol.Ppm
