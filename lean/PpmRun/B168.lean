import PpmNative

namespace Kol.Ppm
theorem b168 : search 26 25000 true 4096 352321536 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b168
end Kol.Ppm
