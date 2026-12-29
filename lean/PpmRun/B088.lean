import PpmNative

namespace Kol.Ppm
theorem b088 : search 26 25000 true 4096 184549376 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b088
end Kol.Ppm
