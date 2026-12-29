import PpmNative

namespace Kol.Ppm
theorem b043 : search 26 25000 true 4096 90177536 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b043
end Kol.Ppm
