import PpmNative

namespace Kol.Ppm
theorem b116 : search 26 25000 true 4096 243269632 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b116
end Kol.Ppm
