import PpmNative

namespace Kol.Ppm
theorem b169 : search 26 25000 true 4096 354418688 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b169
end Kol.Ppm
