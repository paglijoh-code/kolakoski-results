import PpmNative

namespace Kol.Ppm
theorem b146 : search 26 25000 true 4096 306184192 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b146
end Kol.Ppm
