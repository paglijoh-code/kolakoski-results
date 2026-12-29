import PpmNative

namespace Kol.Ppm
theorem b008 : search 26 25000 true 4096 16777216 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b008
end Kol.Ppm
