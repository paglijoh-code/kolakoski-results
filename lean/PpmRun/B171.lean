import PpmNative

namespace Kol.Ppm
theorem b171 : search 26 25000 true 4096 358612992 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b171
end Kol.Ppm
