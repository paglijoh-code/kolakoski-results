import PpmNative

namespace Kol.Ppm
theorem b248 : search 26 25000 true 4096 520093696 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b248
end Kol.Ppm
