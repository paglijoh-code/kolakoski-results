import PpmNative

namespace Kol.Ppm
theorem b247 : search 26 25000 true 4096 517996544 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b247
end Kol.Ppm
