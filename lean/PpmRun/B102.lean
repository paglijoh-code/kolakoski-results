import PpmNative

namespace Kol.Ppm
theorem b102 : search 26 25000 true 4096 213909504 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b102
end Kol.Ppm
