import PpmNative

namespace Kol.Ppm
theorem b032 : search 26 25000 true 4096 67108864 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b032
end Kol.Ppm
