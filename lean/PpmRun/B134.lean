import PpmNative

namespace Kol.Ppm
theorem b134 : search 26 25000 true 4096 281018368 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b134
end Kol.Ppm
