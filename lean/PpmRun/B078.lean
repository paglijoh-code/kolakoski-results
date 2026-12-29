import PpmNative

namespace Kol.Ppm
theorem b078 : search 26 25000 true 4096 163577856 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b078
end Kol.Ppm
