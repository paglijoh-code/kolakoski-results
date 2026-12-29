import PpmNative

namespace Kol.Ppm
theorem b020 : search 26 25000 true 4096 41943040 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b020
end Kol.Ppm
