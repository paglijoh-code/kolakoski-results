import PpmNative

namespace Kol.Ppm
theorem b158 : search 26 25000 true 4096 331350016 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b158
end Kol.Ppm
