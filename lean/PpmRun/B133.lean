import PpmNative

namespace Kol.Ppm
theorem b133 : search 26 25000 true 4096 278921216 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b133
end Kol.Ppm
