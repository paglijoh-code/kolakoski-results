import PpmNative

namespace Kol.Ppm
theorem b151 : search 26 25000 true 4096 316669952 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b151
end Kol.Ppm
