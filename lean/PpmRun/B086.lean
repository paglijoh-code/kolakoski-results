import PpmNative

namespace Kol.Ppm
theorem b086 : search 26 25000 true 4096 180355072 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b086
end Kol.Ppm
