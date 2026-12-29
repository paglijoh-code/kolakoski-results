import PpmNative

namespace Kol.Ppm
theorem b144 : search 26 25000 true 4096 301989888 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b144
end Kol.Ppm
